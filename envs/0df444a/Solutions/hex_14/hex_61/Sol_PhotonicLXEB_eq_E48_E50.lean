-- Prove2me | solution 1 for PhotonicLXEB.eq_E48_E50
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T19:40:54.101497+00:00
-- url     : https://prove2.me/submissions/276ab346-f980-47fc-b9c6-f28cc8ab68ee

import Mathlib
import Definitions.hex_20.hex_4d.Def_PhotonicLXEB_fockVec
import Definitions.hex_43.hex_86.Def_PhotonicLXEB_poch
import Definitions.hex_cb.hex_94.Def_PhotonicLXEB_renyi2
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal

open Matrix ArgmaxDeFinetti.Supplement

/- Kolarovszki, Kaposi, Zimborás and Oszmaniec, arXiv:2604.15258v2, Appendix E.3,
Eqs. (E48) and (E50), p. 53. Prove2Me statement by Iris Ye.
Replays the fiber counts, Euler recurrence and normalization from our
Proposition 9 submission 819c09c7-7db9-4dfa-926e-549cc4dd9ba8, including
parts of our Proposition 8 and Lemma 3 proofs. The partial trace, strict
positivity and entropy estimate are proved below.
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/


noncomputable section
namespace PhotonicLXEB
namespace Resolve

variable {m n : ℕ}

abbrev Fiber (i : Fin n → Fin m) (k : Fin m) := {a : Fin n // i a = k}

def splitFiber (i j : Fin n → Fin m) (p : {σ : Equiv.Perm (Fin n) // i = j ∘ σ})
    (k : Fin m) : Fiber i k ≃ Fiber j k where
  toFun x := ⟨p.1 x.1, (congrFun p.2 x.1).symm.trans x.2⟩
  invFun x := ⟨p.1.symm x.1, by rw [congrFun p.2 (p.1.symm x.1)]; simp [x.2]⟩
  left_inv x := by apply Subtype.ext; exact p.1.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact p.1.apply_symm_apply x.1

def fuseFiber (i j : Fin n → Fin m) (p : ∀ k, Fiber i k ≃ Fiber j k) :
    {σ : Equiv.Perm (Fin n) // i = j ∘ σ} :=
  ⟨((Equiv.sigmaFiberEquiv i).symm.trans (Equiv.sigmaCongrRight p)).trans
     (Equiv.sigmaFiberEquiv j), by
    funext a
    exact (p (i a) ⟨a,rfl⟩).2.symm⟩

/-- Permutations matching two mode tuples are precisely families of bijections of their fibers. -/
def matching (i j : Fin n → Fin m) :
    {σ : Equiv.Perm (Fin n) // i = j ∘ σ} ≃ (∀ k, Fiber i k ≃ Fiber j k) where
  toFun := splitFiber i j
  invFun := fuseFiber i j
  left_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv p := by
    funext k
    apply Equiv.ext
    rintro ⟨a,ha⟩
    subst k
    apply Subtype.ext
    rfl

lemma eqv_card (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = Nat.factorial (Fintype.card α) := by
  let e := Fintype.equivOfCardEq h
  let q : (α ≃ β) ≃ Equiv.Perm α := Equiv.equivCongr (Equiv.refl α) e.symm
  rw [Fintype.card_congr q, Fintype.card_perm]


lemma occ_fiber (i : Tup m n) (k : Fin m) :
    Fintype.card (Fiber i k) = occ i k :=
  Fintype.card_subtype (fun a => i a = k)

lemma match_count (i j : Tup m n) :
    Fintype.card {σ : Equiv.Perm (Fin n) // i = j ∘ σ} =
    if occ i = occ j then ∏ k, Nat.factorial (occ i k) else 0 := by
  split
  next h =>
    rw [Fintype.card_congr (matching i j), Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro k _
    have eq : Fintype.card (Fiber i k) = Fintype.card (Fiber j k) := by
      rw [occ_fiber, occ_fiber,h]
    rw [eqv_card _ _ eq,occ_fiber]
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun σ => h ?_⟩
    funext k
    rw [← occ_fiber, ← occ_fiber]
    exact Fintype.card_congr (splitFiber i j σ k)

lemma sym_entry (j i : Tup m n) :
    symProj m n j i =
      if occ i = occ j then (∏ k, (Nat.factorial (occ j k) : ℂ)) / (Nat.factorial n : ℂ)
      else 0 := by
  rw [symProj, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp only [permOp, Matrix.of_apply]
  rw [Finset.sum_boole, ← Fintype.card_subtype, match_count]
  split
  next h => rw [h, Nat.cast_prod, div_eq_mul_inv, mul_comm]
  next => simp

lemma occ_mem (i : Tup m n) : occ i ∈ occPatterns m n := by
  apply Finset.Nat.mem_antidiagonalTuple.mpr
  simpa [occ] using Finset.sum_fiberwise Finset.univ i (fun _ => (1:ℕ))

lemma fock_entry (j i : Tup m n) :
    fockProj (occ j) j i =
      if occ i = occ j then (∏ k, (Nat.factorial (occ j k) : ℂ)) / (Nat.factorial n : ℂ)
      else 0 := by
  change fockVec (occ j) j * star (fockVec (occ j) i) = _
  unfold fockVec
  rw [if_pos rfl]
  split
  next h =>
    let q := (∏ k, (Nat.factorial (occ j k):ℝ)) / (Nat.factorial n:ℝ)
    have hq : 0 ≤ q := by unfold q; positivity
    change (Real.sqrt q : ℂ) * star (Real.sqrt q : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hq]
    simp [q]
  next => simp

end Resolve

theorem fock_complete (m n : ℕ) :
    (∑ v ∈ occPatterns m n, fockProj (n:=n) v) = symProj m n := by
  ext j i
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (occ j) (Resolve.occ_mem j)]
  · exact (Resolve.fock_entry j i).trans (Resolve.sym_entry j i).symm
  · intro v _ hv
    change fockVec v j * _ = 0
    simp [fockVec, Ne.symm hv]

end PhotonicLXEB
end

noncomputable section
namespace PhotonicLXEB.Multi

variable {m n q : ℕ}

lemma attain (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    ∃ i : Tup m n, occ i = v := by
  have hc : Fintype.card (Fin n) = Fintype.card (Σ j : Fin m, Fin (v j)) := by
    rw [Fintype.card_sigma]
    simpa using (Finset.Nat.mem_antidiagonalTuple.mp hv).symm
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun a => (e a).1, ?_⟩
  funext j
  have h : (∑ a : Fin n, if (e a).1 = j then (1 : ℕ) else 0) = v j := by
    rw [e.sum_comp (fun x => if x.1 = j then (1 : ℕ) else 0), Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro k _ hkj; simp [hkj]
  simpa only [occ, Finset.sum_boole, Nat.cast_id] using h

theorem count (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    ((Finset.univ.filter fun i : Tup m n => occ i = v).card : ℝ) *
      (∏ j, ((v j).factorial : ℝ)) = (n.factorial : ℝ) := by
  obtain ⟨j,hj⟩ := attain v hv
  have he : (∑ i : Tup m n, if occ i = v then ∏ k, (v k).factorial else 0) =
      n.factorial := by
    calc
      _ = ∑ i : Tup m n, ∑ σ : Equiv.Perm (Fin n), if i = j ∘ σ then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype, Resolve.match_count, hj]
        split
        · next h => rw [h]
        · rfl
      _ = _ := by rw [Finset.sum_comm]; simp [Fintype.card_perm]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul] at he
  exact_mod_cast he

def blocks (hq : q ≤ n) : Fin q ⊕ Fin (n-q) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hq))

def pieces (m : ℕ) (hq : q ≤ n) : Tup m n ≃ Tup m q × Tup m (n-q) :=
  (Equiv.arrowCongr (blocks hq).symm (Equiv.refl (Fin m))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma first (hq : q ≤ n) (i : Tup m n) :
    (pieces m hq i).1 = i ∘ Fin.castLE hq := by
  funext j
  rfl

lemma total (hq : q ≤ n) (i : Tup m n) :
    occ i = occ (pieces m hq i).1 + occ (pieces m hq i).2 := by
  funext j
  have h := (blocks hq).sum_comp (fun k => if i k = j then (1 : ℕ) else 0)
  rw [Fintype.sum_sum_type] at h
  simp only [Finset.sum_boole, Nat.cast_id] at h
  exact h.symm

theorem prefix_count (hq : q ≤ n) (a b : Fin m → ℕ)
    (ha : a ∈ occPatterns m q) (hb : b ∈ occPatterns m (n-q)) :
    ((Finset.univ.filter fun i : Tup m n => occ i = a+b ∧ occ (i ∘ Fin.castLE hq) = a).card : ℝ) *
      (∏ j, ((a j).factorial : ℝ)) * (∏ j, ((b j).factorial : ℝ)) =
        (q.factorial : ℝ) * ((n-q).factorial : ℝ) := by
  have hc : (∑ i : Tup m n, if occ i = a+b ∧ occ (i ∘ Fin.castLE hq) = a then (1:ℝ) else 0) =
      (∑ u : Tup m q, if occ u = a then (1:ℝ) else 0) *
        (∑ v : Tup m (n-q), if occ v = b then (1:ℝ) else 0) := by
    calc
      _ = ∑ i : Tup m n, (if occ (pieces m hq i).1 = a then (1:ℝ) else 0) *
          (if occ (pieces m hq i).2 = b then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [total hq i, ← first hq i]
        by_cases h : occ (pieces m hq i).1 = a <;> simp [h]
      _ = _ := by
        rw [(pieces m hq).sum_comp (fun p =>
          (if occ p.1 = a then (1:ℝ) else 0) * (if occ p.2 = b then (1:ℝ) else 0)),
          Fintype.sum_prod_type, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
  simp only [Finset.sum_boole] at hc
  rw [hc, ← count a ha, ← count b hb]
  ring

end PhotonicLXEB.Multi
end

noncomputable section
namespace PhotonicLXEB.Multi

variable {m n q : ℕ}

def blockCount (hq : q ≤ n) (a b : Fin m → ℕ) : ℝ :=
  ((Finset.univ.filter fun i : Tup m n => occ i = a+b ∧ occ (i ∘ Fin.castLE hq) = a).card : ℝ)

lemma pair_expand (hq : q ≤ n) (v : Fin m → ℕ) (x : Tup m n × Tup m n) :
    (if occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq)
     then (1:ℝ) else 0) =
    ∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m (n-q),
      if a+b = v then
        (if occ x.1 = a+b ∧ occ (x.1 ∘ Fin.castLE hq) = a then (1:ℝ) else 0) *
        (if occ x.2 = a+b ∧ occ (x.2 ∘ Fin.castLE hq) = a then (1:ℝ) else 0) else 0 := by
  let a := occ (x.1 ∘ Fin.castLE hq)
  let b := occ (pieces m hq x.1).2
  have ht : occ x.1 = a + b := by rw [total hq x.1, first hq]
  have ha : a ∈ occPatterns m q := Resolve.occ_mem _
  have hb : b ∈ occPatterns m (n-q) := Resolve.occ_mem _
  rw [Finset.sum_eq_single_of_mem a ha]
  · rw [Finset.sum_eq_single_of_mem b hb]
    · rw [← ht]
      by_cases h : occ x.1 = v
      · simp [a, h, eq_comm]
      · simp [h]
    · intro j _ hj
      have ne : occ x.1 ≠ a + j := by rw [ht]; simpa using Ne.symm hj
      simp [ne]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro k _
    have ne : occ (x.1 ∘ Fin.castLE hq) ≠ j := Ne.symm hj
    simp [ne]

lemma pair_count (hq : q ≤ n) (v : Fin m → ℕ) :
    (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
      occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℝ) =
    ∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m (n-q),
      if a+b = v then (blockCount hq a b)^2 else 0 := by
  rw [← Finset.sum_boole]
  simp_rw [pair_expand hq v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a+b = v
  · simp only [if_pos h, Fintype.sum_prod_type, blockCount, sq]
    rw [← Finset.sum_boole, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · simp [h]

lemma choose_scale (k t : ℕ) (h : t ≤ k) :
    (k.choose t : ℝ) * (t.factorial : ℝ) * ((k-t).factorial : ℝ) = (k.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

lemma normalize (hq : q ≤ n) (a b : Fin m → ℕ)
    (ha : a ∈ occPatterns m q) (hb : b ∈ occPatterns m (n-q)) :
    ((((∏ i, ((a+b) i).factorial : ℕ) : ℝ) / (n.factorial : ℝ)) ^ 2) *
      (blockCount hq a b)^2 =
        (∏ i, ((Nat.choose (a i+b i) (a i) : ℝ)^2)) / (Nat.choose n q : ℝ)^2 := by
  let A := ∏ i, ((a i).factorial : ℝ)
  let B := ∏ i, ((b i).factorial : ℝ)
  let C := ∏ i, ((a i + b i).choose (a i) : ℝ)
  let F := ((∏ i, ((a+b) i).factorial : ℕ) : ℝ)
  have hab : C*A*B = F := by
    unfold C A B F
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa [Pi.add_apply] using choose_scale (a i+b i) (a i) (by omega)
  have hN : blockCount hq a b * A * B = (q.factorial : ℝ) * ((n-q).factorial : ℝ) :=
    prefix_count hq a b ha hb
  have hq' : (Nat.choose n q : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hq).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hp : A*B ≠ 0 := by dsimp [A,B]; positivity
  have he : (F / (n.factorial : ℝ)) * blockCount hq a b = C / (n.choose q : ℝ) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff hf hq']
    apply mul_right_cancel₀ hp
    calc
      _ = F * (blockCount hq a b * A * B) * (n.choose q : ℝ) := by ring
      _ = (C*A*B) * ((n.choose q : ℝ) * (q.factorial:ℝ) * ((n-q).factorial:ℝ)) := by
        rw [hN, hab]
        ring
      _ = _ := by rw [choose_scale n q hq]; ring
  rw [← mul_pow, Finset.prod_pow, ← div_pow]
  exact congrArg (fun z : ℝ => z^2) he

end PhotonicLXEB.Multi
end

namespace PhotonicLXEB.Multi

/-- Reindex the two-copy coincidence sum by the two block occupation vectors.
The square of the normalized fiber cardinality is the binomial product. -/
theorem weighted {m n q : ℕ} (hq : q ≤ n) :
    (∑ v ∈ occPatterns m n,
      ((((∏ i, (v i).factorial : ℕ):ℝ) / (n.factorial:ℝ)) ^ 2) *
        (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
          occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℝ)) =
    (∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m (n-q),
      ∏ i, ((Nat.choose (a i+b i) (a i) : ℝ)^2)) / (Nat.choose n q : ℝ)^2 := by
  simp_rw [pair_count hq, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hab : a+b ∈ occPatterns m n := by
    apply Finset.Nat.mem_antidiagonalTuple.mpr
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.Nat.mem_antidiagonalTuple.mp ha,
      Finset.Nat.mem_antidiagonalTuple.mp hb, Nat.add_sub_of_le hq]
  rw [Finset.sum_eq_single_of_mem (a+b) hab]
  · rw [if_pos rfl]
    exact normalize hq a b ha hb
  · intro v _ hv
    rw [if_neg (Ne.symm hv), mul_zero]

end PhotonicLXEB.Multi

namespace PhotonicLXEB

open Matrix

namespace SwapCount

variable {m n q : ℕ}

noncomputable def mass (n : ℕ) (v : Fin m → ℕ) : ℂ :=
  ((∏ i, (v i).factorial : ℕ) : ℂ) / (n.factorial : ℂ)

lemma fock_entry (v : Fin m → ℕ) (i j : Tup m n) :
    fockProj v i j = if occ i = v ∧ occ j = v then mass n v else 0 := by
  classical
  by_cases hi : occ i = v
  · by_cases hj : occ j = v
    · let r : ℝ := (∏ x, ((v x).factorial : ℝ)) / (n.factorial : ℝ)
      have hr : 0 ≤ r := by unfold r; positivity
      have e : (↑(Real.sqrt r) : ℂ) * ↑(Real.sqrt r) = mass n v := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
        simp [r, mass]
      simp only [fockProj, Matrix.vecMulVec, Matrix.of_apply, Pi.star_apply, fockVec,
        hi, hj, if_true, and_self, Complex.star_def, Complex.conj_ofReal]
      exact e
    · simp [fockProj, Matrix.vecMulVec, fockVec, hj]
  · simp [fockProj, Matrix.vecMulVec, fockVec, hi]


end SwapCount
end PhotonicLXEB

open PhotonicLXEB

namespace Entropy
open PhotonicLXEB.Multi PhotonicLXEB.SwapCount

variable {m n q : ℕ}

lemma rejoin (hq : q ≤ n) (a : Tup m q) (c : Tup m (n-q)) :
    pieces m hq (joinIdx (N := n) a c) = (a,c) := by
  apply Prod.ext
  · rw [first]
    funext i
    simp [Function.comp_apply, joinIdx, i.isLt]
  · funext i
    let j := blocks hq (Sum.inr i)
    have hj : j.val = q + i.val := by rfl
    change joinIdx (N := n) a c j = c i
    rw [joinIdx, dif_neg (by omega)]
    congr 1
    apply Fin.ext
    simp [hj]

lemma split_sum (hq : q ≤ n) (f : Tup m n → ℂ) :
    ∑ i, f i = ∑ a : Tup m q, ∑ c : Tup m (n-q), f (joinIdx a c) := by
  rw [← Fintype.sum_prod_type' (fun a c => f (joinIdx a c))]
  refine Fintype.sum_equiv (pieces m hq) _ _ fun i => ?_
  exact congrArg f ((pieces m hq).injective (rejoin hq _ _).symm)

/-- Expand both marginal sums, retaining the two independent suffix indices. -/
theorem partial_trace (hq : q ≤ n) (A B : Op m n) :
    (marginal q A * marginal q B).trace =
      ∑ i : Tup m n, ∑ j : Tup m n,
        A i (joinIdx (pieces m hq j).1 (pieces m hq i).2) *
        B j (joinIdx (pieces m hq i).1 (pieces m hq j).2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, marginal,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp_rw [split_sum (m:=m) hq, rejoin hq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

theorem partial_entry (hq : q ≤ n) (v : Fin m → ℕ) (i j : Tup m n) :
    fockProj v i (joinIdx (pieces m hq j).1 (pieces m hq i).2) *
    fockProj v j (joinIdx (pieces m hq i).1 (pieces m hq j).2) =
    if occ i = v ∧ occ j = v ∧ occ (i ∘ Fin.castLE hq) = occ (j ∘ Fin.castLE hq)
    then mass n v ^ 2 else 0 := by
  rw [fock_entry, fock_entry, total hq (joinIdx _ _), rejoin,
    total hq (joinIdx _ _), rejoin, ← first hq i, ← first hq j, total hq i, total hq j]
  by_cases e : occ (pieces m hq i).1 = occ (pieces m hq j).1
  · simp only [e, and_self, and_true, ite_mul, zero_mul, mul_ite, mul_zero, pow_two]
    split_ifs <;> simp_all
  · have h : ¬ (occ (pieces m hq i).1 + occ (pieces m hq i).2 = v ∧
        occ (pieces m hq j).1 + occ (pieces m hq i).2 = v) :=
      fun p => e (add_right_cancel (p.1.trans p.2.symm))
    simp [h,e]

theorem formula (hq : q ≤ n) (v : Fin m → ℕ) :
    (marginal q (fockProj (n := n) v) * marginal q (fockProj (n := n) v)).trace =
      ((((∏ i, (v i).factorial : ℕ):ℂ) / (n.factorial:ℂ)) ^ 2) *
        (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
          occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℂ) := by
  rw [partial_trace hq]
  simp_rw [partial_entry hq]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

end Entropy

namespace Entropy

theorem positive {m n q : ℕ} (hq : q ≤ n) (v : Fin m → ℕ) (hv : v ∈ occPatterns m n) :
    0 < ((((∏ i, (v i).factorial : ℕ) : ℝ) / (n.factorial : ℝ)) ^ 2) *
      (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
        occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℝ) := by
  obtain ⟨i,hi⟩ := Multi.attain v hv
  refine mul_pos (pow_pos (div_pos ?_ ?_) _) ?_
  · exact Nat.cast_pos.mpr (Finset.prod_pos fun j _ => Nat.factorial_pos (v j))
  · exact Nat.cast_pos.mpr (Nat.factorial_pos n)
  · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(i,i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hi, rfl⟩⟩)

theorem occ_nonempty {m n : ℕ} (hm : 1 ≤ m) : (occPatterns m n).Nonempty :=
  ⟨_, Resolve.occ_mem (fun _ : Fin n => (⟨0,hm⟩ : Fin m))⟩

end Entropy

namespace Entropy

theorem jensen {ι : Type} (S : Finset ι) (h : S.Nonempty) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 < x i) :
    -Real.log ((S.card : ℝ)⁻¹ * ∑ i ∈ S, x i) ≤
      (S.card : ℝ)⁻¹ * ∑ i ∈ S, -Real.log (x i) := by
  let μ : ℝ := (S.card : ℝ)⁻¹ * ∑ i ∈ S, x i
  have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr h
  have hμ : 0 < μ := mul_pos (inv_pos.mpr hc) (Finset.sum_pos hx h)
  have hsum : (∑ i ∈ S, x i) = (S.card : ℝ) * μ := by
    unfold μ
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have hpoint (i : ι) (hi : i ∈ S) : -Real.log μ + 1 - x i / μ ≤ -Real.log (x i) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hx i hi) hμ)
    rw [Real.log_div (hx i hi).ne' hμ.ne'] at hlog
    linarith
  have ht := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div,
    hsum, mul_div_cancel_right₀ _ hμ.ne'] at ht
  change -Real.log μ ≤ _
  rw [inv_mul_eq_div, le_div_iff₀ hc]
  linarith only [ht]

end Entropy

open MvPowerSeries
noncomputable section
namespace PhotonicFormal

abbrev I := Fin 2 →₀ ℕ
abbrev S (R : Type) := MvPowerSeries (Fin 2) R
variable {R : Type} [Field R]

def deg (s : I) : ℕ := s 0 + s 1

/-- Euler operator, diagonal in the total-degree grading. -/ 
def E (f : S R) : S R := fun s => (deg s : R) * f s

def F (R : Type) [Field R] : S R := fun s => ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2

def H (R : Type) [Field R] : S R := fun s => ((s 0 : R) - (s 1 : R)) * F R s

lemma ec (s : I) (f : S R) : coeff s (E f) = (deg s : R) * coeff s f := rfl

lemma e_add (f g : S R) : E (f+g) = E f + E g := by
  ext s
  simp only [ec, map_add, mul_add]

lemma e_sub (f g : S R) : E (f-g) = E f - E g := by
  ext s
  simp only [ec, map_sub, mul_sub]

lemma e_mul (f g : S R) : E (f*g) = E f * g + f * E g := by
  ext s
  rw [ec, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  have h' : a+b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  subst s
  simp only [ec, deg, Finsupp.add_apply, Nat.cast_add]
  ring


lemma e_X (i : Fin 2) : E (X i : S R) = X i := by
  ext s
  rw [ec,coeff_X]
  split
  next h =>
    subst s
    fin_cases i <;> simp [deg]
  next => simp

lemma e_one : E (1 : S R) = 0 := by
  ext s
  rw [ec,coeff_one,map_zero]
  split
  next h => subst s; simp [deg]
  next => simp

lemma shift (s : I) (i : Fin 2) (f : S R) :
    coeff s (X i * f) = if s i = 0 then 0 else coeff (s - Finsupp.single i 1) f := by
  rw [coeff_mul]
  by_cases h : s i = 0
  · rw [if_pos h]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hm
    have eq : a+b=s := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have ha : a ≠ Finsupp.single i 1 := by
      intro bad
      subst a
      rw [← eq, Finsupp.add_apply, Finsupp.single_eq_same] at h
      omega
    simp [coeff_X, ha]
  · rw [if_neg h]
    have hx : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h)
    rw [Finset.sum_eq_single_of_mem (Finsupp.single i 1, s - Finsupp.single i 1)]
    · simp [coeff_X]
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_tsub_cancel_of_le hx)
    · rintro ⟨a,b⟩ hm hn
      have eq : a+b=s := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
      have ha : a ≠ Finsupp.single i 1 := by
        intro bad
        subst a
        exact hn (by rw [← eq, add_tsub_cancel_left])
      simp [coeff_X, ha]

lemma choose_up (a b : ℕ) :
    ((a+b).choose a : R) * (a+b+1 : R) = ((a+(b+1)).choose a : R) * (b+1:R) := by
  have t := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a=b+1 by omega, Nat.add_assoc] at t
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] using
    congrArg (fun n : ℕ => (n:R)) t

lemma choose_right (a b : ℕ) :
    ((a+b).choose a : R) * (a+b+1 : R) = (((a+1)+b).choose (a+1) : R) * (a+1:R) := by
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a:=a+1) (b:=b),
    Nat.add_comm a b, Nat.add_comm (a+1) b, add_comm (a:R) b]
  exact choose_up b a

lemma fc (s : I) : coeff s (F R) = ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2 := rfl

lemma hc (s : I) : coeff s (H R) = ((s 0 : R) - s 1) * coeff s (F R) := rfl

/-- The two contiguous relations after clearing the square of the total degree. -/
lemma shift_sq (s : I) (i : Fin 2) :
    (deg s : R)^2 * coeff s (X i * F R) = (s i : R)^2 * coeff s (F R) := by
  rw [shift]
  split
  next h => simp [h]
  next h =>
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    fin_cases i
    · change s 0 = k + 1 at hk
      simp only [Fin.zero_eta, Fin.isValue, fc, deg, Finsupp.tsub_apply, hk,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0),
        Nat.add_sub_cancel, tsub_zero, Nat.cast_add, Nat.cast_one]
      rw [← mul_pow,← mul_pow]
      congr 1
      rw [mul_comm, show (k:R)+1+s 1=k+s 1+1 by ring, choose_right, mul_comm]
    · change s 1 = k + 1 at hk
      simp only [Fin.mk_one, Fin.isValue, fc, deg, Finsupp.tsub_apply, hk,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1),
        Nat.add_sub_cancel, tsub_zero, Nat.cast_add, Nat.cast_one]
      rw [← mul_pow,← mul_pow]
      congr 1
      rw [mul_comm, ← add_assoc, choose_up, mul_comm]

lemma shift_hx (s : I) :
    coeff s (X 0 * H R) = ((s 0:R) - s 1 - 1) * coeff s (X 0 * F R) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [hc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma shift_hy (s : I) :
    coeff s (X 1 * H R) = ((s 0:R) - s 1 + 1) * coeff s (X 1 * F R) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [hc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma shift_e (s : I) (i : Fin 2) :
    coeff s (X i * E (F R)) = ((deg s:R)-1) * coeff s (X i * F R) := by
  have hy := ec s (X i * F R)
  rw [e_mul, e_X, map_add] at hy
  linear_combination hy

variable [CharZero R]

lemma deg_ne {s : I} (hs : s ≠ 0) : (deg s : R) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  intro h
  have ha : s 0 = 0 := by unfold deg at h; omega
  have hb : s 1 = 0 := by unfold deg at h; omega
  apply hs
  ext i
  fin_cases i <;> simp [ha,hb]

/-- The signed-degree series removes one factor of the total degree. -/
lemma H_eq :
    H R = (X 0 - X 1) * (E (F R) + F R) := by
  ext s
  simp only [hc,sub_mul,mul_add,map_sub,map_add,shift_e]
  by_cases hs : s = 0
  · subst s
    simp [shift]
  apply mul_left_cancel₀ (pow_ne_zero 2 (deg_ne hs : (deg s : R) ≠ 0))
  have hx := shift_sq (R:=R) s 0
  have hy := shift_sq (R:=R) s 1
  simp only [deg,Nat.cast_add] at hx hy ⊢
  linear_combination -((s 0:R)+s 1) * hx + ((s 0:R)+s 1) * hy

/-- An independent combination of the contiguous relations, linear in the Euler derivative. -/
lemma E_eq :
    E (F R) = (X 0 + X 1) * (E (F R) + E (F R) + F R) - (X 0 - X 1) * H R := by
  ext s
  simp only [add_mul,sub_mul,mul_add,map_sub,map_add,ec,shift_e,shift_hx,shift_hy]
  by_cases hs : s = 0
  · subst s
    simp [shift,deg]
  apply mul_left_cancel₀ (pow_ne_zero 2 (deg_ne hs : (deg s : R) ≠ 0))
  have hx := shift_sq (R:=R) s 0
  have hy := shift_sq (R:=R) s 1
  simp only [deg,Nat.cast_add] at hx hy ⊢
  linear_combination -((s 0:R)+3*s 1) * hx - (3*(s 0:R)+s 1) * hy

def Q (R : Type) [Field R] : S R :=
  1 - (X 0 + X 1) - (X 0 + X 1) + (X 0 - X 1)*(X 0 - X 1)

/-- Eliminate the signed degree to see that the product has no positive homogeneous terms. -/
lemma e_zero : E ((F R)^2 * Q R) = 0 := by
  have h := E_eq (R:=R)
  rw [H_eq] at h
  simp only [Q,pow_two,e_add,e_sub,e_mul,e_X,e_one]
  linear_combination 2 * F R * h

lemma eq_one (f : S R) (he : E f = 0) (hc0 : constantCoeff f = 1) : f = 1 := by
  ext s
  rw [coeff_one]
  split
  next h =>
    subst s
    rw [coeff_zero_eq_constantCoeff]
    exact hc0
  next h =>
    have hz := ec s f
    rw [he,map_zero] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (deg_ne h)

theorem identity (R : Type) [Field R] [CharZero R] :
    (let F : MvPowerSeries (Fin 2) R := fun s => ((Nat.choose (s 0 + s 1) (s 0) : R)) ^ 2
     F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1) := by
  have hq : (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2 : S R) = Q R := by
    unfold Q
    ring
  dsimp only
  rw [hq]
  apply eq_one _ e_zero
  have hF : constantCoeff (F R) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, fc]
    simp
  simp [Q,hF]

end PhotonicFormal
end
noncomputable section
namespace PhotonicFormal

def J (f : S ℝ) : S ℝ := fun s => ((s 0:ℝ) - s 1) * f s

lemma jc (s : I) (f : S ℝ) : coeff s (J f) = ((s 0:ℝ)-s 1) * coeff s f := rfl

lemma j_mul (f g : S ℝ) : J (f*g) = J f * g + f * J g := by
  ext s
  rw [jc, map_add, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ h
  have h' : a+b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  subst s
  simp only [jc, Finsupp.add_apply, Nat.cast_add]
  ring

lemma j_one : J 1 = 0 := by
  ext s
  rw [jc,coeff_one,map_zero (coeff s)]
  split
  next h => subst s; simp
  next => simp

lemma E_power (m : ℕ) :
    E ((F ℝ)^m) = (X 0 + X 1) * (E ((F ℝ)^m) + E ((F ℝ)^m) + m • ((F ℝ)^m)) -
      (X 0 - X 1) * J ((F ℝ)^m) := by
  induction m with
  | zero => simp [e_one,j_one]
  | succ m ih =>
    have h : E (F ℝ) = (X 0 + X 1) * (E (F ℝ)+E (F ℝ)+F ℝ) -
        (X 0 - X 1) * J (F ℝ) := E_eq
    rw [pow_succ,e_mul,j_mul]
    simp only [nsmul_eq_mul,Nat.cast_succ] at ih ⊢
    linear_combination F ℝ * ih + ((F ℝ)^m) * h

lemma xj (s : I) (f : S ℝ) :
    coeff s (X 0 * J f) = ((s 0:ℝ) - s 1 - 1) * coeff s (X 0 * f) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [jc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1:Fin 2) ≠ 0), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma yj (s : I) (f : S ℝ) :
    coeff s (X 1 * J f) = ((s 0:ℝ) - s 1 + 1) * coeff s (X 1 * f) := by
  rw [shift,shift]
  split
  next => simp
  next h =>
    simp only [jc, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0:Fin 2) ≠ 1), tsub_zero,
      Nat.cast_sub (Nat.pos_of_ne_zero h), Nat.cast_one]
    ring

lemma xe (s : I) (i : Fin 2) (f : S ℝ) :
    coeff s (X i * E f) = ((deg s:ℝ)-1) * coeff s (X i * f) := by
  have hy := ec s (X i * f)
  rw [e_mul,e_X,map_add] at hy
  linear_combination hy

theorem pow_rec (k : ℕ) (s : I) :
    (deg s:ℝ) * coeff s ((F ℝ)^(k+1)) =
      ((deg s:ℝ)+k+2*s 1) * coeff s (X 0 * (F ℝ)^(k+1)) +
      ((deg s:ℝ)+k+2*s 0) * coeff s (X 1 * (F ℝ)^(k+1)) := by
  rw [← ec,E_power]
  simp only [add_mul,sub_mul,mul_add,mul_smul_comm,map_add,map_sub,map_nsmul,
    xj,yj,xe,deg]
  simp only [nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

def rise (a : ℝ) (k : ℕ) := (ascPochhammer ℝ k).eval a

lemma rise_step (a : ℝ) (k : ℕ) : rise a (k+1) = rise a k * (a+k) := by
  simp [rise,ascPochhammer_succ_right]

lemma rise_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rise a k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [rise_step]
    positivity

def P (k a b : ℕ) : ℝ :=
  ((a+b+k).choose (a+b) : ℝ) * ((a+b).choose a : ℝ) *
    rise (1+(k:ℝ)/2) (a+b) / (rise (1+(k:ℝ)/2) a * rise (1+(k:ℝ)/2) b)

lemma P_symm (k a b : ℕ) : P k a b = P k b a := by
  unfold P
  rw [Nat.choose_symm_add (a:=a) (b:=b), Nat.add_comm a b, mul_comm (rise _ a)]

lemma choose_comp (k a b : ℕ) :
    ((a+b:ℝ)+1+k) * ((a+b+k).choose (a+b) : ℝ) * ((a+b).choose a : ℝ) =
      ((a:ℝ)+1) * ((a+b+1+k).choose (a+b+1) : ℝ) * ((a+b+1).choose (a+1) : ℝ) := by
  have h := choose_right (R:=ℝ) (a+b) k
  have g := choose_right (R:=ℝ) a b
  rw [show a+1+b=a+b+1 by omega] at g
  simp only [Nat.cast_add] at h
  linear_combination ((a+b).choose a : ℝ) * h + ((a+b+1+k).choose (a+b+1) : ℝ) * g


lemma step_aux (u v p q x y r s t : ℝ) (h : u*p = v*q) (hy : y ≠ 0) :
    u*x * (p*r / (s*t)) = v*y * (q*(r*x) / (s*y*t)) := by
  rw [show s*y*t = (s*t)*y by ring, ← div_div (q * (r*x)) (s*t) y, mul_assoc v, mul_div_cancel₀ _ hy]
  simp only [div_eq_mul_inv]
  linear_combination x * r * ((s*t)⁻¹) * h

lemma P_step (k a b : ℕ) :
    ((a+b:ℝ)+1+k) * ((a+b:ℝ)+1+k/2) * P k a b =
      ((a:ℝ)+1) * ((a:ℝ)+1+k/2) * P k (a+1) b := by
  have h := choose_comp k a b
  unfold P
  rw [show a+1+b=a+b+1 by omega,rise_step,rise_step]
  simp only [Nat.cast_add]
  rw [show (a:ℝ)+b+1+k/2=1+k/2+(a+b:ℝ) by ring,
      show (a:ℝ)+1+k/2=1+k/2+(a:ℝ) by ring]
  apply step_aux
  · simpa only [mul_assoc] using h
  · positivity

lemma P_x (k a b : ℕ) :
    ((a+b:ℝ)+k) * ((a+b:ℝ)+k/2) * (if a = 0 then 0 else P k (a-1) b) =
      (a:ℝ) * ((a:ℝ)+k/2) * P k a b := by
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.cast_succ]
    rw [show (a:ℝ)+1+b=a+b+1 by ring]
    exact P_step k a b

lemma P_y (k a b : ℕ) :
    ((a+b:ℝ)+k) * ((a+b:ℝ)+k/2) * (if b = 0 then 0 else P k a (b-1)) =
      (b:ℝ) * ((b:ℝ)+k/2) * P k a b := by
  rw [P_symm k a (b-1),P_symm k a b,add_comm (a:ℝ) b]
  exact P_x k b a

lemma P_rec (k a b : ℕ) (hn : 0 < a+b) :
    (a+b:ℝ) * P k a b =
      ((a+b:ℝ)+k+2*b) * (if a=0 then 0 else P k (a-1) b) +
      ((a+b:ℝ)+k+2*a) * (if b=0 then 0 else P k a (b-1)) := by
  have h : (0:ℝ)<a+b := by exact_mod_cast hn
  apply mul_left_cancel₀ (show ((a+b:ℝ)+k) * ((a+b:ℝ)+k/2) ≠ 0 by positivity)
  linear_combination -((a+b:ℝ)+k+2*b) * P_x k a b - ((a+b:ℝ)+k+2*a) * P_y k a b

theorem coeff_P (k : ℕ) (s : I) :
    coeff s ((F ℝ)^(k+1)) = P k (s 0) (s 1) := by
  induction s using (measure deg).wf.induction with
  | h s ih =>
    by_cases hzero : s = 0
    · subst s
      have hF : constantCoeff (F ℝ) = 1 := by
        rw [← coeff_zero_eq_constantCoeff,fc]
        simp
      rw [coeff_zero_eq_constantCoeff, map_pow, hF]
      simp [P,rise]
    have hn : 0 < s 0 + s 1 := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply deg_ne hzero (R:=ℝ)
      simp [deg,hz]
    have hx : coeff s (X 0 * (F ℝ)^(k+1)) =
        if s 0 = 0 then 0 else P k (s 0-1) (s 1) := by
      rw [shift]
      split
      next => rfl
      next h =>
        have lt : deg (s - Finsupp.single 0 1) < deg s := by
          simp [deg,Finsupp.tsub_apply]
          omega
        rw [ih _ lt]
        simp [Finsupp.tsub_apply]
    have hy : coeff s (X 1 * (F ℝ)^(k+1)) =
        if s 1 = 0 then 0 else P k (s 0) (s 1-1) := by
      rw [shift]
      split
      next => rfl
      next h =>
        have lt : deg (s - Finsupp.single 1 1) < deg s := by
          simp [deg,Finsupp.tsub_apply]
          omega
        rw [ih _ lt]
        simp [Finsupp.tsub_apply]
    apply mul_left_cancel₀ (deg_ne hzero (R:=ℝ))
    rw [pow_rec,hx,hy]
    simpa only [deg,Nat.cast_add] using (P_rec k (s 0) (s 1) hn).symm

theorem coeff_pow (m : ℕ) (hm : 1 ≤ m) (s : I) :
    coeff s ((F ℝ)^m) = (Nat.choose (deg s + m - 1) (deg s) : ℝ) *
      (Nat.choose (deg s) (s 0) : ℝ) * rise (((m:ℝ)+1)/2) (deg s) /
      (rise (((m:ℝ)+1)/2) (s 0) * rise (((m:ℝ)+1)/2) (s 1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.succ_eq_add_one, coeff_P]
  rw [show deg s + (k + 1) - 1 = deg s + k by omega]
  rw [show (((↑(k+1:ℕ):ℝ)+1)/2)=1+(k:ℝ)/2 by push_cast; ring]
  rfl
end PhotonicFormal
end

namespace PhotonicFormal

theorem normalizing_coeff (m n : ℕ) (hm : 1 ≤ m) (t : I)
    (ht : t 0 = n) (ht' : t 1 = 0) :
    coeff t ((F ℝ)^m) = (Nat.choose (n+m-1) n : ℝ) := by
  have hpos := rise_pos (a:=((m:ℝ)+1)/2) (by positivity) n
  rw [coeff_pow m hm, deg, ht,ht',Nat.add_zero,Nat.choose_self,Nat.cast_one,mul_one,
    show rise (((m:ℝ)+1)/2) 0 = 1 by simp [rise],mul_one,mul_div_cancel_right₀ _ hpos.ne']

lemma cancel_coeff (d c a b : ℝ) (hd : d ≠ 0) (hc : c ≠ 0) :
    d⁻¹ * (d*c*a/b/c^2) = 1/c*a/b := by
  by_cases hb : b = 0
  · simp [hb]
  field_simp

theorem normalized (m n q : ℕ) (hm : 1 ≤ m) (hq : q ≤ n)
    (s t : I) (hs : s 0 = q) (hs' : s 1 = n-q) (ht : t 0 = n) (ht' : t 1 = 0) :
    (coeff t ((F ℝ)^m))⁻¹ * (coeff s ((F ℝ)^m) / (Nat.choose n q : ℝ)^2) =
       1 / (Nat.choose n q : ℝ) * rise (((m:ℝ)+1)/2) n /
         (rise (((m:ℝ)+1)/2) q * rise (((m:ℝ)+1)/2) (n-q)) := by
  rw [normalizing_coeff m n hm t ht ht',coeff_pow m hm,deg,hs,hs',Nat.add_sub_of_le hq]
  apply cancel_coeff
  · exact_mod_cast (Nat.choose_pos (show n ≤ n+m-1 by omega)).ne'
  · exact_mod_cast (Nat.choose_pos hq).ne'

end PhotonicFormal

namespace PhotonicFormal
open Finset PhotonicLXEB
noncomputable section
def xy (a b : ℕ) : I := Finsupp.equivFunOnFinite.symm ![a,b]
@[simp] lemma xy0 (a b : ℕ) : xy a b 0 = a := by simp [xy]
@[simp] lemma xy1 (a b : ℕ) : xy a b 1 = b := by simp [xy]

lemma sum_coord {m : ℕ} (l : Fin m →₀ I) (i : Fin 2) :
    (∑ j, l j) i = ∑ j, l j i := Finsupp.finsetSum_apply _ _ _

lemma expansion (m q r : ℕ) :
    coeff (xy q r) ((F ℝ)^m) =
      ∑ a ∈ occPatterns m q, ∑ b ∈ occPatterns m r, ∏ i, ((Nat.choose (a i+b i) (a i) : ℝ)^2) := by
  classical
  have hp : (F ℝ)^m = ∏ _ : Fin m, F ℝ := by simp
  rw [hp, MvPowerSeries.coeff_prod, ← Finset.sum_product']
  refine Finset.sum_bij' (fun l _ => (fun i => l i 0, fun i => l i 1))
    (fun p _ => Finsupp.equivFunOnFinite.symm (fun i => xy (p.1 i) (p.2 i))) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    have he := (mem_finsuppAntidiag.mp hl).1
    simp only [mem_product, occPatterns, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by rw [← sum_coord,he,xy0],by rw [← sum_coord,he,xy1]⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_product,occPatterns,Finset.Nat.mem_antidiagonalTuple] at hp
    refine mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩
    apply Finsupp.ext
    intro i
    rw [sum_coord]
    fin_cases i <;> simp [hp.1,hp.2]
  · intro l _
    apply Finsupp.ext
    intro j
    apply Finsupp.ext
    intro i
    fin_cases i <;> simp
  · rintro ⟨a,b⟩ _
    simp
  · intro l _
    exact Finset.prod_congr rfl fun i _ => rfl

lemma card_of_expansion (m n : ℕ) :
    coeff (xy n 0) ((F ℝ)^m) = ((occPatterns m n).card : ℝ) := by
  rw [expansion]
  simp [occPatterns, Finset.Nat.antidiagonalTuple_zero_right]

end
end PhotonicFormal

open Matrix PhotonicLXEB PhotonicFormal

theorem solution (m n q : ℕ) (hm : 1 ≤ m) (hq : q ≤ n) :
    ((occPatterns m n).card : ℂ)⁻¹ *
        ∑ v ∈ occPatterns m n,
          (marginal q (fockProj (n := n) v) * marginal q (fockProj (n := n) v)).trace =
      (((1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q)) : ℝ) : ℂ) ∧
    -Real.log ((1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q))) ≤
      ((occPatterns m n).card : ℝ)⁻¹ *
        ∑ v ∈ occPatterns m n, renyi2 (marginal q (fockProj (n := n) v)) := by
  classical
  let p := fun v : Fin m → ℕ =>
    ((((∏ i, (v i).factorial : ℕ) : ℝ) / (n.factorial : ℝ)) ^ 2) *
      (((Finset.univ : Finset (Tup m n × Tup m n)).filter (fun x =>
        occ x.1 = v ∧ occ x.2 = v ∧ occ (x.1 ∘ Fin.castLE hq) = occ (x.2 ∘ Fin.castLE hq))).card : ℝ)
  have htr (v : Fin m → ℕ) :
      (marginal q (fockProj (n := n) v) * marginal q (fockProj (n := n) v)).trace = (p v : ℂ) := by
    rw [Entropy.formula hq]
    simp only [p, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast]
  have h := normalized m n q hm hq (xy q (n-q)) (xy n 0)
    (xy0 ..) (xy1 ..) (xy0 ..) (xy1 ..)
  rw [card_of_expansion, expansion, ← PhotonicLXEB.Multi.weighted (m:=m) hq] at h
  have hmean : ((occPatterns m n).card : ℝ)⁻¹ * ∑ v ∈ occPatterns m n, p v =
      (1 / (Nat.choose n q : ℝ)) * poch (((m : ℝ) + 1) / 2) n /
        (poch (((m : ℝ) + 1) / 2) q * poch (((m : ℝ) + 1) / 2) (n - q)) := h
  rw [← hmean]
  constructor
  · simp only [htr, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
      Complex.ofReal_natCast]
  · simp only [renyi2, htr, Complex.ofReal_re]
    exact Entropy.jensen _ (Entropy.occ_nonempty hm) p (Entropy.positive hq)
