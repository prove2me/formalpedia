-- Prove2me | solution 1 for HasseHSG.Generator.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:57:27.367938+00:00
-- url     : https://prove2.me/submissions/23b95efc-3589-47f8-8de4-a49ec648044e

import Mathlib
import Definitions.hex_11.hex_d1.Def_HasseHSG_Generator_QDifference

open HasseHSG.Generator

namespace P2M_04c6745e

open MvPolynomial

section DegFam

/-- A filtration of a commutative ring by "degree ≤ N" predicates. -/
structure DegFam (R : Type*) [CommRing R] where
  P : ℕ → R → Prop
  zero : ∀ N, P N 0
  add : ∀ N a b, P N a → P N b → P N (a + b)
  neg : ∀ N a, P N a → P N (-a)
  mul : ∀ M N a b, P M a → P N b → P (M + N) (a * b)
  one : P 0 1
  mono : ∀ M N a, M ≤ N → P M a → P N a

variable {R : Type*} [CommRing R] {σ : Type*}

/-- All coefficients satisfy the degree bound. -/
def MB (D : DegFam R) (N : ℕ) (p : MvPolynomial σ R) : Prop := ∀ m, D.P N (p.coeff m)

variable (D : DegFam R)

lemma DegFam.sum_mem {ι : Type*} (s : Finset ι) (f : ι → R) (N : ℕ) (h : ∀ i ∈ s, D.P N (f i)) :
    D.P N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero N
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact D.add _ _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma MB_add {N : ℕ} {p q : MvPolynomial σ R} (hp : MB D N p) (hq : MB D N q) :
    MB D N (p + q) := fun m => by
  rw [coeff_add]
  exact D.add _ _ _ (hp m) (hq m)

lemma MB_neg {N : ℕ} {p : MvPolynomial σ R} (hp : MB D N p) : MB D N (-p) := fun m => by
  rw [coeff_neg]
  exact D.neg _ _ (hp m)

lemma MB_sub {N : ℕ} {p q : MvPolynomial σ R} (hp : MB D N p) (hq : MB D N q) :
    MB D N (p - q) := by
  rw [sub_eq_add_neg]
  exact MB_add D hp (MB_neg D hq)

lemma MB_mono {M N : ℕ} (h : M ≤ N) {p : MvPolynomial σ R} (hp : MB D M p) : MB D N p :=
  fun m => D.mono _ _ _ h (hp m)

lemma MB_mul {M N : ℕ} {p q : MvPolynomial σ R} (hp : MB D M p) (hq : MB D N q) :
    MB D (M + N) (p * q) := fun m => by
  classical
  rw [coeff_mul]
  exact D.sum_mem _ _ _ fun x _ => D.mul _ _ _ _ (hp _) (hq _)

lemma MB_C {N : ℕ} {c : R} (hc : D.P N c) : MB D N (C c : MvPolynomial σ R) := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact D.zero N

lemma MB_X (i : σ) : MB D 0 (X i : MvPolynomial σ R) := fun m => by
  classical
  rw [coeff_X']
  split_ifs
  · exact D.one
  · exact D.zero 0

lemma MB_one : MB D 0 (1 : MvPolynomial σ R) := by
  rw [← C_1]
  exact MB_C D D.one

lemma MB_pow {N : ℕ} {p : MvPolynomial σ R} (hp : MB D N p) (k : ℕ) : MB D (N * k) (p ^ k) := by
  induction k with
  | zero => simpa using MB_one D
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact MB_mul D ih hp

lemma MB_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (N : ι → ℕ)
    (h : ∀ i ∈ s, MB D (N i) (f i)) : MB D (∑ i ∈ s, N i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MB_one D
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact MB_mul D (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma MB_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) (N : ℕ)
    (h : ∀ i ∈ s, MB D N (f i)) : MB D N (∑ i ∈ s, f i) := fun m => by
  rw [coeff_sum]
  exact D.sum_mem _ _ _ fun i hi => h i hi m

end DegFam

section Families

/-- The `t`-degree filtration on `A[t]`. -/
def tDeg (A : Type*) [CommRing A] : DegFam (Polynomial A) where
  P N p := p.natDegree ≤ N
  zero N := by simp
  add N a b ha hb := (Polynomial.natDegree_add_le a b).trans (max_le ha hb)
  neg N a ha := by rwa [Polynomial.natDegree_neg]
  mul M N a b ha hb := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ha hb)
  one := by simp
  mono M N a h ha := ha.trans h

/-- The `q`-degree filtration on `F[q][t]`. -/
def qDeg (F : Type*) [Field F] : DegFam (Polynomial (Polynomial F)) where
  P N c := ∀ j, (c.coeff j).natDegree ≤ N
  zero N := by simp
  add N a b ha hb j := by
    rw [Polynomial.coeff_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (ha j) (hb j))
  neg N a ha j := by rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]; exact ha j
  mul M N a b ha hb j := by
    rw [Polynomial.coeff_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro x _
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (ha _) (hb _))
  one j := by
    rw [Polynomial.coeff_one]
    split_ifs <;> simp
  mono M N a h ha j := (ha j).trans h

end Families

section FamLemmas

lemma DegFam.prod_mem {R : Type*} [CommRing R] (D : DegFam R) {ι : Type*} (s : Finset ι)
    (f : ι → R) (N : ι → ℕ) (h : ∀ i ∈ s, D.P (N i) (f i)) :
    D.P (∑ i ∈ s, N i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.one
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact D.mul _ _ _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma DegFam.sub_mem {R : Type*} [CommRing R] (D : DegFam R) (N : ℕ) (a b : R)
    (ha : D.P N a) (hb : D.P N b) : D.P N (a - b) := by
  rw [sub_eq_add_neg]
  exact D.add _ _ _ ha (D.neg _ _ hb)

lemma DegFam.pow_mem {R : Type*} [CommRing R] (D : DegFam R) (N : ℕ) (a : R)
    (ha : D.P N a) (k : ℕ) : D.P (N * k) (a ^ k) := by
  induction k with
  | zero => simpa using D.one
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact D.mul _ _ _ _ ih ha

lemma qDeg_C {F : Type*} [Field F] (N : ℕ) (c : Polynomial F) (hc : c.natDegree ≤ N) :
    (qDeg F).P N (Polynomial.C c) := by
  intro j
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hc
  · simp

lemma qDeg_X {F : Type*} [Field F] : (qDeg F).P 0 (Polynomial.X : Polynomial (Polynomial F)) := by
  intro j
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

end FamLemmas

section Construction

variable {A : Type*} [CommRing A] {n : ℕ}

lemma natDegree_C_mul_X_le' {R : Type*} [Semiring R] (c : R) :
    (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

/-- `s(t) = ∏ᵢ (1 - aᵢ t)`. -/
noncomputable def sP (aA : Fin n → A) : Polynomial A :=
  ∏ i, (1 - Polynomial.C (aA i) * Polynomial.X)

/-- `ĉᵢ(t) = aᵢ ∏_{j ≠ i} (1 - aⱼ t)`. -/
noncomputable def chat (aA : Fin n → A) (i : Fin n) : Polynomial A :=
  Polynomial.C (aA i) * ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (aA j) * Polynomial.X)

/-- `u = (q - 1) t`. -/
noncomputable def uP (qA : A) : Polynomial A := Polynomial.C (qA - 1) * Polynomial.X

/-- The polynomial `Q_d(t) (σ_q f - f)` written over `A[t][x]`. -/
noncomputable def Pop (qA : A) (aA : Fin n → A) (d : ℕ) (f : MvPolynomial (Fin n) (Polynomial A)) :
    MvPolynomial (Fin n) (Polynomial A) :=
  ∑ m ∈ f.support, C (sP aA ^ (d - ∑ i, m i)) *
    (C ((f.coeff m).comp (Polynomial.C qA * Polynomial.X)) *
        ∏ i, (C (sP aA) * X i + C (uP qA * chat aA i)) ^ (m i) -
      C (f.coeff m) * ∏ i, (C (sP aA) * X i) ^ (m i))

lemma sum_le_totalDegree' {R : Type*} [CommSemiring R] {f : MvPolynomial (Fin n) R}
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) : ∑ i, m i ≤ f.totalDegree := by
  have := le_totalDegree hm
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

lemma Pop_dvd (qA : A) (aA : Fin n → A) (d : ℕ) (f : MvPolynomial (Fin n) (Polynomial A)) :
    C (uP qA) ∣ Pop qA aA d f := by
  apply Finset.dvd_sum
  intro m _
  apply Dvd.dvd.mul_left
  have h1 : C (uP qA) ∣ ∏ i, (C (sP aA) * X i + C (uP qA * chat aA i)) ^ (m i) -
      ∏ i, (C (sP aA) * X i : MvPolynomial (Fin n) (Polynomial A)) ^ (m i) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
    simp only [map_prod, map_pow, map_add]
    have h0 : ∀ i, Ideal.Quotient.mk (Ideal.span {C (uP qA)})
        (C (uP qA * chat aA i) : MvPolynomial (Fin n) (Polynomial A)) = 0 := by
      intro i
      rw [Ideal.Quotient.eq_zero_iff_mem, C_mul, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    simp only [h0, add_zero]
  have h2 : uP qA ∣ (f.coeff m).comp (Polynomial.C qA * Polynomial.X) - f.coeff m := by
    have e : Polynomial.C qA * Polynomial.X = Polynomial.X + uP qA := by
      simp only [uP, Polynomial.C_sub, Polynomial.C_1]
      ring
    have h3 := Polynomial.sub_dvd_eval_sub (Polynomial.X + uP qA) Polynomial.X
      ((f.coeff m).map Polynomial.C)
    rw [Polynomial.eval_map, Polynomial.eval_map, add_sub_cancel_left, Polynomial.eval₂_C_X] at h3
    rw [e]
    exact h3
  have e : ∀ (F1 F0 : Polynomial A) (P1 P0 : MvPolynomial (Fin n) (Polynomial A)),
      C F1 * P1 - C F0 * P0 = C F1 * (P1 - P0) + C (F1 - F0) * P0 := by
    intro F1 F0 P1 P0
    rw [C_sub]
    ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left (map_dvd C h2) _)

lemma Pop_totalDegree [Nontrivial A] (qA : A) (aA : Fin n → A) (d : ℕ)
    (f : MvPolynomial (Fin n) (Polynomial A)) :
    (Pop qA aA d f).totalDegree ≤ f.totalDegree := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro m hm
  have hY : ∀ (Y : Fin n → MvPolynomial (Fin n) (Polynomial A)), (∀ i, (Y i).totalDegree ≤ 1) →
      (∏ i, Y i ^ (m i)).totalDegree ≤ ∑ i, m i := by
    intro Y hY
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    calc m i * (Y i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hY i)
      _ = m i := mul_one _
  have hX : ∀ i, (C (sP aA) * X i : MvPolynomial (Fin n) (Polynomial A)).totalDegree ≤ 1 := by
    intro i
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, totalDegree_X]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (hY _ fun i => ?_).trans (sum_le_totalDegree' hm)
    refine (totalDegree_add _ _).trans (max_le (hX i) ?_)
    rw [totalDegree_C]
    exact Nat.zero_le _
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hY _ hX).trans (sum_le_totalDegree' hm)

lemma natDegree_one_sub_le (c : A) : (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact natDegree_C_mul_X_le' c

lemma natDegree_sP_le (aA : Fin n → A) : (sP aA).natDegree ≤ n := by
  unfold sP
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      (1 - Polynomial.C (aA i) * Polynomial.X).natDegree ≤ 1 :=
    fun i _ => natDegree_one_sub_le (aA i)
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  simp

lemma natDegree_uchat_le (qA : A) (aA : Fin n → A) (i : Fin n) :
    (uP qA * chat aA i).natDegree ≤ n := by
  have h1 : (uP qA).natDegree ≤ 1 := natDegree_C_mul_X_le' _
  have h2 : (chat aA i).natDegree ≤ n - 1 := by
    unfold chat
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have h : ∀ j ∈ (Finset.univ.erase i : Finset (Fin n)),
        (1 - Polynomial.C (aA j) * Polynomial.X).natDegree ≤ 1 :=
      fun j _ => natDegree_one_sub_le (aA j)
    refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
    simp [Finset.card_erase_of_mem]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
  refine (Polynomial.natDegree_mul_le).trans ?_
  omega

lemma Pop_tdeg (qA : A) (aA : Fin n → A) (d : ℕ) (f : MvPolynomial (Fin n) (Polynomial A))
    (N : ℕ) (hN : MB (tDeg A) N f) (hf : f.totalDegree ≤ d) :
    MB (tDeg A) (N + n * d) (Pop qA aA d f) := by
  apply MB_sum
  intro m hm
  have hmd : ∑ i, m i ≤ d := (sum_le_totalDegree' hm).trans hf
  have hs : MB (tDeg A) (n * (d - ∑ i, m i))
      (C (sP aA ^ (d - ∑ i, m i)) : MvPolynomial (Fin n) (Polynomial A)) := by
    apply MB_C
    change (sP aA ^ (d - ∑ i, m i)).natDegree ≤ n * (d - ∑ i, m i)
    refine (Polynomial.natDegree_pow_le).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (natDegree_sP_le aA)
  have hsX : ∀ i, MB (tDeg A) n (C (sP aA) * X i : MvPolynomial (Fin n) (Polynomial A)) := by
    intro i
    have := MB_mul (tDeg A) (MB_C (tDeg A) (σ := Fin n) (natDegree_sP_le aA)) (MB_X (tDeg A) i)
    simpa using this
  have hY1 : ∀ i, MB (tDeg A) n
      (C (sP aA) * X i + C (uP qA * chat aA i) : MvPolynomial (Fin n) (Polynomial A)) := by
    intro i
    exact MB_add _ (hsX i) (MB_C (tDeg A) (natDegree_uchat_le qA aA i))
  have hP1 : MB (tDeg A) (n * ∑ i, m i)
      (∏ i, (C (sP aA) * X i + C (uP qA * chat aA i)) ^ (m i)) := by
    have := MB_prod (tDeg A) Finset.univ _ (fun i => n * m i)
      (fun i _ => MB_pow (tDeg A) (hY1 i) (m i))
    rwa [← Finset.mul_sum] at this
  have hP0 : MB (tDeg A) (n * ∑ i, m i) (∏ i, (C (sP aA) * X i) ^ (m i)) := by
    have := MB_prod (tDeg A) Finset.univ _ (fun i => n * m i)
      (fun i _ => MB_pow (tDeg A) (hsX i) (m i))
    rwa [← Finset.mul_sum] at this
  have hF1 : MB (tDeg A) N
      (C ((f.coeff m).comp (Polynomial.C qA * Polynomial.X)) :
        MvPolynomial (Fin n) (Polynomial A)) := by
    apply MB_C
    change ((f.coeff m).comp (Polynomial.C qA * Polynomial.X)).natDegree ≤ N
    refine (Polynomial.natDegree_comp_le).trans ?_
    have h1 : (Polynomial.C qA * Polynomial.X).natDegree ≤ 1 := natDegree_C_mul_X_le' _
    have h2 : (f.coeff m).natDegree ≤ N := hN m
    calc (f.coeff m).natDegree * (Polynomial.C qA * Polynomial.X).natDegree
        ≤ (f.coeff m).natDegree * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ N := by rw [mul_one]; exact h2
  have hF0 : MB (tDeg A) N (C (f.coeff m) : MvPolynomial (Fin n) (Polynomial A)) :=
    MB_C _ (hN m)
  have := MB_mul _ hs (MB_sub _ (MB_mul _ hF1 hP1) (MB_mul _ hF0 hP0))
  refine MB_mono _ ?_ this
  have : n * (d - ∑ i, m i) + n * ∑ i, m i = n * d := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hmd]
  omega

end Construction

section QDeg

variable {F : Type*} [Field F] {n : ℕ}

lemma qDeg_one_sub (c : F) :
    (qDeg F).P 0 (1 - Polynomial.C (Polynomial.C c) * Polynomial.X) := by
  apply DegFam.sub_mem _ _ _ _ (qDeg F).one
  have := (qDeg F).mul _ _ _ _ (qDeg_C 0 (Polynomial.C c) (by simp)) qDeg_X
  simpa using this

lemma Pop_qdeg (a : Fin n → F) (d : ℕ) (f : MvPolynomial (Fin n) (Polynomial (Polynomial F)))
    (Q T : ℕ) (hQ : MB (qDeg F) Q f) (hT : MB (tDeg _) T f) (hf : f.totalDegree ≤ d) :
    MB (qDeg F) (Q + T + d) (Pop Polynomial.X (fun i => Polynomial.C (a i)) d f) := by
  apply MB_sum
  intro m hm
  have hmd : ∑ i, m i ≤ d := (sum_le_totalDegree' hm).trans hf
  have hsP : (qDeg F).P 0 (sP (fun i => Polynomial.C (a i))) := by
    unfold sP
    have := DegFam.prod_mem (qDeg F) Finset.univ _ (fun _ => 0) (fun i _ => qDeg_one_sub (a i))
    simpa using this
  have hchat : ∀ i, (qDeg F).P 0 (chat (fun i => Polynomial.C (a i)) i) := by
    intro i
    unfold chat
    have h1 := DegFam.prod_mem (qDeg F) (Finset.univ.erase i) _ (fun _ => 0)
      (fun j _ => qDeg_one_sub (a j))
    have := (qDeg F).mul _ _ _ _ (qDeg_C 0 (Polynomial.C (a i)) (by simp)) h1
    simpa using this
  have hu : (qDeg F).P 1 (uP (Polynomial.X : Polynomial F)) := by
    unfold uP
    have h1 : (Polynomial.X - 1 : Polynomial F).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_X_le
    have := (qDeg F).mul _ _ _ _ (qDeg_C 1 _ h1) qDeg_X
    simpa using this
  have hs : MB (qDeg F) 0 (C (sP (fun i => Polynomial.C (a i)) ^ (d - ∑ i, m i)) :
      MvPolynomial (Fin n) (Polynomial (Polynomial F))) := by
    apply MB_C
    have := DegFam.pow_mem (qDeg F) 0 _ hsP (d - ∑ i, m i)
    simpa using this
  have hsX : ∀ i, MB (qDeg F) 0 (C (sP (fun i => Polynomial.C (a i))) * X i :
      MvPolynomial (Fin n) (Polynomial (Polynomial F))) := by
    intro i
    have := MB_mul (qDeg F) (MB_C (qDeg F) (σ := Fin n) hsP) (MB_X (qDeg F) i)
    simpa using this
  have hY1 : ∀ i, MB (qDeg F) 1 (C (sP (fun i => Polynomial.C (a i))) * X i +
      C (uP Polynomial.X * chat (fun i => Polynomial.C (a i)) i) :
        MvPolynomial (Fin n) (Polynomial (Polynomial F))) := by
    intro i
    refine MB_add _ (MB_mono _ (Nat.zero_le 1) (hsX i)) (MB_C _ ?_)
    have := (qDeg F).mul _ _ _ _ hu (hchat i)
    simpa using this
  have hP1 : MB (qDeg F) (∑ i, m i) (∏ i, (C (sP (fun i => Polynomial.C (a i))) * X i +
      C (uP Polynomial.X * chat (fun i => Polynomial.C (a i)) i)) ^ (m i)) := by
    have := MB_prod (qDeg F) Finset.univ _ (fun i => 1 * m i)
      (fun i _ => MB_pow (qDeg F) (hY1 i) (m i))
    simpa using this
  have hP0 : MB (qDeg F) 0 (∏ i, (C (sP (fun i => Polynomial.C (a i))) * X i) ^ (m i)) := by
    have := MB_prod (qDeg F) Finset.univ _ (fun i => 0 * m i)
      (fun i _ => MB_pow (qDeg F) (hsX i) (m i))
    simpa using this
  have hF1 : MB (qDeg F) (Q + T) (C ((f.coeff m).comp (Polynomial.C Polynomial.X * Polynomial.X)) :
      MvPolynomial (Fin n) (Polynomial (Polynomial F))) := by
    apply MB_C
    intro j
    rw [Polynomial.comp_C_mul_X_coeff]
    by_cases hj : (f.coeff m).coeff j = 0
    · rw [hj, zero_mul, Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · rw [Polynomial.natDegree_mul hj (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
      have h1 : ((f.coeff m).coeff j).natDegree ≤ Q := hQ m j
      have h2 : j ≤ (f.coeff m).natDegree := Polynomial.le_natDegree_of_ne_zero hj
      have h3 : (f.coeff m).natDegree ≤ T := hT m
      omega
  have hF0 : MB (qDeg F) Q (C (f.coeff m) : MvPolynomial (Fin n) (Polynomial (Polynomial F))) :=
    MB_C _ (hQ m)
  have := MB_mul _ hs (MB_sub _ (MB_mono _ (show Q + T + ∑ i, m i ≤ Q + T + d by omega)
    (MB_mul _ hF1 hP1)) (MB_mono _ (show Q + 0 ≤ Q + T + d by omega) (MB_mul _ hF0 hP0)))
  simpa using this

end QDeg

section Division

variable {σ : Type*}

lemma tdiv {A : Type*} [CommRing A] [IsDomain A] (u : Polynomial A) (hu : u.natDegree = 1)
    (G P : MvPolynomial σ (Polynomial A)) (hGP : C u * G = P) (N : ℕ) (hP : MB (tDeg A) N P)
    (hG : G ≠ 0) : 1 ≤ N ∧ MB (tDeg A) (N - 1) G := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have key : ∀ m, G.coeff m ≠ 0 → (G.coeff m).natDegree + 1 ≤ N := by
    intro m hm
    have h1 : (P.coeff m).natDegree ≤ N := hP m
    rw [← hGP, coeff_C_mul, Polynomial.natDegree_mul hu0 hm, hu] at h1
    omega
  obtain ⟨m0, hm0⟩ : ∃ m, G.coeff m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hG (MvPolynomial.ext _ _ (fun m => by simpa using h m))
  refine ⟨by have := key m0 hm0; omega, fun m => ?_⟩
  change (G.coeff m).natDegree ≤ N - 1
  by_cases hm : G.coeff m = 0
  · rw [hm, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have := key m hm
    omega

lemma qdiv {F : Type*} [Field F] (G P : MvPolynomial σ (Polynomial (Polynomial F)))
    (hGP : C (Polynomial.C (Polynomial.X - 1) * Polynomial.X) * G = P) (N : ℕ)
    (hP : MB (qDeg F) N P) (hG : G ≠ 0) : 1 ≤ N ∧ MB (qDeg F) (N - 1) G := by
  have hX1 : (Polynomial.X - 1 : Polynomial F) ≠ 0 := by
    rw [← Polynomial.C_1]
    exact Polynomial.X_sub_C_ne_zero 1
  have hX1d : (Polynomial.X - 1 : Polynomial F).natDegree = 1 := by
    rw [← Polynomial.C_1]
    exact Polynomial.natDegree_X_sub_C 1
  have key : ∀ m j, (G.coeff m).coeff j ≠ 0 → ((G.coeff m).coeff j).natDegree + 1 ≤ N := by
    intro m j hmj
    have h1 : ((P.coeff m).coeff (j + 1)).natDegree ≤ N := hP m (j + 1)
    rw [← hGP, coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.natDegree_mul hX1 hmj, hX1d] at h1
    omega
  obtain ⟨m0, j0, h0⟩ : ∃ m j, (G.coeff m).coeff j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hG (MvPolynomial.ext _ _ (fun m => by
      rw [coeff_zero]
      exact Polynomial.ext (fun j => by simpa using h m j)))
  refine ⟨by have := key m0 j0 h0; omega, fun m j => ?_⟩
  by_cases hm : (G.coeff m).coeff j = 0
  · rw [hm, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have := key m j hm
    omega

lemma totalDegree_C_mul_eq {R : Type*} [CommRing R] [IsDomain R] (u : R) (hu : u ≠ 0)
    (G : MvPolynomial σ R) : (C u * G).totalDegree = G.totalDegree := by
  have : (C u * G).support = G.support := by
    ext m
    simp [coeff_C_mul, hu]
  simp only [totalDegree, this]

end Division

section DegRel

variable {n : ℕ}

lemma MB_degT {A : Type*} [CommRing A] (p : MvPolynomial (Fin n) (Polynomial A)) :
    MB (tDeg A) (degT p) p := by
  intro m
  change (p.coeff m).natDegree ≤ degT p
  by_cases hm : m ∈ p.support
  · exact Finset.le_sup (f := fun m => (p.coeff m).natDegree) hm
  · rw [notMem_support_iff.mp hm, Polynomial.natDegree_zero]
    exact Nat.zero_le _

lemma degT_le_of_MB {A : Type*} [CommRing A] (p : MvPolynomial (Fin n) (Polynomial A)) (N : ℕ)
    (h : MB (tDeg A) N p) : degT p ≤ N :=
  Finset.sup_le fun m _ => h m

lemma MB_degQ {F : Type*} [Field F] (p : MvPolynomial (Fin n) (Polynomial (Polynomial F))) :
    MB (qDeg F) (degQ p) p := by
  intro m j
  by_cases hm : m ∈ p.support
  · by_cases hj : j ∈ (p.coeff m).support
    · exact le_trans (Finset.le_sup (f := fun j => ((p.coeff m).coeff j).natDegree) hj)
        (Finset.le_sup (f := fun m => (p.coeff m).support.sup
          fun j => ((p.coeff m).coeff j).natDegree) hm)
    · rw [Polynomial.notMem_support_iff.mp hj, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · rw [notMem_support_iff.mp hm, Polynomial.coeff_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _

lemma degQ_le_of_MB {F : Type*} [Field F] (p : MvPolynomial (Fin n) (Polynomial (Polynomial F)))
    (N : ℕ) (h : MB (qDeg F) N p) : degQ p ≤ N :=
  Finset.sup_le fun m _ => Finset.sup_le fun j _ => h m j

end DegRel

section Sigma

variable {F : Type*} [Field F]

lemma eval₂_ne_zero (K : Type*) [Field K] (q : K) (hq : q ≠ 0) (p : Polynomial K) (hp : p ≠ 0) :
    Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p ≠ 0 := by
  have h1 : Polynomial.eval₂ (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K) q * RatFunc.X) p =
      algebraMap (Polynomial K) (RatFunc K) (p.comp (Polynomial.C q * Polynomial.X)) := by
    rw [Polynomial.comp, Polynomial.hom_eval₂]
    simp
  rw [h1]
  intro h
  have h2 : p.comp (Polynomial.C q * Polynomial.X) = 0 :=
    RatFunc.algebraMap_injective K (h.trans (map_zero _).symm)
  rw [Polynomial.comp_eq_zero_iff] at h2
  rcases h2 with h2 | ⟨_, h3⟩
  · exact hp h2
  · have := congrArg (fun r => Polynomial.coeff r 1) h3
    simp at this
    exact hq this

/-- The substitution `t ↦ q t` on `F(q)(t)` as a ring homomorphism. -/
noncomputable def Sring (F : Type*) [Field F] : Fqt F →+* Fqt F :=
  RatFunc.liftRingHom
    (Polynomial.eval₂RingHom (algebraMap (Fq F) (Fqt F)) (cK (qVar F) * tVar F)) (by
      intro p hp
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact eval₂_ne_zero (Fq F) (qVar F) RatFunc.X_ne_zero p (nonZeroDivisors.ne_zero hp))

lemma sigmaT_eq (g : Fqt F) : sigmaT g = Sring F g := by
  rw [Sring, RatFunc.liftRingHom_apply]
  rfl

noncomputable def sigmaHom {n : ℕ} (a : Fin n → F) : BRing F n →+* BRing F n :=
  eval₂Hom (C.comp (Sring F)) (fun i => X i + C (cShift a i))

lemma sigmaB_eq {n : ℕ} (a : Fin n → F) (g : BRing F n) : sigmaB a g = sigmaHom a g := by
  rw [sigmaB, sigmaHom, coe_eval₂Hom, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [sigmaT_eq]

lemma Sring_algebraMap_poly (P : Polynomial (Fq F)) :
    Sring F (algebraMap (Polynomial (Fq F)) (Fqt F) P) =
      algebraMap (Polynomial (Fq F)) (Fqt F) (P.comp (Polynomial.C (qVar F) * Polynomial.X)) := by
  rw [Sring, RatFunc.liftRingHom_algebraMap, Polynomial.coe_eval₂RingHom, Polynomial.comp,
    Polynomial.hom_eval₂]
  simp
  rfl

lemma q_sub_one_ne_zero : (qVar F - 1) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  have h3 : (algebraMap (Polynomial F) (RatFunc F) Polynomial.X) =
      algebraMap (Polynomial F) (RatFunc F) 1 := by
    rw [RatFunc.algebraMap_X, map_one]; exact h
  have h4 := RatFunc.algebraMap_injective F h3
  have := congrArg Polynomial.natDegree h4
  simp at this

lemma one_sub_ne_zero (α : Fq F) : (1 - cK α * RatFunc.X : Fqt F) ≠ 0 := by
  have e : (1 - cK α * RatFunc.X : Fqt F) =
      algebraMap (Polynomial (Fq F)) (Fqt F) (1 - Polynomial.C α * Polynomial.X) := by
    simp only [map_sub, map_one, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp only [cK, RatFunc.algebraMap_eq_C]
  rw [e]
  apply RatFunc.algebraMap_ne_zero
  intro h0
  have := congrArg (Polynomial.eval 0) h0
  simp at this

end Sigma

section K1

variable {F : Type*} [Field F] {A : Type*} [CommRing A] {n : ℕ}

/-- `A[t] → F(q)[t] → F(q)(t)`. -/
noncomputable def rho (ψ : A →+* Fq F) : Polynomial A →+* Fqt F :=
  (algebraMap (Polynomial (Fq F)) (Fqt F)).comp (Polynomial.mapRingHom ψ)

lemma rho_C (ψ : A →+* Fq F) (x : A) : rho ψ (Polynomial.C x) = cK (ψ x) := by
  simp [rho, cK, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

lemma rho_X (ψ : A →+* Fq F) : rho ψ Polynomial.X = tVar F := by
  simp [rho, RatFunc.algebraMap_X]

lemma rho_sP (ψ : A →+* Fq F) (aA : Fin n → A) (a : Fin n → F) (haA : ∀ i, ψ (aA i) = cF (a i))
    (d : ℕ) : rho ψ (sP aA) ^ d = Qd a d := by
  rw [← map_pow, sP, Qd, QdPoly, ← Finset.prod_pow, rho, RingHom.comp_apply]
  congr 1
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [haA i]

lemma rho_uchat (ψ : A →+* Fq F) (qA : A) (aA : Fin n → A) (a : Fin n → F)
    (hq : ψ qA = qVar F) (haA : ∀ i, ψ (aA i) = cF (a i)) (i : Fin n) :
    rho ψ (uP qA * chat aA i) = rho ψ (sP aA) * cShift a i := by
  rw [sP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [uP, chat, map_mul, map_prod, map_sub, map_one, rho_C, rho_X, hq, haA]
  rw [cShift]
  have hQ : (1 - cK (cF (a i)) * tVar F) ≠ 0 := one_sub_ne_zero _
  have hQ' : (1 - tVar F * cK (cF (a i))) ≠ 0 := by rwa [mul_comm]
  field_simp

lemma Sring_rho (ψ : A →+* Fq F) (qA : A) (hq : ψ qA = qVar F) (p : Polynomial A) :
    Sring F (rho ψ p) = rho ψ (p.comp (Polynomial.C qA * Polynomial.X)) := by
  rw [rho, RingHom.comp_apply, RingHom.comp_apply, Sring_algebraMap_poly]
  congr 1
  simp only [Polynomial.coe_mapRingHom]
  rw [Polynomial.map_comp]
  simp [hq]

lemma Pop_map (ψ : A →+* Fq F) (qA : A) (aA : Fin n → A) (a : Fin n → F)
    (hq : ψ qA = qVar F) (haA : ∀ i, ψ (aA i) = cF (a i)) (d : ℕ)
    (f : MvPolynomial (Fin n) (Polynomial A)) (hf : f.totalDegree ≤ d) :
    map (rho ψ) (Pop qA aA d f) = C (Qd a d) * (sigmaB a (map (rho ψ) f) - map (rho ψ) f) := by
  have hσ : sigmaB a (map (rho ψ) f) = ∑ m ∈ f.support,
      C (Sring F (rho ψ (f.coeff m))) * ∏ i, (X i + C (cShift a i)) ^ (m i) := by
    rw [sigmaB_eq, sigmaHom, coe_eval₂Hom, eval₂_map, eval₂_eq']
    rfl
  have hΦ : map (rho ψ) f = ∑ m ∈ f.support, C (rho ψ (f.coeff m)) * ∏ i, X i ^ (m i) := by
    have : map (rho ψ) f = eval₂ (C.comp (rho ψ)) X f := by
      rw [map_eq_eval₂Hom_C_comp]; rfl
    rw [this, eval₂_eq']
    rfl
  rw [hσ, hΦ, ← Finset.sum_sub_distrib, Finset.mul_sum, Pop, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : ∑ i, m i ≤ d := (sum_le_totalDegree' hm).trans hf
  have hY : ∀ Y : Fin n → BRing F n, C (rho ψ (sP aA)) ^ (d - ∑ i, m i) *
      ∏ i, (C (rho ψ (sP aA)) * Y i) ^ (m i) = C (Qd a d) * ∏ i, Y i ^ (m i) := by
    intro Y
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hmd, ← C_pow, rho_sP ψ aA a haA]
  have hY1 : ∀ i, (C (rho ψ (sP aA)) * X i + C (rho ψ (uP qA)) * C (rho ψ (chat aA i)) :
      BRing F n) = C (rho ψ (sP aA)) * (X i + C (cShift a i)) := by
    intro i
    rw [← C_mul, ← map_mul, rho_uchat ψ qA aA a hq haA i, C_mul]
    ring
  simp only [map_mul, map_sub, map_prod, map_pow, map_add, map_C, map_X]
  simp only [hY1]
  rw [Sring_rho ψ qA hq]
  have e : ∀ (S F1 F0 P1 P0 : BRing F n), S * (F1 * P1 - F0 * P0) = F1 * (S * P1) - F0 * (S * P0) := by
    intro S F1 F0 P1 P0
    ring
  rw [e, hY, hY]
  ring

end K1

section Final

variable {F : Type*} [Field F] {n : ℕ}

lemma rho_id : rho (RingHom.id (Fq F)) = algebraMap (Polynomial (Fq F)) (Fqt F) := by
  unfold rho
  rw [Polynomial.mapRingHom_id, RingHom.comp_id]

lemma uP_q_ne_zero : rho (RingHom.id (Fq F)) (uP (qVar F)) ≠ 0 := by
  rw [uP, map_mul, rho_C, rho_X]
  refine mul_ne_zero ?_ RatFunc.X_ne_zero
  exact (map_ne_zero _).mpr q_sub_one_ne_zero

lemma rho_uP {A : Type*} [CommRing A] (ψ : A →+* Fq F) (qA : A) (hq : ψ qA = qVar F) :
    rho ψ (uP qA) = (cK (qVar F) - 1) * tVar F := by
  simp only [uP, map_mul, rho_C, rho_X, map_sub, map_one, hq]

lemma uprime_ne_zero : ((cK (qVar F) - 1) * tVar F : Fqt F) ≠ 0 := by
  have h := uP_q_ne_zero (F := F)
  rwa [rho_uP (RingHom.id (Fq F)) (qVar F) rfl] at h

lemma DqdB_of_eq (a : Fin n → F) (d : ℕ) (h G : BRing F n)
    (hG : C ((cK (qVar F) - 1) * tVar F) * G = C (Qd a d) * (sigmaB a h - h)) :
    G = DqdB a d h := by
  rw [DqdB, div_eq_mul_inv, mul_comm (Qd a d), C_mul, mul_assoc, ← hG, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ uprime_ne_zero, C_1, one_mul]

lemma uP_qVar_ne_zero : uP (qVar F) ≠ 0 := by
  intro h
  have := uP_q_ne_zero (F := F)
  rw [h, map_zero] at this
  exact this rfl

lemma uP_qVar_natDegree : (uP (qVar F)).natDegree = 1 :=
  Polynomial.natDegree_C_mul_X _ q_sub_one_ne_zero

theorem main52 (a : Fin n → F) (d : ℕ)
    (f : PolyQT F n) (hf : f.totalDegree ≤ d) :
    (∃ g : PolyQT F n, embedPoly g = DqdB a d (embedPoly f) ∧
      g.totalDegree ≤ f.totalDegree ∧
      (g ≠ 0 → (degT g : ℤ) ≤ (degT f : ℤ) + (n * d : ℕ) - 1)) ∧
    ∀ f' : PolyQTInt F n, embedInt f' = f →
      ∃ g' : PolyQTInt F n, embedPoly (embedInt g') = DqdB a d (embedPoly f) ∧
        (g' ≠ 0 → (degQ g' : ℤ) ≤ (degQ f' : ℤ) + (degT f' : ℤ) + (d : ℤ) - 1) := by
  have hE : ∀ g : PolyQT F n, embedPoly g = map (rho (RingHom.id (Fq F))) g := by
    intro g
    rw [rho_id]
    rfl
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := Pop_dvd (qVar F) (fun i => cF (a i)) d f
    refine ⟨G, ?_, ?_, ?_⟩
    · apply DqdB_of_eq
      have h1 := Pop_map (RingHom.id (Fq F)) (qVar F) (fun i => cF (a i)) a rfl (fun i => rfl) d f hf
      rw [hG, map_mul, map_C, rho_uP (RingHom.id (Fq F)) (qVar F) rfl] at h1
      rw [hE, hE, h1]
    · rw [← totalDegree_C_mul_eq (uP (qVar F)) uP_qVar_ne_zero G, ← hG]
      exact Pop_totalDegree _ _ _ _
    · intro hG0
      have hP := Pop_tdeg (qVar F) (fun i => cF (a i)) d f (degT f) (MB_degT f) hf
      obtain ⟨h1, h2⟩ := tdiv (uP (qVar F)) uP_qVar_natDegree G _ hG.symm _ hP hG0
      have h3 := degT_le_of_MB G _ h2
      push_cast
      omega
  · intro f' hf'
    set ψ : Polynomial F →+* Fq F := algebraMap (Polynomial F) (Fq F) with hψ
    have hq : ψ Polynomial.X = qVar F := RatFunc.algebraMap_X
    have haA : ∀ i, ψ (Polynomial.C (a i)) = cF (a i) := by
      intro i
      rw [hψ, RatFunc.algebraMap_C, cF, RatFunc.algebraMap_eq_C]
    have hinj : Function.Injective (Polynomial.mapRingHom ψ) := by
      rw [Polynomial.coe_mapRingHom]
      exact Polynomial.map_injective ψ (RatFunc.algebraMap_injective F)
    have hE' : ∀ g : PolyQTInt F n, embedPoly (embedInt g) = map (rho ψ) g := by
      intro g
      show map _ (map _ g) = _
      rw [map_map]
      rfl
    have hf'd : f'.totalDegree ≤ d := by
      have hs : (embedInt f').support = f'.support := support_map_of_injective f' hinj
      have : (embedInt f').totalDegree = f'.totalDegree := by
        unfold totalDegree
        rw [hs]
      rw [← this, hf']
      exact hf
    obtain ⟨G, hG⟩ := Pop_dvd Polynomial.X (fun i => Polynomial.C (a i)) d f'
    refine ⟨G, ?_, ?_⟩
    · apply DqdB_of_eq
      have h1 := Pop_map ψ Polynomial.X (fun i => Polynomial.C (a i)) a hq haA d f' hf'd
      rw [hG, map_mul, map_C, rho_uP ψ Polynomial.X hq] at h1
      rw [hE', ← hf', hE', h1]
    · intro hG0
      have hP := Pop_qdeg a d f' (degQ f') (degT f') (MB_degQ f') (MB_degT f') hf'd
      obtain ⟨h1, h2⟩ := qdiv G _ hG.symm _ hP hG0
      have h3 := degQ_le_of_MB G _ h2
      push_cast
      omega

end Final

end P2M_04c6745e

theorem solution {F : Type*} [Field F] {n d : ℕ} (a : Fin n → F)
    (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0)
    (f : PolyQT F n) (hf : f.totalDegree ≤ d) :
    (∃ g : PolyQT F n, embedPoly g = DqdB a d (embedPoly f) ∧
      g.totalDegree ≤ f.totalDegree ∧
      (g ≠ 0 → (degT g : ℤ) ≤ (degT f : ℤ) + (n * d : ℕ) - 1)) ∧
    ∀ f' : PolyQTInt F n, embedInt f' = f →
      ∃ g' : PolyQTInt F n, embedPoly (embedInt g') = DqdB a d (embedPoly f) ∧
        (g' ≠ 0 → (degQ g' : ℤ) ≤ (degQ f' : ℤ) + (degT f' : ℤ) + (d : ℤ) - 1) :=
  P2M_04c6745e.main52 a d f hf

