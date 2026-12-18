-- Prove2me | solution 1 for DecCosetMoE.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:13:23.396056+00:00
-- url     : https://prove2.me/submissions/4b15913d-3436-464a-af44-4a5ec2f98166

import Mathlib
import Definitions.hex_31.hex_b4.Def_DecCosetMoE_CP

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open DecCosetMoE
open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

lemma c1_zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  exact this a

lemma c1_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases c1_zmod2_cases a with rfl | rfl <;> rcases c1_zmod2_cases b with rfl | rfl <;>
    simp [sgn, h11]

lemma c1_sgn_zero : sgn 0 = 1 := by
  simp [sgn]

lemma c1_sgn_one : sgn 1 = -1 := by
  simp [sgn]

lemma c1_ite_eq (a m : ZMod 2) (f : ℂ) :
    (if a = m then f else 0) = (1 + sgn a * sgn m) / 2 * f := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases c1_zmod2_cases a with rfl | rfl <;> rcases c1_zmod2_cases m with rfl | rfl <;>
    simp [sgn]

lemma c1_ip_add_left {M : ℕ} (x y t : F2V M) : ip (x + y) t = ip x t + ip y t := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma c1_ip_add_right {M : ℕ} (t x y : F2V M) : ip t (x + y) = ip t x + ip t y := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma c1_ip_comm {M : ℕ} (x y : F2V M) : ip x y = ip y x := by
  simp [ip, mul_comm]

lemma c1_add_self {M : ℕ} (x : F2V M) : x + x = 0 := by
  funext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (x i)

lemma c1_sub_eq_add {M : ℕ} (x y : F2V M) : x - y = x + y := by
  funext i
  simp [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

lemma c1_add_eq_zero_iff {M : ℕ} (x y : F2V M) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have : x + y + y = y := by rw [h, zero_add]
    rwa [add_assoc, c1_add_self, add_zero] at this
  · rintro rfl
    exact c1_add_self x

lemma c1_card_F2V (M : ℕ) : Fintype.card (F2V M) = 2 ^ M := by
  simp [F2V, ZMod.card]

lemma c1_sum_sgn {M : ℕ} (w : F2V M) :
    ∑ t : F2V M, sgn (ip w t) = if w = 0 then (2 : ℂ) ^ M else 0 := by
  classical
  split_ifs with hw
  · subst hw
    have h0 : ∀ t : F2V M, ip (0 : F2V M) t = 0 := fun t => by simp [ip]
    simp only [h0, sgn, if_true]
    simp [Finset.card_univ]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (funext h)
    have hwi : w i = 1 := by
      rcases c1_zmod2_cases (w i) with h | h
      · exact absurd h hi
      · exact h
    have hwe : ip w (Pi.single i 1) = 1 := by
      simp [ip, Pi.single_apply, hwi]
    have hshift : ∀ t : F2V M, sgn (ip w (t + Pi.single i 1)) = - sgn (ip w t) := by
      intro t
      rw [c1_ip_add_right, c1_sgn_add, hwe, c1_sgn_one]
      ring
    have hS : ∑ t : F2V M, sgn (ip w t) = ∑ t : F2V M, sgn (ip w (t + Pi.single i 1)) :=
      (Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : F2V M)) (fun t => sgn (ip w t))).symm
    rw [Finset.sum_congr rfl (fun t _ => hshift t), Finset.sum_neg_distrib] at hS
    linear_combination (1 / 2 : ℂ) * hS

lemma c1_cosetState_apply {M : ℕ} (A : Finset (F2V M)) (s t x y : F2V M) :
    cosetState A s t x y =
      (if x + s ∈ A then (1 : ℂ) else 0) * (if y + s ∈ A then (1 : ℂ) else 0) *
        sgn (ip (x + y) t) / (A.card : ℂ) := by
  classical
  have hsgn_star : ∀ b : ZMod 2, star (sgn b) = sgn b := by
    intro b; unfold sgn; split_ifs <;> simp
  have hsq : ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) * ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) =
      (A.card : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hxy : ip (x + s) t + ip (y + s) t = ip (x + y) t := by
    rw [← c1_ip_add_left]
    congr 1
    calc x + s + (y + s) = x + y + (s + s) := by abel
      _ = x + y := by rw [c1_add_self, add_zero]
  have hstar : star ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) = ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) := by
    simp
  simp only [cosetState, ketbra, cosetVec, Matrix.of_apply, c1_sub_eq_add]
  split_ifs with h1 h2 h2
  · rw [star_div₀, hsgn_star, hstar, ← hxy, c1_sgn_add]
    rw [div_mul_div_comm, hsq]
    ring
  · simp
  · simp
  · simp

lemma c1_prod_sum {M : ℕ} (a b : ℂ) (g1 g2 h1 h2 : F2V M → ℂ) :
    ∑ st : F2V M × F2V M, (a * (g1 st.1 * h1 st.2) + b * (g2 st.1 * h2 st.2)) =
      a * ((∑ s, g1 s) * (∑ t, h1 t)) + b * ((∑ s, g2 s) * (∑ t, h2 t)) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma c1_sum_ind {M : ℕ} (A : Finset (F2V M)) (x : F2V M) :
    ∑ s : F2V M, (if x + s ∈ A then (1 : ℂ) else 0) = (A.card : ℂ) := by
  have h := Equiv.sum_comp (Equiv.addLeft x) (fun s' => if s' ∈ A then (1 : ℂ) else 0)
  calc _ = ∑ i : F2V M, (if i ∈ A then (1 : ℂ) else 0) := h
    _ = (A.card : ℂ) := by simp

lemma c1_sum_sgn_ind {M : ℕ} (A : Finset (F2V M)) (v x : F2V M) (hvA : ∀ a ∈ A, ip a v = 0) :
    ∑ s : F2V M, sgn (ip v s) * (if x + s ∈ A then (1 : ℂ) else 0) =
      sgn (ip v x) * (A.card : ℂ) := by
  classical
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  have hpt : ∀ s' : F2V M, sgn (ip v (Equiv.addLeft x s')) *
      (if x + Equiv.addLeft x s' ∈ A then (1 : ℂ) else 0) =
        sgn (ip v x) * (if s' ∈ A then (1 : ℂ) else 0) := by
    intro s'
    have hxx : x + (x + s') = s' := by rw [← add_assoc, c1_add_self, zero_add]
    simp only [Equiv.coe_addLeft, hxx]
    split_ifs with h
    · rw [c1_ip_add_right, c1_sgn_add, c1_ip_comm v s', hvA s' h, c1_sgn_zero]
      ring
    · simp
  rw [Finset.sum_congr rfl (fun s' _ => hpt s'), ← Finset.mul_sum]
  congr 1
  simp


namespace A4S14

variable {M : ℕ}

lemma char_sum_sub (A : Finset (F2V M)) (hA : IsSubspaceF A) (y : F2V M) :
    ∑ a ∈ A, sgn (ip a y) = if y ∈ perpF A then (A.card : ℂ) else 0 := by
  classical
  obtain ⟨h0, hadd⟩ := hA
  split_ifs with hy
  · unfold perpF at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Finset.sum_congr rfl (fun a ha => by rw [hy a ha, c1_sgn_zero]), Finset.sum_const,
      nsmul_eq_mul, mul_one]
  · unfold perpF at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hy
    obtain ⟨a0, ha0, hne⟩ := hy
    have h1 : ip a0 y = 1 := by
      rcases c1_zmod2_cases (ip a0 y) with h | h; exact absurd h hne; exact h
    have hS : ∑ a ∈ A, sgn (ip a y) = ∑ a ∈ A, sgn (ip (a + a0) y) := by
      refine Finset.sum_nbij' (fun a => a + a0) (fun a => a + a0) ?_ ?_ ?_ ?_ ?_
      · intro a ha; exact hadd a ha a0 ha0
      · intro a ha; exact hadd a ha a0 ha0
      · intro a _; rw [add_assoc, c1_add_self, add_zero]
      · intro a _; rw [add_assoc, c1_add_self, add_zero]
      · intro a _; rw [add_assoc, c1_add_self, add_zero]
    have hneg : ∀ a, sgn (ip (a + a0) y) = - sgn (ip a y) := by
      intro a; rw [c1_ip_add_left, c1_sgn_add, h1, c1_sgn_one]; ring
    rw [Finset.sum_congr rfl (fun a _ => hneg a), Finset.sum_neg_distrib] at hS
    linear_combination (1 / 2 : ℂ) * hS


/-- The code of one component of a tuple. -/
def enc1 (u : Str) : Str := u.flatMap (fun b => [true, b]) ++ [false, false]

lemma tup_cons (u : Str) (l : List Str) : tup (u :: l) = enc1 u ++ tup l := by
  simp [tup, enc1, List.flatMap_cons, List.append_assoc]

lemma tup_nil : tup ([] : List Str) = [] := by simp [tup]

lemma enc1_prefix : ∀ (u v : Str) (r1 r2 : Str), enc1 u ++ r1 = enc1 v ++ r2 → u = v ∧ r1 = r2
  | [], [], r1, r2, h => by simp [enc1] at h; exact ⟨rfl, h⟩
  | [], b :: v, r1, r2, h => by simp [enc1] at h
  | a :: u, [], r1, r2, h => by simp [enc1] at h
  | a :: u, b :: v, r1, r2, h => by
      simp only [enc1, List.flatMap_cons, List.cons_append, List.append_assoc, List.cons.injEq,
        true_and, List.nil_append] at h
      obtain ⟨hab, h'⟩ := h
      have := enc1_prefix u v r1 r2 (by simpa [enc1, List.append_assoc] using h')
      exact ⟨by rw [hab, this.1], this.2⟩

lemma tup_injective : ∀ (l1 l2 : List Str), tup l1 = tup l2 → l1 = l2
  | [], [], _ => rfl
  | [], u :: l, h => by
      rw [tup_nil, tup_cons] at h
      simp [enc1] at h
  | u :: l, [], h => by
      rw [tup_nil, tup_cons] at h
      simp [enc1] at h
  | u :: l1, v :: l2, h => by
      rw [tup_cons, tup_cons] at h
      obtain ⟨huv, hl⟩ := enc1_prefix u v _ _ h
      rw [huv, tup_injective l1 l2 hl]

lemma untuple_tup (l : List Str) : untuple (tup l) = some l := by
  unfold untuple
  have h : ∃ l', tup l' = tup l := ⟨l, rfl⟩
  rw [dif_pos h]
  congr 1
  exact tup_injective _ _ h.choose_spec

lemma comp_tup2 (a b : Str) : comp (tup [a, b]) 0 = a ∧ comp (tup [a, b]) 1 = b := by
  unfold comp
  rw [untuple_tup]
  simp

lemma xorStr_tail (m r : Str) (h : m.length = r.length) :
    (xorStr (false :: xorStr m r) (false :: r)).tail = m := by
  unfold xorStr
  simp only [List.zipWith_cons_cons, List.tail_cons]
  induction m generalizing r with
  | nil => simp
  | cons a m ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨by cases a <;> cases b <;> rfl, ih r (by simpa using h)⟩

lemma pptDist_nonneg (Mc : UPPT) (x : Str) (s : Str) : 0 ≤ pptDist Mc x s := by
  unfold pptDist
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_nonneg (fun r _ => ?_)
  rw [Finsupp.single_apply]
  split_ifs
  · positivity
  · exact le_rfl

lemma pptDist_sum (Mc : UPPT) (x : Str) : (pptDist Mc x).sum (fun _ p => p) = 1 := by
  unfold pptDist
  rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp only [Finsupp.sum_single_index]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp

lemma exp_eq_one_of_supp (d : FDist) (hd0 : ∀ s, 0 ≤ d s) (hd1 : d.sum (fun _ p => p) = 1)
    (g : Str → ℝ) (hg : ∀ s ∈ d.support, g s = 1) : d.exp g = 1 := by
  unfold FDist.exp
  rw [← hd1]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl (fun s hs => ?_)
  show d s * g s = d s
  rw [hg s hs, mul_one]

lemma supp_of_exp_one (d : FDist) (hd0 : ∀ s, 0 ≤ d s) (hd1 : d.sum (fun _ p => p) = 1)
    (g : Str → ℝ) (hg01 : ∀ s, g s = 0 ∨ g s = 1) (h : d.exp g = 1) : ∀ s ∈ d.support, g s = 1 := by
  have hdiff : ∑ s ∈ d.support, d s * (1 - g s) = 0 := by
    have e1 : ∑ s ∈ d.support, d s * (1 - g s) = d.sum (fun _ p => p) - d.exp g := by
      unfold FDist.exp Finsupp.sum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      ring
    rw [e1, hd1, h, sub_self]
  have hnn : ∀ s ∈ d.support, 0 ≤ d s * (1 - g s) := by
    intro s _
    apply mul_nonneg (hd0 s)
    rcases hg01 s with h | h <;> rw [h] <;> norm_num
  intro s hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff s hs
  have hds : d s ≠ 0 := Finsupp.mem_support_iff.mp hs
  rcases hg01 s with h0 | h1
  · rw [h0, sub_zero, mul_one] at hz; exact absurd hz hds
  · exact h1

open Classical in
lemma obf_supp (O : Obfuscator) (hO : ObfCorrect O) (lam : ℕ) (C : BCirc) (hC : C.WF) (x : Str)
    (hx : x.length = C.nIn) (o : Str) (ho : o ∈ (obfDist O lam C).support) :
    (decBCd o).eval x = C.eval x := by
  have h := hO lam C hC x hx
  have hs := supp_of_exp_one (obfDist O lam C) (pptDist_nonneg _ _) (pptDist_sum _ _) _
    (fun s => by split_ifs <;> simp) h o ho
  split_ifs at hs with hcase
  · unfold decBCd
    cases hdec : decBC o with
    | none => rw [hdec] at hcase; simp at hcase
    | some D =>
      rw [hdec] at hcase
      simp only [Option.map_some, Option.some.injEq] at hcase
      simp [hcase]
  · norm_num at hs

/-- The relabelling of the computational basis used by `ofF2Mat`. -/
def bitsEquiv (m : ℕ) : DecCosetMoE.Bits m ≃ F2V m where
  toFun a := fun i => if a i then 1 else 0
  invFun x := fun i => decide (x i = 1)
  left_inv a := by
    funext i
    cases h : a i <;> simp [h]
  right_inv x := by
    funext i
    rcases c1_zmod2_cases (x i) with h | h <;> simp [h]

lemma ofF2Mat_eq {m : ℕ} (X : Matrix (F2V m) (F2V m) ℂ) :
    ofF2Mat X = X.submatrix (bitsEquiv m) (bitsEquiv m) := by
  ext a b
  rfl

lemma reTr_ofF2Mat {m : ℕ} (X Y : Matrix (F2V m) (F2V m) ℂ) :
    reTr (ofF2Mat X * ofF2Mat Y) = reTr (X * Y) := by
  rw [ofF2Mat_eq, ofF2Mat_eq, Matrix.submatrix_mul_equiv]
  unfold reTr
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (bitsEquiv m) (fun x => (X * Y) x x)

lemma ofF2Mat_sum {m : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Matrix (F2V m) (F2V m) ℂ) :
    ofF2Mat (∑ i ∈ s, X i) = ∑ i ∈ s, ofF2Mat (X i) := by
  ext a b
  simp [ofF2Mat, Matrix.sum_apply]

lemma reTr_ketbra {m : ℕ} (X : Matrix (F2V m) (F2V m) ℂ) (ψ : F2V m → ℂ) :
    reTr (X * ketbra ψ) = (∑ x, star (ψ x) * (X *ᵥ ψ) x).re := by
  unfold reTr
  congr 1
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.mul_apply, ketbra, Matrix.of_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma hadamard_sq (m : ℕ) : DecCosetMoE.hadamardN m * DecCosetMoE.hadamardN m = 1 := by
  ext y x
  rw [Matrix.mul_apply]
  simp only [DecCosetMoE.hadamardN, Matrix.of_apply]
  have e : ∀ z : F2V m, sgn (ip y z) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
      (sgn (ip z x) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ)) = sgn (ip (y + x) z) / ((2 : ℂ) ^ m) := by
    intro z
    rw [c1_ip_add_left, c1_sgn_add, c1_ip_comm y z, c1_ip_comm x z]
    have hs : (Real.sqrt ((2 : ℝ) ^ m) : ℂ) * (Real.sqrt ((2 : ℝ) ^ m) : ℂ) = (2 : ℂ) ^ m := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast; rfl
    rw [div_mul_div_comm, hs, c1_ip_comm z y]
  simp only [e]
  rw [← Finset.sum_div, c1_sum_sgn]
  by_cases h : y = x
  · subst h
    rw [if_pos (c1_add_self y), Matrix.one_apply_eq]
    field_simp
  · rw [if_neg (fun h' => h ((c1_add_eq_zero_iff y x).mp h')), Matrix.one_apply_ne h, zero_div]

lemma coset_norm {m : ℕ} (A : Finset (F2V m)) (hA0 : (0 : F2V m) ∈ A) (s t : F2V m) :
    ∑ x, star (cosetVec A s t x) * cosetVec A s t x = 1 := by
  have hcard : (A.card : ℂ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨0, hA0⟩).ne'
  have e : ∀ x, star (cosetVec A s t x) * cosetVec A s t x =
      (if x + s ∈ A then (1 : ℂ) else 0) / (A.card : ℂ) := by
    intro x
    unfold cosetVec
    rw [c1_sub_eq_add]
    split_ifs with h
    · have hsg : star (sgn (ip (x + s) t)) * sgn (ip (x + s) t) = 1 := by
        rcases c1_zmod2_cases (ip (x + s) t) with h' | h' <;> rw [h'] <;> simp [sgn]
      have hsq : star ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) * ((Real.sqrt (A.card : ℝ) : ℝ) : ℂ) =
          (A.card : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      rw [star_div₀, div_mul_div_comm, hsg, hsq]
    · simp
  simp only [e]
  rw [← Finset.sum_div]
  have hs : ∑ x : F2V m, (if x + s ∈ A then (1 : ℂ) else 0) = (A.card : ℂ) := by
    have := c1_sum_ind A s
    rw [← this]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [add_comm]
  rw [hs, div_self hcard]

lemma hadamard_coset_supp {m : ℕ} (A : Finset (F2V m)) (hA : IsSubspaceF A) (s t : F2V m)
    (y : F2V m) (hy : y - t ∉ perpF A) : (DecCosetMoE.hadamardN m *ᵥ cosetVec A s t) y = 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, DecCosetMoE.hadamardN, Matrix.of_apply, cosetVec]
  have e : ∀ x : F2V m, sgn (ip y x) / (Real.sqrt ((2 : ℝ) ^ m) : ℂ) *
      (if x - s ∈ A then sgn (ip (x - s) t) / (Real.sqrt (A.card : ℝ) : ℂ) else 0) =
      (if x + s ∈ A then sgn (ip y s) * sgn (ip (x + s) (y + t)) else 0) /
        ((Real.sqrt ((2 : ℝ) ^ m) : ℂ) * (Real.sqrt (A.card : ℝ) : ℂ)) := by
    intro x
    rw [c1_sub_eq_add]
    split_ifs
    · have : sgn (ip y x) * sgn (ip (x + s) t) = sgn (ip y s) * sgn (ip (x + s) (y + t)) := by
        rw [c1_ip_add_right (x + s) y t, c1_sgn_add, c1_ip_add_left x s y, c1_sgn_add,
          c1_ip_comm x y, c1_ip_comm s y]
        have hsq : sgn (ip y s) * sgn (ip y s) = 1 := by
          rcases c1_zmod2_cases (ip y s) with h | h <;> rw [h] <;> simp [sgn]
        linear_combination -(sgn (ip y x) * sgn (ip (x + s) t)) * hsq
      rw [div_mul_div_comm, this]
    · simp
  simp only [e]
  rw [← Finset.sum_div]
  have hsum : ∑ x : F2V m, (if x + s ∈ A then sgn (ip y s) * sgn (ip (x + s) (y + t)) else 0) =
      sgn (ip y s) * ∑ a ∈ A, sgn (ip a (y + t)) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun x => x + s) (fun a => a + s) ?_ ?_ ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro a ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [add_assoc, c1_add_self, add_zero]; exact ha
    · intro x _; rw [add_assoc, c1_add_self, add_zero]
    · intro a _; rw [add_assoc, c1_add_self, add_zero]
    · intro x _; rfl
  rw [hsum, char_sum_sub A hA, if_neg, mul_zero, zero_div]
  rwa [c1_sub_eq_add] at hy

open Classical in
lemma dec_correct {N : ℕ} (A : Finset (F2V N)) (hA : IsSubspaceF A) (s t : F2V N) (ml : ℕ)
    (m r : Str) (hm : m.length = ml) (hr : r.length = ml) (P : BCirc)
    (hf0 : ∀ v : F2V N, P.eval (false :: f2Str v) =
      if v - s ∈ A then false :: xorStr m r else true :: List.replicate ml false)
    (hf1 : ∀ v : F2V N, P.eval (true :: f2Str v) =
      if v - t ∈ perpF A then false :: r else true :: List.replicate ml false) :
    reTr ((∑ y0 ∈ (Finset.univ : Finset (F2V N)).image (fun v => P.eval (false :: f2Str v)),
      ∑ y1 ∈ (Finset.univ : Finset (F2V N)).image (fun v => P.eval (true :: f2Str v)),
        Finsupp.single (xorStr y0 y1).tail
          (ofF2Mat (valProj (fun v => P.eval (false :: f2Str v)) y0 * DecCosetMoE.hadamardN N *
            valProj (fun v => P.eval (true :: f2Str v)) y1 * DecCosetMoE.hadamardN N *
            valProj (fun v => P.eval (false :: f2Str v)) y0))) m *
      ofF2Mat (cosetState A s t)) = 1 := by
  set f0 : F2V N → Str := fun v => P.eval (false :: f2Str v) with hf0def
  set f1 : F2V N → Str := fun v => P.eval (true :: f2Str v) with hf1def
  set H := DecCosetMoE.hadamardN N with hH
  set ψ := cosetVec A s t with hψ
  set y0s : Str := false :: xorStr m r with hy0s
  set y1s : Str := false :: r with hy1s
  have hψ0 : ∀ y0, valProj f0 y0 *ᵥ ψ = if y0s = y0 then ψ else 0 := by
    intro y0
    funext v
    simp only [valProj, Matrix.mulVec_diagonal]
    by_cases hv : v - s ∈ A
    · have : f0 v = y0s := by simp only [hf0def]; rw [hf0 v, if_pos hv]
      rw [this]
      split_ifs <;> simp
    · have hz : ψ v = 0 := by simp only [hψ, cosetVec, if_neg hv]
      rw [hz, mul_zero]
      split_ifs <;> simp [hz]
  have hψ1 : ∀ y1, valProj f1 y1 *ᵥ (H *ᵥ ψ) = if y1s = y1 then H *ᵥ ψ else 0 := by
    intro y1
    funext v
    simp only [valProj, Matrix.mulVec_diagonal]
    by_cases hv : v - t ∈ perpF A
    · have : f1 v = y1s := by simp only [hf1def]; rw [hf1 v, if_pos hv]
      rw [this]
      split_ifs <;> simp
    · have hz : (H *ᵥ ψ) v = 0 := hadamard_coset_supp A hA s t v hv
      rw [hz, mul_zero]
      split_ifs <;> simp [hz]
  have hHH : H *ᵥ (H *ᵥ ψ) = ψ := by
    rw [Matrix.mulVec_mulVec, hH, hadamard_sq, Matrix.one_mulVec]
  have hX : ∀ y0 y1, (valProj f0 y0 * H * valProj f1 y1 * H * valProj f0 y0) *ᵥ ψ =
      if y0s = y0 ∧ y1s = y1 then ψ else 0 := by
    intro y0 y1
    simp only [← Matrix.mulVec_mulVec]
    rw [hψ0 y0]
    by_cases h0 : y0s = y0
    · rw [if_pos h0, hψ1 y1]
      by_cases h1 : y1s = y1
      · rw [if_pos h1, hHH, hψ0 y0, if_pos h0, if_pos ⟨h0, h1⟩]
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
        simp
    · rw [if_neg h0, if_neg (fun h => h0 h.1)]
      simp
  have hA0 : (0 : F2V N) ∈ A := hA.1
  have hterm : ∀ y0 y1, reTr (ofF2Mat (valProj f0 y0 * H * valProj f1 y1 * H * valProj f0 y0) *
      ofF2Mat (cosetState A s t)) = if y0s = y0 ∧ y1s = y1 then 1 else 0 := by
    intro y0 y1
    rw [reTr_ofF2Mat]
    unfold cosetState
    rw [reTr_ketbra, hX]
    split_ifs
    · rw [← hψ, coset_norm A hA0 s t]; simp
    · simp
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [Matrix.sum_mul]
  unfold reTr
  rw [Matrix.trace_sum, Complex.re_sum]
  have e : ∀ y0 ∈ (Finset.univ : Finset (F2V N)).image f0,
      (Matrix.trace ((∑ y1 ∈ (Finset.univ : Finset (F2V N)).image f1,
        if (xorStr y0 y1).tail = m then ofF2Mat (valProj f0 y0 * H * valProj f1 y1 * H *
          valProj f0 y0) else 0) * ofF2Mat (cosetState A s t))).re =
      ∑ y1 ∈ (Finset.univ : Finset (F2V N)).image f1,
        if (xorStr y0 y1).tail = m then (if y0s = y0 ∧ y1s = y1 then (1 : ℝ) else 0) else 0 := by
    intro y0 _
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun y1 _ => ?_)
    by_cases h : (xorStr y0 y1).tail = m
    · rw [if_pos h, if_pos h]
      have := hterm y0 y1
      unfold reTr at this
      exact this
    · rw [if_neg h, if_neg h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  rw [Finset.sum_congr rfl e]
  have hy0mem : y0s ∈ (Finset.univ : Finset (F2V N)).image f0 := by
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
    simp only [hf0def]
    rw [hf0 s, if_pos (by rw [sub_self]; exact hA0)]
  have hy1mem : y1s ∈ (Finset.univ : Finset (F2V N)).image f1 := by
    refine Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ?_⟩
    simp only [hf1def]
    have h0P : (0 : F2V N) ∈ perpF A := by
      unfold perpF
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a _ => by simp [ip]⟩
    rw [hf1 t, if_pos (by rw [sub_self]; exact h0P)]
  rw [Finset.sum_eq_single y0s]
  · rw [Finset.sum_eq_single y1s]
    · rw [if_pos (xorStr_tail m r (by rw [hm, hr])), if_pos ⟨rfl, rfl⟩]
    · intro y1 _ hne
      split_ifs with h1 h2
      · exact absurd h2.2.symm hne
      · rfl
      · rfl
    · intro h; exact absurd hy1mem h
  · intro y0 _ hne
    apply Finset.sum_eq_zero
    intro y1 _
    split_ifs with h1 h2
    · exact absurd h2.1.symm hne
    · rfl
    · rfl
  · intro h; exact absurd hy0mem h

lemma exists_subspace (N k : ℕ) (hk : k ≤ N) : (subspacesDim N k).Nonempty := by
  classical
  have hchain : ∀ j, j ≤ N → ∃ W : Submodule (ZMod 2) (F2V N), Module.finrank (ZMod 2) W = j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨⊥, finrank_bot _ _⟩
    | succ j ih =>
      intro hj
      obtain ⟨W, hW⟩ := ih (by omega)
      have hlt : W < ⊤ := by
        refine lt_of_le_of_ne le_top ?_
        intro hEq
        have h2 : Module.finrank (ZMod 2) (F2V N) = N := by simp [F2V]
        rw [hEq, finrank_top, h2] at hW
        omega
      obtain ⟨x, -, hxW⟩ := SetLike.exists_of_lt hlt
      exact ⟨W ⊔ Submodule.span (ZMod 2) {x}, by rw [Submodule.finrank_sup_span_singleton hxW, hW]⟩
  obtain ⟨W, hW⟩ := hchain k hk
  refine ⟨Finset.univ.filter (· ∈ W), ?_⟩
  unfold subspacesDim
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
  · simp [W.zero_mem]
  · intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy ⊢
    exact W.add_mem hx hy
  · rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hW]

lemma exp_smul_sum {ι : Type*} (s : Finset ι) (c : ℝ) (d : ι → FDist) (g : Str → ℝ) :
    FDist.exp (∑ i ∈ s, c • d i) g = ∑ i ∈ s, c * FDist.exp (d i) g := by
  unfold FDist.exp
  rw [← Finsupp.sum_finset_sum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finsupp.sum_smul_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  ring

lemma xorStr_tail' (a b : Str) (h : a.length = b.length) :
    (xorStr (false :: xorStr a b) (false :: a)).tail = b := by
  unfold xorStr
  simp only [List.zipWith_cons_cons, List.tail_cons]
  induction a generalizing b with
  | nil => cases b with
    | nil => simp
    | cons _ _ => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨by cases x <;> cases y <;> rfl, ih b (by simpa using h)⟩

open Classical in
lemma dec_correct_gen {N : ℕ} (A : Finset (F2V N)) (hA : IsSubspaceF A) (s t : F2V N)
    (f0 f1 : F2V N → Str) (y0s y1s target : Str)
    (hf0 : ∀ v : F2V N, v - s ∈ A → f0 v = y0s)
    (hf1 : ∀ v : F2V N, v - t ∈ perpF A → f1 v = y1s)
    (htail : (xorStr y0s y1s).tail = target) :
    reTr ((∑ y0 ∈ (Finset.univ : Finset (F2V N)).image f0,
      ∑ y1 ∈ (Finset.univ : Finset (F2V N)).image f1,
        Finsupp.single (xorStr y0 y1).tail
          (ofF2Mat (valProj f0 y0 * DecCosetMoE.hadamardN N * valProj f1 y1 *
            DecCosetMoE.hadamardN N * valProj f0 y0))) target *
      ofF2Mat (cosetState A s t)) = 1 := by
  set H := DecCosetMoE.hadamardN N with hH
  set ψ := cosetVec A s t with hψ
  have hψ0 : ∀ y0, valProj f0 y0 *ᵥ ψ = if y0s = y0 then ψ else 0 := by
    intro y0
    funext v
    simp only [valProj, Matrix.mulVec_diagonal]
    by_cases hv : v - s ∈ A
    · rw [hf0 v hv]
      split_ifs <;> simp
    · have hz : ψ v = 0 := by simp only [hψ, cosetVec, if_neg hv]
      rw [hz, mul_zero]
      split_ifs <;> simp [hz]
  have hψ1 : ∀ y1, valProj f1 y1 *ᵥ (H *ᵥ ψ) = if y1s = y1 then H *ᵥ ψ else 0 := by
    intro y1
    funext v
    simp only [valProj, Matrix.mulVec_diagonal]
    by_cases hv : v - t ∈ perpF A
    · rw [hf1 v hv]
      split_ifs <;> simp
    · have hz : (H *ᵥ ψ) v = 0 := hadamard_coset_supp A hA s t v hv
      rw [hz, mul_zero]
      split_ifs <;> simp [hz]
  have hHH : H *ᵥ (H *ᵥ ψ) = ψ := by
    rw [Matrix.mulVec_mulVec, hH, hadamard_sq, Matrix.one_mulVec]
  have hX : ∀ y0 y1, (valProj f0 y0 * H * valProj f1 y1 * H * valProj f0 y0) *ᵥ ψ =
      if y0s = y0 ∧ y1s = y1 then ψ else 0 := by
    intro y0 y1
    simp only [← Matrix.mulVec_mulVec]
    rw [hψ0 y0]
    by_cases h0 : y0s = y0
    · rw [if_pos h0, hψ1 y1]
      by_cases h1 : y1s = y1
      · rw [if_pos h1, hHH, hψ0 y0, if_pos h0, if_pos ⟨h0, h1⟩]
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
        simp
    · rw [if_neg h0, if_neg (fun h => h0 h.1)]
      simp
  have hA0 : (0 : F2V N) ∈ A := hA.1
  have hterm : ∀ y0 y1, reTr (ofF2Mat (valProj f0 y0 * H * valProj f1 y1 * H * valProj f0 y0) *
      ofF2Mat (cosetState A s t)) = if y0s = y0 ∧ y1s = y1 then 1 else 0 := by
    intro y0 y1
    rw [reTr_ofF2Mat]
    unfold cosetState
    rw [reTr_ketbra, hX]
    split_ifs
    · rw [← hψ, coset_norm A hA0 s t]; simp
    · simp
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
  rw [Matrix.sum_mul]
  unfold reTr
  rw [Matrix.trace_sum, Complex.re_sum]
  have e : ∀ y0 ∈ (Finset.univ : Finset (F2V N)).image f0,
      (Matrix.trace ((∑ y1 ∈ (Finset.univ : Finset (F2V N)).image f1,
        if (xorStr y0 y1).tail = target then ofF2Mat (valProj f0 y0 * H * valProj f1 y1 * H *
          valProj f0 y0) else 0) * ofF2Mat (cosetState A s t))).re =
      ∑ y1 ∈ (Finset.univ : Finset (F2V N)).image f1,
        if (xorStr y0 y1).tail = target then (if y0s = y0 ∧ y1s = y1 then (1 : ℝ) else 0)
        else 0 := by
    intro y0 _
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun y1 _ => ?_)
    by_cases h : (xorStr y0 y1).tail = target
    · rw [if_pos h, if_pos h]
      have := hterm y0 y1
      unfold reTr at this
      exact this
    · rw [if_neg h, if_neg h, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  rw [Finset.sum_congr rfl e]
  have hy0mem : y0s ∈ (Finset.univ : Finset (F2V N)).image f0 :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hf0 s (by rw [sub_self]; exact hA0)⟩
  have h0P : (0 : F2V N) ∈ perpF A := by
    unfold perpF
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a _ => by simp [ip]⟩
  have hy1mem : y1s ∈ (Finset.univ : Finset (F2V N)).image f1 :=
    Finset.mem_image.mpr ⟨t, Finset.mem_univ _, hf1 t (by rw [sub_self]; exact h0P)⟩
  rw [Finset.sum_eq_single y0s]
  · rw [Finset.sum_eq_single y1s]
    · rw [if_pos htail, if_pos ⟨rfl, rfl⟩]
    · intro y1 _ hne
      split_ifs with h1 h2
      · exact absurd h2.2.symm hne
      · rfl
      · rfl
    · intro h; exact absurd hy1mem h
  · intro y0 _ hne
    apply Finset.sum_eq_zero
    intro y1 _
    split_ifs with h1 h2
    · exact absurd h2.1.symm hne
    · rfl
    · rfl
  · intro h; exact absurd hy0mem h

lemma reTr_sum' {ι κ : Type*} [Fintype κ] (s : Finset ι) (f : ι → Matrix κ κ ℂ) :
    reTr (∑ i ∈ s, f i) = ∑ i ∈ s, reTr (f i) := by
  unfold reTr
  rw [Matrix.trace_sum, Complex.re_sum]

lemma prob_sum_const (d : FDist) (hd : d.sum (fun _ p => p) = 1) (c : ℝ) :
    ∑ o ∈ d.support, d o * c = c := by
  unfold Finsupp.sum at hd
  rw [← Finset.sum_mul, hd, one_mul]

end A4S14


open A4S14 in
open Classical in
theorem eval_eq (O : Obfuscator) (F : PPRF) (n : ℕ → ℕ) (mem : MemBuilder) (qb : QBuilder)
    (lam : ℕ) (C : BCirc) (c x : Str) :
    (upoConstr O F n mem qb).eval lam c x ((upoConstr O F n mem qb).obf lam C c).n =
      ∑ y0 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image
          (fun a => (decBCd (comp c 0)).eval (f2Str a ++ x)),
        ∑ y1 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image
          (fun a => (decBCd (comp c 1)).eval (f2Str a ++ x)),
          Finsupp.single (xorStr y0 y1).tail
            (ofF2Mat (valProj (fun a => (decBCd (comp c 0)).eval (f2Str a ++ x)) y0 *
              DecCosetMoE.hadamardN (4 * n lam) *
              valProj (fun a => (decBCd (comp c 1)).eval (f2Str a ++ x)) y1 *
              DecCosetMoE.hadamardN (4 * n lam) *
              valProj (fun a => (decBCd (comp c 0)).eval (f2Str a ++ x)) y0)) := by
  show (if h : 4 * n lam = 4 * n lam then _ else _) = _
  rw [dif_pos rfl]
  rfl

open A4S14 in
open Classical in
theorem tuple_correct (O : Obfuscator) (hO : ObfCorrect O) (F : PPRF) (n lin lout : ℕ → ℕ)
    (hF : ∀ lam, ∀ K ∈ (pptDist F.gen (unary lam)).support, ∀ x : Str, x.length = lin lam →
      (F.eval (pair K x)).length = lout lam)
    (mem : MemBuilder) (sz : ℕ → ℕ) (qb : QBuilder)
    (hmem1 : ∀ N (S : Finset (F2V N)) (z : F2V N), (mem N S z).WF ∧ (mem N S z).nIn = N ∧
      (mem N S z).size = sz N ∧ ∀ x : F2V N, (mem N S z).eval (f2Str x) = [decide (x - z ∈ S)])
    (hqb : qb.Valid F n lin lout) (lam : ℕ) (C : BCirc) (hC : allCircs lin lout lam C)
    (x : Str) (hx : x.length = C.nIn) (A : Finset (F2V (4 * n lam))) (hA : IsSubspaceF A)
    (s t : F2V (4 * n lam))
    (o0 : Str) (ho0 : o0 ∈ (obfDist O lam (mem (4 * n lam) A s)).support)
    (o1 : Str) (ho1 : o1 ∈ (obfDist O lam (mem (4 * n lam) (perpF A) t)).support)
    (K : Str) (hK : K ∈ (pptDist F.gen (unary lam)).support)
    (q0 : Str) (hq0 : q0 ∈ (obfDist O lam (qb.build0 (decBCd o0) C K)).support)
    (q1 : Str) (hq1 : q1 ∈ (obfDist O lam (qb.build1 (decBCd o1) K)).support) :
    reTr ((∑ y0 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image
          (fun a => (decBCd (comp (tup [q0, q1]) 0)).eval (f2Str a ++ x)),
        ∑ y1 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image
          (fun a => (decBCd (comp (tup [q0, q1]) 1)).eval (f2Str a ++ x)),
          Finsupp.single (xorStr y0 y1).tail
            (ofF2Mat (valProj (fun a => (decBCd (comp (tup [q0, q1]) 0)).eval (f2Str a ++ x)) y0 *
              DecCosetMoE.hadamardN (4 * n lam) *
              valProj (fun a => (decBCd (comp (tup [q0, q1]) 1)).eval (f2Str a ++ x)) y1 *
              DecCosetMoE.hadamardN (4 * n lam) *
              valProj (fun a => (decBCd (comp (tup [q0, q1]) 0)).eval (f2Str a ++ x)) y0)))
        (C.eval x) * ofF2Mat (cosetState A s t)) = 1 := by
  obtain ⟨hWFC, hnInC, houtC⟩ := hC
  obtain ⟨hv0, hv1, -⟩ := hqb
  simp only [(comp_tup2 q0 q1).1, (comp_tup2 q0 q1).2]
  have hxl : x.length = lin lam := hx.trans hnInC
  obtain ⟨x', hx'⟩ : ∃ x' : DecCosetMoE.Bits (lin lam), List.ofFn x' = x := by
    refine ⟨fun i => x.get (Fin.cast hxl.symm i), ?_⟩
    apply List.ext_get
    · simp [hxl]
    · intro i h1 h2
      simp
  have hCl : (C.eval x).length = lout lam := by
    unfold PPADSIS.SubexpSIS.Circuit.eval
    simp [houtC]
  have hFl := hF lam K hK x hxl
  refine dec_correct_gen A hA s t _ _ (false :: xorStr (F.eval (pair K x)) (C.eval x))
    (false :: F.eval (pair K x)) (C.eval x) ?_ ?_ (xorStr_tail' _ _ (by rw [hFl, hCl]))
  · intro a ha
    obtain ⟨hWF0, hn0, -, he0⟩ := hv0 lam (decBCd o0) C K
    have hlen : (f2Str a ++ x).length = (qb.build0 (decBCd o0) C K).nIn := by
      rw [hn0, List.length_append, hxl]; simp [f2Str]
    show (decBCd q0).eval (f2Str a ++ x) = _
    rw [obf_supp O hO lam _ hWF0 _ hlen q0 hq0]
    have h := he0 (fun i => decide (a i = 1)) x'
    have hfs : List.ofFn (fun i => decide (a i = 1)) = f2Str a := rfl
    rw [hfs, hx'] at h
    rw [h]
    obtain ⟨hWFm, hnm, -, hem⟩ := hmem1 (4 * n lam) A s
    rw [obf_supp O hO lam _ hWFm (f2Str a) (by simp [f2Str, hnm]) o0 ho0, hem a]
    simp [ha]
  · intro a ha
    obtain ⟨hWF1, hn1, -, he1⟩ := hv1 lam (decBCd o1) K
    have hlen : (f2Str a ++ x).length = (qb.build1 (decBCd o1) K).nIn := by
      rw [hn1, List.length_append, hxl]; simp [f2Str]
    show (decBCd q1).eval (f2Str a ++ x) = _
    rw [obf_supp O hO lam _ hWF1 _ hlen q1 hq1]
    have h := he1 (fun i => decide (a i = 1)) x'
    have hfs : List.ofFn (fun i => decide (a i = 1)) = f2Str a := rfl
    rw [hfs, hx'] at h
    rw [h]
    obtain ⟨hWFm, hnm, -, hem⟩ := hmem1 (4 * n lam) (perpF A) t
    rw [obf_supp O hO lam _ hWFm (f2Str a) (by simp [f2Str, hnm]) o1 ho1, hem a]
    simp [ha]


open Classical in
/-- The evaluation POVM of the UPO construction, written out. -/
noncomputable def Eexp (n : ℕ → ℕ) (lam : ℕ) (c x : Str) :
    Str →₀ Matrix (DecCosetMoE.Bits (4 * n lam)) (DecCosetMoE.Bits (4 * n lam)) ℂ :=
  ∑ y0 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image
      (fun a => (decBCd (comp c 0)).eval (f2Str a ++ x)),
    ∑ y1 ∈ (Finset.univ : Finset (F2V (4 * n lam))).image
      (fun a => (decBCd (comp c 1)).eval (f2Str a ++ x)),
      Finsupp.single (xorStr y0 y1).tail
        (ofF2Mat (valProj (fun a => (decBCd (comp c 0)).eval (f2Str a ++ x)) y0 *
          DecCosetMoE.hadamardN (4 * n lam) *
          valProj (fun a => (decBCd (comp c 1)).eval (f2Str a ++ x)) y1 *
          DecCosetMoE.hadamardN (4 * n lam) *
          valProj (fun a => (decBCd (comp c 0)).eval (f2Str a ++ x)) y0))

lemma reTr_mul_ite {κ : Type*} [Fintype κ] [DecidableEq κ] (X Y : Matrix κ κ ℂ) (b : Prop)
    [Decidable b] (r : ℝ) :
    reTr (X * (if b then ((r : ℝ) : ℂ) • Y else 0)) = if b then r * reTr (X * Y) else 0 := by
  split_ifs
  · simp only [reTr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · simp [reTr]

lemma wsum (d : FDist) (hd : d.sum (fun _ p => p) = 1) (P D : ℝ) :
    ∑ o ∈ d.support, P * d o / D = P / D := by
  unfold Finsupp.sum at hd
  simp only [mul_div_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_div, hd]
  ring

lemma wsum1 (d : FDist) (hd : d.sum (fun _ p => p) = 1) (D : ℝ) :
    ∑ o ∈ d.support, d o / D = 1 / D := by
  unfold Finsupp.sum at hd
  rw [← Finset.sum_div, hd]

lemma wsumO (O : Obfuscator) (lam : ℕ) (C : BCirc) (P D : ℝ) :
    ∑ o ∈ (obfDist O lam C).support, P * (obfDist O lam C) o / D = P / D :=
  wsum _ (A4S14.pptDist_sum _ _) P D

lemma wsumP (Mc : UPPT) (y : Str) (P D : ℝ) :
    ∑ o ∈ (pptDist Mc y).support, P * (pptDist Mc y) o / D = P / D :=
  wsum _ (A4S14.pptDist_sum _ _) P D

lemma wsum1O (O : Obfuscator) (lam : ℕ) (C : BCirc) (D : ℝ) :
    ∑ o ∈ (obfDist O lam C).support, (obfDist O lam C) o / D = 1 / D :=
  wsum1 _ (A4S14.pptDist_sum _ _) D

lemma eval_eq' (O : Obfuscator) (F : PPRF) (n : ℕ → ℕ) (mem : MemBuilder) (qb : QBuilder)
    (lam : ℕ) (C : BCirc) (c x : Str) :
    (upoConstr O F n mem qb).eval lam c x ((upoConstr O F n mem qb).obf lam C c).n =
      Eexp n lam c x :=
  eval_eq O F n mem qb lam C c x

open A4S14 in
open Classical in
/-- **Lemma 15 (Correctness)** (arXiv:2608.18841v2, Lemma 15, p. 83). -/
theorem solution (O : Obfuscator) (hO : ObfCorrect O) (F : PPRF) (n lin lout : ℕ → ℕ)
    (hF : ∀ lam, ∀ K ∈ (pptDist F.gen (unary lam)).support, ∀ x : Str, x.length = lin lam →
      (F.eval (pair K x)).length = lout lam)
    (mem : MemBuilder) (sz : ℕ → ℕ) (qb : QBuilder) (hmem : mem.Valid sz)
    (hqb : qb.Valid F n lin lout) :
    (upoConstr O F n mem qb).PerfectlyCorrect (allCircs lin lout) := by
  intro lam C hC x hx
  obtain ⟨hmem1, -⟩ := hmem
  unfold UPOScheme.corrProb
  have hsum : ∀ c, reTr (((upoConstr O F n mem qb).eval lam c x
      ((upoConstr O F n mem qb).obf lam C c).n) (C.eval x) * ((upoConstr O F n mem qb).obf lam C c).mat) =
      reTr ((Eexp n lam c x) (C.eval x) * (∑ A ∈ subspacesDim (4 * n lam) (2 * n lam), ∑ s : F2V (4 * n lam), ∑ t : F2V (4 * n lam),
      ∑ o0 ∈ (obfDist O lam (mem (4 * n lam) A s)).support,
        ∑ o1 ∈ (obfDist O lam (mem (4 * n lam) (perpF A) t)).support,
          ∑ K ∈ (pptDist F.gen (unary lam)).support,
            ∑ q0 ∈ (obfDist O lam (qb.build0 (decBCd o0) C K)).support,
              ∑ q1 ∈ (obfDist O lam (qb.build1 (decBCd o1) K)).support,
                if tup [q0, q1] = c then
                  ((((obfDist O lam (mem (4 * n lam) A s)) o0 *
                    (obfDist O lam (mem (4 * n lam) (perpF A) t)) o1 *
                    (pptDist F.gen (unary lam)) K * (obfDist O lam (qb.build0 (decBCd o0) C K)) q0 *
                    (obfDist O lam (qb.build1 (decBCd o1) K)) q1 /
                    ((subspacesDim (4 * n lam) (2 * n lam)).card * (2 : ℝ) ^ (4 * n lam) *
                      (2 : ℝ) ^ (4 * n lam)) : ℝ) : ℂ) • ofF2Mat (cosetState A s t))
                else 0 : Matrix (DecCosetMoE.Bits (4 * n lam)) (DecCosetMoE.Bits (4 * n lam)) ℂ)) := by
    intro c
    rw [eval_eq' O F n mem qb lam C c x]
    rfl
  rw [Finset.sum_congr rfl (fun c _ => hsum c)]
  simp only [Matrix.mul_sum, reTr_sum', reTr_mul_ite]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext s; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext s; arg 2; ext t; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext s; arg 2; ext t; arg 2; ext o0; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext s; arg 2; ext t; arg 2; ext o0; arg 2; ext o1; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext s; arg 2; ext t; arg 2; ext o0; arg 2; ext o1; arg 2; ext K; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext s; arg 2; ext t; arg 2; ext o0; arg 2; ext o1; arg 2; ext K; arg 2; ext q0; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  have hmS : ∀ A ∈ subspacesDim (4 * n lam) (2 * n lam), ∀ s t : F2V (4 * n lam),
      ∀ o0 ∈ (obfDist O lam (mem (4 * n lam) A s)).support,
      ∀ o1 ∈ (obfDist O lam (mem (4 * n lam) (perpF A) t)).support,
      ∀ K ∈ (pptDist F.gen (unary lam)).support,
      ∀ q0 ∈ (obfDist O lam (qb.build0 (decBCd o0) C K)).support,
      ∀ q1 ∈ (obfDist O lam (qb.build1 (decBCd o1) K)).support,
      tup [q0, q1] ∈ (upoConstr O F n mem qb).obfSupp lam C := by
    intro A hA s t o0 ho0 o1 ho1 K hK q0 hq0 q1 hq1
    simp only [upoConstr]
    refine Finset.mem_biUnion.mpr ⟨(A, (s, t)), Finset.mem_product.mpr ⟨hA, Finset.mem_univ _⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨o0, ho0, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨o1, ho1, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨K, hK, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨q0, hq0, ?_⟩
    exact Finset.mem_image.mpr ⟨q1, hq1, rfl⟩
  have hsubA : ∀ A ∈ subspacesDim (4 * n lam) (2 * n lam), IsSubspaceF A := by
    intro A hA
    unfold subspacesDim at hA
    exact (Finset.mem_filter.mp hA).2.1
  refine Eq.trans (Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun s _ =>
    Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun o0 ho0 =>
    Finset.sum_congr rfl (fun o1 ho1 => Finset.sum_congr rfl (fun K hK =>
    Finset.sum_congr rfl (fun q0 hq0 => Finset.sum_congr rfl (fun q1 hq1 => by
      rw [if_pos (hmS A hA s t o0 ho0 o1 ho1 K hK q0 hq0 q1 hq1),
        show reTr ((Eexp n lam (tup [q0, q1]) x) (C.eval x) * ofF2Mat (cosetState A s t)) = 1 from
          tuple_correct O hO F n lin lout hF mem sz qb hmem1 hqb lam C hC x hx A (hsubA A hA) s t
            o0 ho0 o1 ho1 K hK q0 hq0 q1 hq1,
        mul_one]))))))))) ?_
  simp only [wsumO, wsumP, wsum1O]
  simp only [Finset.sum_const, Finset.card_univ, c1_card_F2V, nsmul_eq_mul]
  have hSpos : (0 : ℝ) < (subspacesDim (4 * n lam) (2 * n lam)).card := by
    exact_mod_cast Finset.card_pos.mpr (exists_subspace (4 * n lam) (2 * n lam) (by omega))
  push_cast
  field_simp
