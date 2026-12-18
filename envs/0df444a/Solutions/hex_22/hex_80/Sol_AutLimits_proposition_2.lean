-- Prove2me | solution 1 for AutLimits.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:01:00.119673+00:00
-- url     : https://prove2.me/submissions/3fd8871d-4492-4d98-ac4e-b6eb4c95b1a9

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Pointwise

namespace AP2

open AutLimits

/-! ### The standard symplectic form -/

section Symp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma omega_apply (a b : ι ⊕ ι) : omegaMat ι a b = if a = Sum.swap b then 1 else 0 := by
  rcases a with i | i <;> rcases b with j | j <;>
    simp [omegaMat, Matrix.one_apply, eq_comm]

lemma symp_eq (v w : BVec ι) : symp v w = ∑ a, v a * w (Sum.swap a) := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, mul_one]
  · intro b _ hb
    rw [omega_apply, if_neg (fun h => hb (by rw [h, Sum.swap_swap])), mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_comm (v w : BVec ι) : symp v w = symp w v := by
  rw [symp_eq, symp_eq, ← (Equiv.sumComm ι ι).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Equiv.sumComm_apply, Sum.swap_swap]
  ring

lemma symp_add_left (u v w : BVec ι) : symp (u + v) w = symp u w + symp v w := by
  unfold symp; rw [LinearMap.map_add₂]

lemma symp_add_right (u v w : BVec ι) : symp u (v + w) = symp u v + symp u w := by
  unfold symp; rw [map_add]

lemma symp_sub_left (u v w : BVec ι) : symp (u - v) w = symp u w - symp v w := by
  unfold symp; rw [LinearMap.map_sub₂]

lemma symp_smul_left (c : ZMod 2) (u w : BVec ι) : symp (c • u) w = c * symp u w := by
  unfold symp; rw [LinearMap.map_smul₂, smul_eq_mul]

lemma symp_smul_right (c : ZMod 2) (u w : BVec ι) : symp u (c • w) = c * symp u w := by
  unfold symp; rw [map_smul, smul_eq_mul]

lemma symp_sum_left {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp (∑ a ∈ s, f a) w = ∑ a ∈ s, symp (f a) w := by
  unfold symp; rw [LinearMap.map_sum₂]

lemma symp_sum_right {α : Type} (s : Finset α) (f : α → BVec ι) (w : BVec ι) :
    symp w (∑ a ∈ s, f a) = ∑ a ∈ s, symp w (f a) := by
  unfold symp; rw [map_sum]

lemma mem_sympPerp (U : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ sympPerp U ↔ ∀ u ∈ U, symp u v = 0 := by
  unfold sympPerp
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rfl

lemma symp_single (v : BVec ι) (a : ι ⊕ ι) : symp v (Pi.single (Sum.swap a) 1) = v a := by
  rw [symp_eq, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [Pi.single_apply, if_neg, mul_zero]
    intro h; apply hb
    have := congrArg Sum.swap h
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma symp_nondeg : (sympForm ι).Nondegenerate := by
  constructor
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    unfold symp at h2
    rw [h2] at this
    simpa using this
  · intro m hm
    ext a
    have := hm (Pi.single (Sum.swap a) 1)
    have h2 : symp m (Pi.single (Sum.swap a) 1) = m a := symp_single m a
    rw [symp_comm] at h2
    unfold symp at h2
    rw [h2] at this
    simpa using this

lemma symp_refl : (sympForm ι).IsRefl := by
  intro x y h
  have : symp x y = 0 := h
  rw [symp_comm] at this
  exact this

lemma omega_mul_left (A : BMat ι) (a b : ι ⊕ ι) : (omegaMat ι * A) a b = A (Sum.swap a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap a)]
  · rw [omega_apply, if_pos (Sum.swap_swap a).symm, one_mul]
  · intro x _ hx
    rw [omega_apply, if_neg (fun h => hx (by rw [h, Sum.swap_swap])), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_right (A : BMat ι) (a b : ι ⊕ ι) : (A * omegaMat ι) a b = A a (Sum.swap b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.swap b)]
  · rw [omega_apply, if_pos rfl, mul_one]
  · intro x _ hx
    rw [omega_apply, if_neg hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma omega_mul_self : omegaMat ι * omegaMat ι = 1 := by
  ext a b
  rw [omega_mul_left, omega_apply, Matrix.one_apply]
  congr 1
  apply propext
  constructor
  · intro h; have := congrArg Sum.swap h; simpa using this
  · intro h; rw [h]

end Symp


/-! ### Pauli algebra -/

section Pauli

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- `(-1)^t`. -/
def sg (t : ZMod 2) : ℂ := (-1 : ℂ) ^ t.val

lemma zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

lemma sg_cases (t : ZMod 2) : sg t = if t = 0 then 1 else -1 := by
  haveI : Fact (1 < 2) := ⟨by norm_num⟩
  rcases zmod2_cases t with rfl | rfl
  · simp [sg]
  · simp [sg, ZMod.val_one]

lemma sg_add (s t : ZMod 2) : sg (s + t) = sg s * sg t := by
  rw [sg_cases, sg_cases s, sg_cases t]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;> simp [h11]

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma sg_one : sg 1 = -1 := by rw [sg_cases]; simp

lemma sg_mul_self (t : ZMod 2) : sg t * sg t = 1 := by
  rw [sg_cases]; rcases zmod2_cases t with rfl | rfl <;> simp

lemma sg_ne_zero (t : ZMod 2) : sg t ≠ 0 := by
  rw [sg_cases]; rcases zmod2_cases t with rfl | rfl <;> simp

lemma sg_star (t : ZMod 2) : star (sg t) = sg t := by
  rw [sg_cases]; rcases zmod2_cases t with rfl | rfl <;> simp

lemma sg_inj {s t : ZMod 2} (h : sg s = sg t) : s = t := by
  rw [sg_cases, sg_cases t] at h
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl <;>
    first | rfl | (norm_num at h)

lemma ket_add_self (x : Ket Q) : x + x = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  exact key _

lemma dot2_add_right (z b x : Ket Q) : dot2 z (b + x) = dot2 z b + dot2 z x := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

lemma dot2_add_left (z z' b : Ket Q) : dot2 (z + z') b = dot2 z b + dot2 z' b := by
  simp [dot2, add_mul, Finset.sum_add_distrib]

lemma dot2_comm (z b : Ket Q) : dot2 z b = dot2 b z := by
  simp [dot2, mul_comm]

lemma dot2_zero_right (z : Ket Q) : dot2 z 0 = 0 := by simp [dot2]

lemma P_apply (x z a b : Ket Q) :
    pauliXZ x z a b = if a = b + x then sg (dot2 z b) else 0 := rfl

lemma P_mul (x z x' z' : Ket Q) :
    pauliXZ x z * pauliXZ x' z' = sg (dot2 z x') • pauliXZ (x + x') (z + z') := by
  ext a c
  rw [Matrix.mul_apply, Finset.sum_eq_single (c + x')]
  · simp only [P_apply, Matrix.smul_apply, smul_eq_mul, if_true, eq_self_iff_true, ↓reduceIte]
    by_cases h : a = c + x' + x
    · rw [if_pos h, if_pos (by rw [h, add_assoc, add_comm x' x])]
      rw [dot2_add_right, dot2_add_left, sg_add, sg_add]
      ring
    · rw [if_neg h, if_neg (by intro h'; apply h; rw [h', add_assoc, add_comm x x']), zero_mul,
        mul_zero]
  · intro b _ hb
    simp only [P_apply]
    rw [if_neg (show ¬ b = c + x' from hb), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma P_zero : pauliXZ (0 : Ket Q) 0 = 1 := by
  ext a b
  rw [P_apply, Matrix.one_apply, add_zero]
  by_cases h : a = b
  · rw [if_pos h, if_pos h, dot2]; simp [sg]
  · rw [if_neg h, if_neg h]

lemma P_star (x z : Ket Q) : star (pauliXZ x z) = sg (dot2 z x) • pauliXZ x z := by
  ext a b
  rw [Matrix.star_apply, Matrix.smul_apply, P_apply, P_apply, smul_eq_mul]
  have hiff : (b = a + x) ↔ (a = b + x) := by
    constructor
    · intro h; rw [h, add_assoc, ket_add_self, add_zero]
    · intro h; rw [h, add_assoc, ket_add_self, add_zero]
  by_cases h : a = b + x
  · rw [if_pos (hiff.mpr h), if_pos h, sg_star, h, dot2_add_right, sg_add]
    ring
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, star_zero, mul_zero]

/-- The labels of `pauliOp`. -/
lemma xPart_add (u w : BVec Q) : xPart (u + w) = xPart u + xPart w := rfl
lemma zPart_add (u w : BVec Q) : zPart (u + w) = zPart u + zPart w := rfl

lemma Pop_mul (u w : BVec Q) :
    pauliOp u * pauliOp w = sg (dot2 (zPart u) (xPart w)) • pauliOp (u + w) := by
  unfold pauliOp; rw [P_mul, xPart_add, zPart_add]

lemma Pop_zero : pauliOp (0 : BVec Q) = 1 := by
  have h1 : xPart (0 : BVec Q) = 0 := rfl
  have h2 : zPart (0 : BVec Q) = 0 := rfl
  unfold pauliOp; rw [h1, h2, P_zero]

lemma Pop_star (u : BVec Q) : star (pauliOp u) = sg (dot2 (zPart u) (xPart u)) • pauliOp u := by
  unfold pauliOp; rw [P_star]

lemma bvec_add_self (u : BVec Q) : u + u = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have key : ∀ a : ZMod 2, a + a = 0 := by decide
  exact key _

lemma Pop_mul_star (u : BVec Q) : pauliOp u * star (pauliOp u) = 1 := by
  rw [Pop_star, Matrix.mul_smul, Pop_mul, smul_smul, sg_mul_self, one_smul, bvec_add_self, Pop_zero]

lemma Pop_star_mul (u : BVec Q) : star (pauliOp u) * pauliOp u = 1 := by
  rw [Pop_star, Matrix.smul_mul, Pop_mul, smul_smul, sg_mul_self, one_smul, bvec_add_self, Pop_zero]

lemma symp_dot (u w : BVec Q) :
    symp u w = dot2 (xPart u) (zPart w) + dot2 (zPart u) (xPart w) := by
  rw [symp_eq, Fintype.sum_sum_type]
  simp [dot2, xPart, zPart]

lemma Pop_conj (v w : BVec Q) :
    pauliOp v * pauliOp w * star (pauliOp v) = sg (symp v w) • pauliOp w := by
  rw [Pop_star, Matrix.mul_smul, Pop_mul, Matrix.smul_mul, Pop_mul, smul_smul, smul_smul]
  have hw : v + w + v = w := by
    rw [add_comm v w, add_assoc, bvec_add_self, add_zero]
  rw [hw, symp_dot, zPart_add, dot2_add_left]
  congr 1
  rw [sg_add, sg_add, dot2_comm (xPart v) (zPart w)]
  have := sg_mul_self (dot2 (zPart v) (xPart v))
  linear_combination (sg (dot2 (zPart v) (xPart w)) * sg (dot2 (zPart w) (xPart v))) * this

/-- Coefficient and label of a Pauli are determined. -/
lemma Pop_entry (u : BVec Q) : pauliOp u (xPart u) 0 = 1 := by
  unfold pauliOp; rw [P_apply, zero_add, if_pos rfl, dot2_zero_right, sg_zero]

lemma Pop_entry_ne (u : BVec Q) (a : Ket Q) (h : a ≠ xPart u) : pauliOp u a 0 = 0 := by
  unfold pauliOp; rw [P_apply, zero_add, if_neg h]

lemma Pop_inj {c c' : ℂ} {u u' : BVec Q} (hc : c ≠ 0) (h : c • pauliOp u = c' • pauliOp u') :
    u = u' ∧ c = c' := by
  have e1 := congrFun (congrFun h (xPart u)) 0
  simp only [Matrix.smul_apply, smul_eq_mul, Pop_entry] at e1
  have hx : xPart u = xPart u' := by
    by_contra hne
    rw [Pop_entry_ne u' _ hne, mul_zero, mul_one] at e1
    exact hc e1
  rw [hx, Pop_entry, mul_one, mul_one] at e1
  refine ⟨?_, e1⟩
  have hz : zPart u = zPart u' := by
    funext i
    have e2 := congrFun (congrFun h (Pi.single i 1 + xPart u)) (Pi.single i 1)
    simp only [Matrix.smul_apply, smul_eq_mul] at e2
    unfold pauliOp at e2
    rw [P_apply, P_apply, if_pos rfl, if_pos (by rw [hx]), e1] at e2
    have e3 := sg_inj (mul_left_cancel₀ (e1 ▸ hc) e2)
    simpa [dot2, Pi.single_apply] using e3
  funext p
  rcases p with i | i
  · exact congrFun hx i
  · exact congrFun hz i

end Pauli


/-! ### Structure of the Pauli group and of signed stabilizer groups -/

section Stab

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma c4_cases (c : ℂ) (h : c ^ 4 = 1) :
    c = 1 ∨ c = -1 ∨ c = Complex.I ∨ c = -Complex.I := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h0 : (c - 1) * (c + 1) * (c - Complex.I) * (c + Complex.I) = 0 := by
    linear_combination h + (1 - c ^ 2) * hI
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h3 | h3
      · left; linear_combination h3
      · right; left; linear_combination h3
    · right; right; left; linear_combination h2
  · right; right; right; linear_combination h1

lemma sg_pow_four (t : ZMod 2) : sg t ^ 4 = 1 := by
  have := sg_mul_self t
  calc sg t ^ 4 = (sg t * sg t) ^ 2 := by ring
    _ = 1 := by rw [this, one_pow]

lemma unit_inv_form (x : (Op Q)ˣ) (c : ℂ) (u : BVec Q) (hc : c ≠ 0)
    (hu : (x : Op Q) = c • pauliOp u) :
    ((x⁻¹ : (Op Q)ˣ) : Op Q) = (c⁻¹ * sg (dot2 (zPart u) (xPart u))) • pauliOp u := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [hu, Matrix.smul_mul, Matrix.mul_smul, Pop_mul, smul_smul, smul_smul, bvec_add_self, Pop_zero]
  have key : c * (c⁻¹ * sg (dot2 (zPart u) (xPart u))) * sg (dot2 (zPart u) (xPart u)) = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sg_mul_self]
  rw [key, one_smul]

lemma pauli_form (s : (Op Q)ˣ) (hs : s ∈ pauliGroup Q) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ ∃ u : BVec Q, (s : Op Q) = c • pauliOp u := by
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨m, v, hv⟩ := hx
    refine ⟨Complex.I ^ m, ?_, v, hv⟩
    rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]
  | one => exact ⟨1, one_pow _, 0, by rw [Units.val_one, Pop_zero, one_smul]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, u, hu⟩ := hx
    obtain ⟨d, hd, w, hw⟩ := hy
    refine ⟨c * d * sg (dot2 (zPart u) (xPart w)), ?_, u + w, ?_⟩
    · rw [mul_pow, mul_pow, hc, hd, one_mul, one_mul, sg_pow_four]
    · rw [Units.val_mul, hu, hw, Matrix.smul_mul, Matrix.mul_smul, Pop_mul, smul_smul, smul_smul]
  | inv x _ hx =>
    obtain ⟨c, hc, u, hu⟩ := hx
    have hc0 : c ≠ 0 := by intro h0; rw [h0] at hc; norm_num at hc
    refine ⟨c⁻¹ * sg (dot2 (zPart u) (xPart u)), ?_, u, unit_inv_form x c u hc0 hu⟩
    rw [mul_pow, inv_pow, hc, inv_one, one_mul, sg_pow_four]

variable {k : ℕ} (C : SignedStabCode Q k)

lemma S_form (s : (Op Q)ˣ) (hs : s ∈ C.S) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ ∃ u : BVec Q, (s : Op Q) = c • pauliOp u :=
  pauli_form s (C.le_pauli hs)

lemma coef_ne_zero (s : (Op Q)ˣ) (c : ℂ) (u : BVec Q) (h : (s : Op Q) = c • pauliOp u) : c ≠ 0 := by
  intro h0
  rw [h0, zero_smul] at h
  exact Units.ne_zero s h

lemma scalar_mem (r : (Op Q)ˣ) (hr : r ∈ C.S) (μ : ℂ) (h : (r : Op Q) = μ • (1 : Op Q)) : r = 1 := by
  obtain ⟨e, he, w, hw⟩ := S_form C r hr
  have hμ0 : μ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at h; exact Units.ne_zero r h
  have h1 : μ • pauliOp (0 : BVec Q) = e • pauliOp w := by rw [Pop_zero, ← h, hw]
  obtain ⟨-, hμe⟩ := Pop_inj hμ0 h1
  rw [← hμe] at he
  rcases c4_cases μ he with h2 | h2 | h2 | h2
  · apply Units.ext; rw [h, h2, one_smul, Units.val_one]
  · exfalso; apply C.neg_one_not_mem
    have : r = -1 := by
      apply Units.ext; rw [h, h2, Units.val_neg, Units.val_one, neg_one_smul]
    rw [← this]; exact hr
  · exfalso; apply C.neg_one_not_mem
    have : r * r = -1 := by
      apply Units.ext
      rw [Units.val_mul, h, h2, Units.val_neg, Units.val_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.one_mul, Complex.I_mul_I, neg_one_smul]
    rw [← this]; exact C.S.mul_mem hr hr
  · exfalso; apply C.neg_one_not_mem
    have : r * r = -1 := by
      apply Units.ext
      rw [Units.val_mul, h, h2, Units.val_neg, Units.val_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.one_mul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    rw [← this]; exact C.S.mul_mem hr hr

lemma S_uniq (s t : (Op Q)ˣ) (hs : s ∈ C.S) (ht : t ∈ C.S) (c d : ℂ) (u : BVec Q)
    (hsu : (s : Op Q) = c • pauliOp u) (htu : (t : Op Q) = d • pauliOp u) : s = t := by
  have hd0 := coef_ne_zero t d u htu
  have hr : s * t⁻¹ ∈ C.S := C.S.mul_mem hs (C.S.inv_mem ht)
  have hval : ((s * t⁻¹ : (Op Q)ˣ) : Op Q) =
      (c * (d⁻¹ * sg (dot2 (zPart u) (xPart u))) * sg (dot2 (zPart u) (xPart u))) • (1 : Op Q) := by
    rw [Units.val_mul, hsu, unit_inv_form t d u hd0 htu, Matrix.smul_mul, Matrix.mul_smul, Pop_mul,
      smul_smul, smul_smul, bvec_add_self, Pop_zero]
  have := scalar_mem C _ hr _ hval
  exact mul_inv_eq_one.mp this

lemma S_sq (s : (Op Q)ˣ) (hs : s ∈ C.S) : s * s = 1 := by
  obtain ⟨c, hc, u, hu⟩ := S_form C s hs
  apply scalar_mem C _ (C.S.mul_mem hs hs) (c * c * sg (dot2 (zPart u) (xPart u)))
  rw [Units.val_mul, hu, Matrix.smul_mul, Matrix.mul_smul, Pop_mul, smul_smul, smul_smul,
    bvec_add_self, Pop_zero]

lemma lab_iff (u : BVec Q) :
    u ∈ C.space ↔ ∃ s ∈ C.S, ∃ c : ℂ, (s : Op Q) = c • pauliOp u := by
  constructor
  · intro hu
    rw [C.space_eq] at hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨1, C.S.one_mem, 1, by rw [Units.val_one, Pop_zero, one_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, c, hc⟩ := hx
      obtain ⟨t, ht, d, hd⟩ := hy
      refine ⟨s * t, C.S.mul_mem hs ht, c * d * sg (dot2 (zPart x) (xPart y)), ?_⟩
      rw [Units.val_mul, hc, hd, Matrix.smul_mul, Matrix.mul_smul, Pop_mul, smul_smul, smul_smul]
    | smul a x _ hx =>
      rcases zmod2_cases a with rfl | rfl
      · rw [zero_smul]; exact ⟨1, C.S.one_mem, 1, by rw [Units.val_one, Pop_zero, one_smul]⟩
      · rw [one_smul]; exact hx
  · rintro ⟨s, hs, c, hc⟩
    rw [C.space_eq]
    exact Submodule.subset_span ⟨s, hs, c, hc⟩

end Stab


/-! ### Symplectic matrices on `Q` qubits -/

section SpQ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma J_eqQ : Matrix.J ι (ZMod 2) = omegaMat ι := by
  unfold Matrix.J omegaMat
  have : (-1 : Matrix ι ι (ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> decide
  rw [this]

lemma sp_transposeQ (h : Sp ι) : (toBMat h)ᵀ * omegaMat ι * toBMat h = omegaMat ι := by
  have := SymplecticGroup.mem_iff'.mp h.2
  rwa [J_eqQ] at this

lemma sp_inv_mulQ (h : Sp ι) : toBMat h⁻¹ * toBMat h = 1 := by
  have h1 : ((h⁻¹ * h : Sp ι) : BMat ι) = toBMat h⁻¹ * toBMat h := rfl
  rw [← h1, inv_mul_cancel]; rfl

lemma sp_mul_invQ (h : Sp ι) : toBMat h * toBMat h⁻¹ = 1 := by
  have h1 : ((h * h⁻¹ : Sp ι) : BMat ι) = toBMat h * toBMat h⁻¹ := rfl
  rw [← h1, mul_inv_cancel]; rfl

lemma symp_preservedQ (h : Sp ι) (u v : BVec ι) :
    symp (toBMat h *ᵥ u) (toBMat h *ᵥ v) = symp u v := by
  unfold symp sympForm
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  calc (toBMat h *ᵥ u) ⬝ᵥ omegaMat ι *ᵥ (toBMat h *ᵥ v)
      = u ⬝ᵥ ((toBMat h)ᵀ *ᵥ (omegaMat ι *ᵥ (toBMat h *ᵥ v))) := by
        conv_rhs => rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = u ⬝ᵥ (((toBMat h)ᵀ * omegaMat ι * toBMat h) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ omegaMat ι *ᵥ v := by rw [sp_transposeQ]

lemma smul_eq_mulVec (h : Sp ι) (u : BVec ι) : h • u = toBMat h *ᵥ u := rfl

end SpQ

end AP2

open AutLimits AP2 in
/-- **Proposition 2** (Pauli phase correction for binary stabilizer automorphisms;
arXiv:2609.19250v1, p. 30). Let `C` be an `⟦n, k⟧` stabilizer code with signed stabilizer group
`S` and binary stabilizer space `C`, and let `W` be a physical Clifford whose symplectic
representation `γ ∈ Sp(2n, F₂)` preserves `C`. Then some physical Pauli `P` has
`(PW) S (PW)† = S`; `PW` has the same symplectic representation `γ`, preserves the codespace, and
`γ` maps `C^⊥` onto itself, so that `PW` induces on `C^⊥/C` the logical action `[v] ↦ [γ v]`
determined by `γ`. -/
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : SignedStabCode Q k)
    (W : Op Q) (hW : W ∈ unitary (Op Q)) (γ : Sp Q) (hγ : HasSympRep W (toBMat γ))
    (hC : γ • (C.space : Set (BVec Q)) = C.space) :
    ∃ v : BVec Q,
      (∀ s : (Op Q)ˣ, s ∈ C.S ↔
        ∃ s' ∈ C.S, (s : Op Q) = (pauliOp v * W) * (s' : Op Q) * star (pauliOp v * W)) ∧
      HasSympRep (pauliOp v * W) (toBMat γ) ∧
      PreservesSpace (codespace C) (pauliOp v * W) ∧
      γ • (sympPerp C.space : Set (BVec Q)) = sympPerp C.space := by
  classical
  have hWu1 : star W * W = 1 := Unitary.star_mul_self_of_mem hW
  have hWu2 : W * star W = 1 := Unitary.mul_star_self_of_mem hW
  have hCin : ∀ u ∈ C.space, toBMat γ *ᵥ u ∈ C.space := by
    intro u hu
    have : γ • u ∈ γ • (C.space : Set (BVec Q)) := Set.smul_mem_smul_set hu
    rw [hC] at this
    exact this
  have hCsurj : ∀ w ∈ C.space, ∃ u ∈ C.space, toBMat γ *ᵥ u = w := by
    intro w hw
    have : w ∈ γ • (C.space : Set (BVec Q)) := by rw [hC]; exact hw
    obtain ⟨u, hu, huw⟩ := Set.mem_smul_set.mp this
    exact ⟨u, hu, huw⟩
  -- the sign character
  have hsign : ∀ u ∈ C.space, ∃ ℓ : ZMod 2, ∀ s ∈ C.S, ∀ c : ℂ, (s : Op Q) = c • pauliOp u →
      ∀ t ∈ C.S, ∀ e : ℂ, (t : Op Q) = e • pauliOp (toBMat γ *ᵥ u) →
        W * (s : Op Q) * star W = sg ℓ • (t : Op Q) := by
    intro u hu
    obtain ⟨s0, hs0, c0, hc0⟩ := (lab_iff C u).mp hu
    obtain ⟨t0, ht0, e0, he0⟩ := (lab_iff C (toBMat γ *ᵥ u)).mp (hCin u hu)
    obtain ⟨d, hd⟩ := hγ u
    have he00 : e0 ≠ 0 := coef_ne_zero t0 e0 _ he0
    have hconj : W * (s0 : Op Q) * star W = (c0 * d * e0⁻¹) • (t0 : Op Q) := by
      rw [hc0, he0, Matrix.mul_smul, Matrix.smul_mul, hd, smul_smul, smul_smul]
      congr 1
      field_simp
    have hsq : (c0 * d * e0⁻¹) * (c0 * d * e0⁻¹) = 1 := by
      have h1 : (W * (s0 : Op Q) * star W) * (W * (s0 : Op Q) * star W) = 1 := by
        calc (W * (s0 : Op Q) * star W) * (W * (s0 : Op Q) * star W)
            = W * ((s0 : Op Q) * (star W * W) * (s0 : Op Q)) * star W := by
              simp only [Matrix.mul_assoc]
          _ = W * ((s0 * s0 : (Op Q)ˣ) : Op Q) * star W := by
              rw [hWu1, Matrix.mul_one, Units.val_mul]
          _ = 1 := by rw [S_sq C s0 hs0, Units.val_one, Matrix.mul_one, hWu2]
      rw [hconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, S_sq C t0 ht0,
        Units.val_one] at h1
      have := congrFun (congrFun h1 0) 0
      simpa using this
    have hμ1 : c0 * d * e0⁻¹ = 1 ∨ c0 * d * e0⁻¹ = -1 := by
      have : (c0 * d * e0⁻¹ - 1) * (c0 * d * e0⁻¹ + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ZMod 2, sg ℓ = c0 * d * e0⁻¹ := by
      rcases hμ1 with h | h
      · exact ⟨0, by rw [sg_zero, h]⟩
      · exact ⟨1, by rw [sg_one, h]⟩
    refine ⟨ℓ, ?_⟩
    intro s hs c hc t ht e he
    have hss : s = s0 := S_uniq C s s0 hs hs0 c c0 u hc hc0
    have htt : t = t0 := S_uniq C t t0 ht ht0 e e0 _ he he0
    rw [hss, htt, hconj, hℓ]
  choose! ℓ hℓ using hsign
  have hadd : ∀ u ∈ C.space, ∀ w ∈ C.space, ℓ (u + w) = ℓ u + ℓ w := by
    intro u hu w hw
    obtain ⟨su, hsu, cu, hcu⟩ := (lab_iff C u).mp hu
    obtain ⟨sw, hsw, cw, hcw⟩ := (lab_iff C w).mp hw
    obtain ⟨tu, htu, eu, heu⟩ := (lab_iff C (toBMat γ *ᵥ u)).mp (hCin u hu)
    obtain ⟨tw, htw, ew, hew⟩ := (lab_iff C (toBMat γ *ᵥ w)).mp (hCin w hw)
    have h1 := hℓ u hu su hsu cu hcu tu htu eu heu
    have h2 := hℓ w hw sw hsw cw hcw tw htw ew hew
    have hsuw : ((su * sw : (Op Q)ˣ) : Op Q) =
        (cu * cw * sg (dot2 (zPart u) (xPart w))) • pauliOp (u + w) := by
      rw [Units.val_mul, hcu, hcw, Matrix.smul_mul, Matrix.mul_smul, Pop_mul, smul_smul, smul_smul]
    have htuw : ((tu * tw : (Op Q)ˣ) : Op Q) =
        (eu * ew * sg (dot2 (zPart (toBMat γ *ᵥ u)) (xPart (toBMat γ *ᵥ w)))) •
          pauliOp (toBMat γ *ᵥ (u + w)) := by
      rw [Units.val_mul, heu, hew, Matrix.smul_mul, Matrix.mul_smul, Pop_mul, smul_smul, smul_smul,
        Matrix.mulVec_add]
    have h3 := hℓ (u + w) (C.space.add_mem hu hw) (su * sw) (C.S.mul_mem hsu hsw) _ hsuw (tu * tw)
      (C.S.mul_mem htu htw) _ htuw
    have h4 : W * ((su * sw : (Op Q)ˣ) : Op Q) * star W =
        (W * (su : Op Q) * star W) * (W * (sw : Op Q) * star W) := by
      rw [Units.val_mul]
      calc W * ((su : Op Q) * (sw : Op Q)) * star W
          = W * (su : Op Q) * (star W * W) * (sw : Op Q) * star W := by
            rw [hWu1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (W * (su : Op Q) * star W) * (W * (sw : Op Q) * star W) := by
            simp only [Matrix.mul_assoc]
    rw [h4, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul] at h3
    have hne : ((tu * tw : (Op Q)ˣ) : Op Q) ≠ 0 := Units.ne_zero _
    have h5 := smul_left_injective ℂ hne h3
    apply sg_inj
    rw [sg_add]
    exact h5.symm
  have hℓ0 : ℓ 0 = 0 := by
    have := hadd 0 C.space.zero_mem 0 C.space.zero_mem
    rw [add_zero] at this
    have key : ∀ a : ZMod 2, a = a + a → a = 0 := by decide
    exact key _ this
  let f : C.space →+ ZMod 2 :=
    { toFun := fun x => ℓ (x : BVec Q)
      map_zero' := hℓ0
      map_add' := fun x y => hadd x x.2 y y.2 }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (f.toZModLinearMap 2)
  have hgℓ : ∀ u ∈ C.space, g u = ℓ u := by
    intro u hu
    have := LinearMap.congr_fun hg ⟨u, hu⟩
    exact this
  let h' : Module.Dual (ZMod 2) (BVec Q) := g.comp (Matrix.toLin' (toBMat γ⁻¹))
  set v : BVec Q := ((sympForm Q).toDual symp_nondeg).symm h' with hvdef
  have hv : ∀ y, symp v y = h' y := fun y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := symp_nondeg) h' y
  have hvℓ : ∀ u ∈ C.space, symp v (toBMat γ *ᵥ u) = ℓ u := by
    intro u hu
    rw [hv]
    show g (toBMat γ⁻¹ *ᵥ (toBMat γ *ᵥ u)) = ℓ u
    rw [Matrix.mulVec_mulVec, sp_inv_mulQ, Matrix.one_mulVec, hgℓ u hu]
  have hstarU : star (pauliOp v * W) = star W * star (pauliOp v) := Matrix.star_mul _ _
  have hUU : star (pauliOp v * W) * (pauliOp v * W) = 1 := by
    rw [hstarU]
    calc star W * star (pauliOp v) * (pauliOp v * W) = star W * (star (pauliOp v) * pauliOp v) * W := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Pop_star_mul, Matrix.mul_one, hWu1]
  have hkey : ∀ u ∈ C.space, ∀ s ∈ C.S, ∀ c : ℂ, (s : Op Q) = c • pauliOp u →
      ∀ t ∈ C.S, ∀ e : ℂ, (t : Op Q) = e • pauliOp (toBMat γ *ᵥ u) →
        (pauliOp v * W) * (s : Op Q) * star (pauliOp v * W) = (t : Op Q) := by
    intro u hu s hs c hc t ht e he
    calc (pauliOp v * W) * (s : Op Q) * star (pauliOp v * W)
        = pauliOp v * (W * (s : Op Q) * star W) * star (pauliOp v) := by
          rw [hstarU]; simp only [Matrix.mul_assoc]
      _ = pauliOp v * (sg (ℓ u) • (t : Op Q)) * star (pauliOp v) := by
          rw [hℓ u hu s hs c hc t ht e he]
      _ = (t : Op Q) := by
          rw [he, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Pop_conj,
            hvℓ u hu, smul_smul, smul_smul]
          congr 1
          have := sg_mul_self (ℓ u)
          linear_combination e * this
  have hfwd : ∀ s ∈ C.S, ∃ s' ∈ C.S,
      (s : Op Q) = (pauliOp v * W) * (s' : Op Q) * star (pauliOp v * W) := by
    intro s hs
    obtain ⟨e, -, w, hw⟩ := S_form C s hs
    have hwC : w ∈ C.space := (lab_iff C w).mpr ⟨s, hs, e, hw⟩
    obtain ⟨u, hu, rfl⟩ := hCsurj w hwC
    obtain ⟨s', hs', c, hc⟩ := (lab_iff C u).mp hu
    exact ⟨s', hs', (hkey u hu s' hs' c hc s hs e hw).symm⟩
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · exact hfwd s
    · rintro ⟨s', hs', hs⟩
      obtain ⟨c, -, u, hc⟩ := S_form C s' hs'
      have hu : u ∈ C.space := (lab_iff C u).mpr ⟨s', hs', c, hc⟩
      obtain ⟨t, ht, e, he⟩ := (lab_iff C (toBMat γ *ᵥ u)).mp (hCin u hu)
      have h1 := hkey u hu s' hs' c hc t ht e he
      have hst : s = t := Units.ext (hs.trans h1)
      rw [hst]; exact ht
  · intro w
    obtain ⟨d, hd⟩ := hγ w
    refine ⟨d * sg (symp v (toBMat γ *ᵥ w)), ?_⟩
    calc (pauliOp v * W) * pauliOp w * star (pauliOp v * W)
        = pauliOp v * (W * pauliOp w * star W) * star (pauliOp v) := by
          rw [hstarU]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hd, Matrix.mul_smul, Matrix.smul_mul, Pop_conj, smul_smul]
  · intro ψ hψ
    unfold codespace at hψ ⊢
    rw [Submodule.mem_iInf] at hψ ⊢
    intro t
    obtain ⟨s', hs', ht⟩ := hfwd t t.2
    have h1 := hψ ⟨s', hs'⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply, LinearMap.id_apply,
      sub_eq_zero] at h1 ⊢
    rw [ht, Matrix.mulVec_mulVec]
    calc ((pauliOp v * W) * (s' : Op Q) * star (pauliOp v * W) * (pauliOp v * W)) *ᵥ ψ
        = (pauliOp v * W) *ᵥ ((s' : Op Q) *ᵥ ((star (pauliOp v * W) * (pauliOp v * W)) *ᵥ ψ)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (pauliOp v * W) *ᵥ ψ := by
          rw [hUU, Matrix.one_mulVec]
          exact congrArg _ h1
  · have hpres : ∀ y ∈ sympPerp C.space, toBMat γ *ᵥ y ∈ sympPerp C.space := by
      intro y hy
      rw [mem_sympPerp] at hy ⊢
      intro c hc
      obtain ⟨u, hu, rfl⟩ := hCsurj c hc
      rw [symp_preservedQ]
      exact hy u hu
    have hpres' : ∀ y ∈ sympPerp C.space, toBMat γ⁻¹ *ᵥ y ∈ sympPerp C.space := by
      intro y hy
      rw [mem_sympPerp] at hy ⊢
      intro c hc
      rw [← symp_preservedQ γ, Matrix.mulVec_mulVec, sp_mul_invQ, Matrix.one_mulVec]
      exact hy _ (hCin c hc)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hpres x hx
    · intro hy
      refine Set.mem_smul_set.mpr ⟨toBMat γ⁻¹ *ᵥ y, hpres' y hy, ?_⟩
      rw [AP2.smul_eq_mulVec, Matrix.mulVec_mulVec, sp_mul_invQ, Matrix.one_mulVec]
