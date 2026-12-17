-- Prove2me | solution 1 for DCPSim.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:37:50.441815+00:00
-- url     : https://prove2.me/submissions/a46f379e-0404-469c-a917-83a1a47fdcf6

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP
import Theorems.hex_a7.hex_38.Thm_DCPSim_theorem_A_1
import Theorems.hex_73.hex_91.Thm_DCPSim_corollary_A_1

open DCPSim

namespace P2M_thm6

lemma omega8_prim : IsPrimitiveRoot ω8 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : ω8 = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    unfold ω8
    congr 1
    push_cast
    ring
  rw [e]
  exact h

lemma w8_add (a b : ZMod 8) : w8 (a + b) = w8 a * w8 b := by
  unfold w8
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ omega8_prim.pow_eq_one).symm

lemma norm_ω8 : ‖ω8‖ = 1 := by
  unfold ω8
  have : (Real.pi / 4 * Complex.I : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_w8 (a : ZMod 8) : ‖w8 a‖ = 1 := by
  unfold w8
  rw [norm_pow, norm_ω8, one_pow]

lemma w8_ne_zero (a : ZMod 8) : w8 a ≠ 0 := by
  intro h
  have := norm_w8 a
  rw [h, norm_zero] at this
  exact zero_ne_one this

lemma ω8_pow_four : ω8 ^ 4 = -1 := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t
  decide

lemma w8_four_bitCast (μ : ZMod 2) : w8 (4 * bitCast μ) = (-1 : ℂ) ^ μ.val := by
  rcases zmod2_cases μ with rfl | rfl
  · have h0 : ((4 : ZMod 8) * bitCast (0 : ZMod 2)).val = 0 := by decide
    simp only [w8]
    rw [h0, ZMod.val_zero, pow_zero, pow_zero]
  · have h4 : ((4 : ZMod 8) * bitCast (1 : ZMod 2)).val = 4 := by decide
    simp only [w8]
    rw [h4, ω8_pow_four, show (1 : ZMod 2).val = 1 from rfl, pow_one]

lemma add_self_bits {n : ℕ} (z : Bits n) : z + z = 0 := by
  funext i
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  simpa using h (z i)

lemma Xs_mulVec {n : ℕ} (m : Bits n) (ψ : Bits n → ℂ) (y : Bits n) :
    (Xs m).mulVec ψ y = ψ (y + m) := by
  unfold Xs
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (y + m)]
  · have h : y = y + m + m := by rw [add_assoc, add_self_bits, add_zero]
    rw [if_pos h, one_mul]
  · intro x _ hx
    have h : ¬ y = x + m := by
      intro h
      apply hx
      rw [h, add_assoc, add_self_bits, add_zero]
    rw [if_neg h, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma dot_add {n : ℕ} (z x y : Bits n) : dot z (x + y) = dot z x + dot z y := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_add]

lemma neg_one_pow_inj (a b : ZMod 2) (h : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val) : a = b := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rfl
  · rw [ZMod.val_zero, h1] at h
    norm_num at h
  · rw [ZMod.val_zero, h1] at h
    norm_num at h
  · rfl

lemma bitCast_add_four (u v : ZMod 2) :
    (4 : ZMod 8) * bitCast (u + v) = 4 * bitCast u + 4 * bitCast v := by
  revert u v
  decide

lemma bitCast_mul8 (u v : ZMod 2) : (bitCast (u * v) : ZMod 8) = bitCast u * bitCast v := by
  revert u v
  decide

lemma four_bitCast_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (4 : ZMod 8) * bitCast (∑ i ∈ s, f i) = ∑ i ∈ s, 4 * bitCast (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitCast]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bitCast_add_four, ih]

lemma third_add_four {n : ℕ} (p : Bits n → ZMod 8) (hp : IsThirdOrderPP p) (μ c : ZMod 2)
    (z : Bits n) :
    IsThirdOrderPP (fun y => p y + 4 * bitCast μ * bitCast (dot z y + c)) := by
  obtain ⟨d, a, b, cc, h⟩ := hp
  refine ⟨d + 4 * bitCast μ * bitCast c, fun i => a i + 4 * bitCast μ * bitCast (z i), b, cc, ?_⟩
  intro x
  have h1 : (4 : ZMod 8) * bitCast (dot z x + c) =
      (∑ i, 4 * (bitCast (z i) * bitCast (x i))) + 4 * bitCast c := by
    rw [bitCast_add_four]
    unfold dot
    rw [four_bitCast_sum]
    simp only [bitCast_mul8]
  have key : (4 : ZMod 8) * bitCast μ * bitCast (dot z x + c) =
      4 * bitCast μ * bitCast c + ∑ i, 4 * bitCast μ * bitCast (z i) * bitCast (x i) := by
    rw [show (4 : ZMod 8) * bitCast μ * bitCast (dot z x + c) =
      bitCast μ * (4 * bitCast (dot z x + c)) by ring, h1, mul_add, Finset.mul_sum]
    have e : ∀ i, (bitCast μ : ZMod 8) * (4 * (bitCast (z i) * bitCast (x i))) =
        4 * bitCast μ * bitCast (z i) * bitCast (x i) := fun i => by ring
    simp only [e]
    ring
  simp only [h x, key, add_mul, Finset.sum_add_distrib]
  ring

lemma vnorm_smul {n : ℕ} (a : ℂ) (ψ : Bits n → ℂ) : vnorm (a • ψ) = ‖a‖ * vnorm ψ := by
  unfold vnorm
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma sum_indicator_const {n : ℕ} (T : Set (Bits n)) (r : ℝ) :
    ∑ y, T.indicator (fun _ => r) y = (T.ncard : ℝ) * r := by
  classical
  simp only [Set.indicator_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Set.filter_mem_univ_eq_toFinset, Set.ncard_eq_toFinset_card']

lemma vnorm_ppVec {n : ℕ} (T : Set (Bits n)) (hT : T.Nonempty) (q : Bits n → ZMod 8) :
    vnorm (ppVec T q) = 1 := by
  unfold vnorm ppVec
  have hN : 0 < T.ncard := (Set.ncard_pos (Set.toFinite _)).mpr hT
  have h : ∀ y, ‖T.indicator (fun x => ((Real.sqrt (T.ncard : ℝ))⁻¹ : ℂ) * w8 (q x)) y‖ ^ 2 =
      T.indicator (fun _ => ((T.ncard : ℝ))⁻¹) y := by
    intro y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, norm_mul, norm_w8, mul_one, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
      ring
  simp_rw [h]
  rw [sum_indicator_const, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), Real.sqrt_one]

end P2M_thm6

open P2M_thm6

/-- arXiv:2610.06811v1, Theorem 6, p. 17 (anticommuting Z constraint). Let `ψ` be a 3PP state with
`Z(z)ψ = (−1)^c ψ`. Then any measurement of `X(m)` anticommuting with `Z(z)` is a compatible case
(1). -/
theorem solution {n : ℕ} (ψ : Bits n → ℂ) (h3 : Is3PP ψ) (z : Bits n) (c : ZMod 2)
    (hstab : (Zs z).mulVec ψ = ((-1 : ℂ) ^ c.val) • ψ) (m : Bits n)
    (hanti : Xs m * Zs z = -(Zs z * Xs m)) :
    MeasCompatible (Xs m) ψ ∧ XCase1 ψ m := by
  obtain ⟨S, q, hne, hq, θ, hψ⟩ := h3
  -- the amplitudes of `ψ`
  set N : ℕ := (S : Set (Bits n)).ncard with hN
  have hNpos : 0 < N := (Set.ncard_pos (Set.toFinite _)).mpr hne
  set K : ℂ := Complex.exp (θ * Complex.I) * ((Real.sqrt (N : ℝ))⁻¹ : ℂ) with hK
  have hsqN : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
  have hK0 : K ≠ 0 := by
    apply mul_ne_zero (Complex.exp_ne_zero _)
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqN.ne')
  have hin : ∀ y ∈ S, ψ y = K * w8 (q y) := by
    intro y hy
    rw [hψ, Pi.smul_apply, smul_eq_mul, ppVec,
      Set.indicator_of_mem (show y ∈ (S : Set (Bits n)) from hy), hK, mul_assoc]
  have hout : ∀ y, y ∉ S → ψ y = 0 := by
    intro y hy
    rw [hψ, Pi.smul_apply, smul_eq_mul, ppVec,
      Set.indicator_of_notMem (show y ∉ (S : Set (Bits n)) from hy), mul_zero]
  -- the stabilizer `Z(z)` forces `⟨z, y⟩ = c` on `S`
  have hdotS : ∀ y ∈ S, dot z y = c := by
    intro y hy
    have h1 := congrFun hstab y
    rw [Zs, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
    have hy0 : ψ y ≠ 0 := by
      rw [hin y hy]
      exact mul_ne_zero hK0 (w8_ne_zero _)
    exact neg_one_pow_inj _ _ (mul_right_cancel₀ hy0 h1)
  -- anticommutation forces `⟨z, m⟩ = 1`
  have hdotm : dot z m = 1 := by
    have h1 := congrFun (congrFun hanti m) 0
    simp only [Zs, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply] at h1
    have hX : Xs m m 0 = 1 := by simp [Xs]
    have hd0 : dot z 0 = 0 := by simp [dot]
    rw [hX, hd0] at h1
    apply neg_one_pow_inj
    have h2 : (-1 : ℂ) ^ (dot z m).val = -1 := by
      simp only [ZMod.val_zero, pow_zero, mul_one] at h1
      linear_combination h1
    rw [h2, show (1 : ZMod 2).val = 1 from rfl, pow_one]
  obtain ⟨x₀, hx₀⟩ := hne
  have hdir : ∀ v ∈ S.direction, dot z v = 0 := by
    intro v hv
    have h1 : v +ᵥ x₀ ∈ S := AffineSubspace.vadd_mem_of_mem_direction hv hx₀
    rw [vadd_eq_add] at h1
    have h2 := hdotS _ h1
    rw [dot_add, hdotS x₀ hx₀] at h2
    linear_combination h2
  have hm : m ∉ S.direction := by
    intro h
    have h2 := hdir m h
    rw [hdotm] at h2
    exact one_ne_zero h2
  refine ⟨?_, ⟨S, q, ⟨⟨x₀, hx₀⟩, hq, θ, hψ⟩, hm⟩⟩
  -- compatibility: the post-measurement states are 3PP states
  intro μ _
  -- the affine subspace `S ∪ (S ⊕ m)`
  set W : Submodule (ZMod 2) (Bits n) := S.direction ⊔ Submodule.span (ZMod 2) {m} with hW
  set S' : AffineSubspace (ZMod 2) (Bits n) := AffineSubspace.mk' x₀ W with hS'
  have hS'mem : ∀ y, y ∈ S' ↔ (y ∈ S ∨ y + m ∈ S) := by
    intro y
    rw [hS', AffineSubspace.mem_mk', vsub_eq_sub]
    constructor
    · intro h
      obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.mp h
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rcases zmod2_cases a with rfl | rfl
      · left
        have e : y -ᵥ x₀ = v := by
          rw [vsub_eq_sub, ← hvw, zero_smul, add_zero]
        rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, e]
        exact hv
      · right
        have e : y + m -ᵥ x₀ = v := by
          rw [vsub_eq_sub]
          have h2 : y - x₀ = v + m := by rw [← hvw, one_smul]
          calc y + m - x₀ = (y - x₀) + m := by abel
            _ = v + m + m := by rw [h2]
            _ = v := by rw [add_assoc, add_self_bits, add_zero]
        rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hx₀, e]
        exact hv
    · rintro (h | h)
      · apply Submodule.mem_sup_left
        rw [← vsub_eq_sub]
        exact (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ y).mpr h
      · have h1 : y + m -ᵥ x₀ ∈ S.direction :=
          (AffineSubspace.vsub_right_mem_direction_iff_mem hx₀ _).mpr h
        have e : y - x₀ = (y + m -ᵥ x₀) + m := by
          rw [vsub_eq_sub]
          calc y - x₀ = y - x₀ + (m + m) := by rw [add_self_bits, add_zero]
            _ = (y + m - x₀) + m := by abel
        rw [e]
        exact Submodule.add_mem_sup h1 (Submodule.mem_span_singleton_self m)
  have hS'ne : (S' : Set (Bits n)).Nonempty := ⟨x₀, (hS'mem x₀).mpr (Or.inl hx₀)⟩
  -- the new phase polynomial
  set ℓ : Bits n → ZMod 2 := fun y => dot z y + c with hℓ
  set q' : Bits n → ZMod 8 := fun y => q (y + ℓ y • m) + 4 * bitCast μ * bitCast (ℓ y) with hq'
  have hq'3 : IsThirdOrderPP q' := by
    set A : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.vecMulVec m z with hA
    have hAy : ∀ y : Bits n, A.mulVec y + c • m = y + ℓ y • m := by
      intro y
      rw [hA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hℓ]
      simp only
      rw [add_smul, add_assoc]
      rfl
    have hq3 : IsPhasePolyK 3 q := ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 q).mpr hq
    have hcomp := corollary_A_1 3 (by norm_num) q hq3 A (c • m)
    have hcomp' : IsThirdOrderPP (fun y : Bits n => q (A.mulVec y + c • m)) :=
      ((theorem_A_1 (n := n) 3 (by norm_num)).2.2 _).mp hcomp
    have hpull : IsThirdOrderPP (fun y => q (y + ℓ y • m)) := by
      have e : (fun y : Bits n => q (A.mulVec y + c • m)) = (fun y => q (y + ℓ y • m)) := by
        funext y
        rw [hAy]
      rwa [e] at hcomp'
    exact third_add_four _ hpull μ c z
  -- the unnormalized post-measurement vector
  set φ : Bits n → ℂ := (pauliProj (Xs m) μ).mulVec ψ with hφdef
  have hφ : ∀ y, φ y = (1 / 2 : ℂ) * (ψ y + (-1 : ℂ) ^ μ.val * ψ (y + m)) := by
    intro y
    rw [hφdef, pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [Xs_mulVec]
  set N' : ℕ := (S' : Set (Bits n)).ncard with hN'
  have hN'pos : 0 < N' := (Set.ncard_pos (Set.toFinite _)).mpr hS'ne
  have hsqN' : (0 : ℝ) < Real.sqrt (N' : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN'pos)
  set T : Bits n → ℂ := Complex.exp (θ * Complex.I) • ppVec (S' : Set (Bits n)) q' with hT
  set lam : ℝ := (1 / 2) * (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (N' : ℝ) with hlam
  have hlam_pos : 0 < lam := by
    rw [hlam]
    have := inv_pos.mpr hsqN
    positivity
  have hcN : ((Real.sqrt (N : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqN.ne'
  have hcN' : ((Real.sqrt (N' : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqN'.ne'
  have hφT : φ = (lam : ℂ) • T := by
    funext y
    rw [hφ y, hT, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ppVec]
    by_cases hy : y ∈ S
    · have hym : y + m ∉ S := by
        intro h
        apply hm
        have := AffineSubspace.vsub_mem_direction h hy
        rwa [vsub_eq_sub, add_sub_cancel_left] at this
      have hyS' : y ∈ (S' : Set (Bits n)) := (hS'mem y).mpr (Or.inl hy)
      rw [Set.indicator_of_mem hyS', hin y hy, hout _ hym]
      have hℓy : ℓ y = 0 := by
        rw [hℓ]
        simp only
        rw [hdotS y hy, zmod2_add_self]
      have hq'y : q' y = q y := by
        rw [hq']
        simp only
        rw [hℓy, zero_smul, add_zero, show (bitCast (0 : ZMod 2) : ZMod 8) = 0 by decide,
          mul_zero, add_zero]
      rw [hq'y, hlam, hK, ← hN', mul_zero, add_zero]
      push_cast
      field_simp
    · by_cases hym : y + m ∈ S
      · have hyS' : y ∈ (S' : Set (Bits n)) := (hS'mem y).mpr (Or.inr hym)
        rw [Set.indicator_of_mem hyS', hin _ hym, hout y hy]
        have hℓy : ℓ y = 1 := by
          rw [hℓ]
          simp only
          have h1 := hdotS _ hym
          rw [dot_add, hdotm] at h1
          rw [← h1]
          have : dot z y + (dot z y + 1) = (dot z y + dot z y) + 1 := by ring
          rw [this, zmod2_add_self, zero_add]
        have hq'y : q' y = q (y + m) + 4 * bitCast μ := by
          rw [hq']
          simp only
          rw [hℓy, one_smul, show (bitCast (1 : ZMod 2) : ZMod 8) = 1 by decide, mul_one]
        rw [hq'y, w8_add, w8_four_bitCast, hlam, hK, ← hN', zero_add]
        push_cast
        field_simp
      · have hyS' : y ∉ (S' : Set (Bits n)) := by
          intro h
          rcases (hS'mem y).mp h with h | h
          · exact hy h
          · exact hym h
        rw [Set.indicator_of_notMem hyS', hout y hy, hout _ hym]
        ring
  have hTnorm : vnorm T = 1 := by
    rw [hT, vnorm_smul, Complex.norm_exp_ofReal_mul_I, vnorm_ppVec _ hS'ne, one_mul]
  refine ⟨S', q', hS'ne, hq'3, θ, ?_⟩
  show DCPSim.normalize φ = T
  rw [DCPSim.normalize, hφT, vnorm_smul, hTnorm, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hlam_pos.le, smul_smul]
  rw [show ((lam : ℂ))⁻¹ * (lam : ℂ) = 1 from inv_mul_cancel₀ (by exact_mod_cast hlam_pos.ne'),
    one_smul]
