-- Prove2me | solution 1 for GlobalTheory.WachRoots.matrices_of_lines
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:55.917414+00:00
-- url     : https://prove2.me/submissions/10db77f4-c5da-443e-a48a-8875650b3582

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_46.hex_d5.Thm_GlobalTheory_SenLines_Coords_coeff_eq_of_apply
import Theorems.hex_e0.hex_8d.Thm_GlobalTheory_SenLines_Coords_lines_injective
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_SenLines_Coords_lines_sum
import Theorems.hex_94.hex_35.Thm_GlobalTheory_SenLines_Coords_serAct_lines
import Theorems.hex_17.hex_a3.Thm_GlobalTheory_SenLines_Coords_zc_nat
import Theorems.hex_db.hex_90.Thm_GlobalTheory_SenLines_serAct_one
import Theorems.hex_ea.hex_1f.Thm_GlobalTheory_WachRoots_lines_zero_eq
import Theorems.hex_eb.hex_e3.Thm_GlobalTheory_WachRoots_rescale_C_X_pow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
theorem solution {A N : Type} [CommRing A] [AddCommGroup N] [Module A N] (lev : A →+* F⟦X⟧)
    (L : N →+ (ℤ → M)) {n : ℕ} (b : Module.Basis (Fin n) A N) (U : Fin n → ℤ) (hU : ∀ a, 0 ≤ U a) (d : Fin n → M)
    (hd : LinearIndependent F d) (hL : ∀ a x, L (a • x) = serAct (lev a) (L x)) (hS : SpanIsLines L U d F)
    (φ : N → N) (hφ : ∀ y, ∃ a : Fin n → A, φ y = ∑ k, a k • φ (b k))
    (hS' : SpanIsLines (fun y => L (φ y)) (fun _ => 0) d F)
    (P Γ : Mx A n n) (hP : ∀ k, φ (b k) = ∑ m, P m k • b m) (χ : F) (hχ : χ ≠ 0)
    (hΓ : ∀ k (j : ℤ), L (∑ m, Γ m k • b m) j = χ ^ j • L (b k) j) :
    ∃ G H : (Mx F⟦X⟧ n n)ˣ,
      P.map lev = (G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) * (H : Mx F⟦X⟧ n n) ∧
      Γ.map lev * ((G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat)).map (rescale χ) =
        (G : Mx F⟦X⟧ n n) * Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) := by
  classical
  set T : Mx F⟦X⟧ n n := Matrix.diagonal (fun a => (X : F⟦X⟧) ^ (U a).toNat) with hT
  have hex : ∀ x : N, ∃ c : Fin n → F⟦X⟧, L x = lines U d c := fun x =>
    (hS (L x)).mp ⟨1, fun _ => x, fun _ => 1, by simp [serAct_one]⟩
  choose e he using hex
  have hinj := lines_injective U hd
  let E : Mx F⟦X⟧ n n := Matrix.of fun j k => e (b k) j
  have hE : ∀ a : Fin n → A, e (∑ m, a m • b m) = E.mulVec fun m => lev (a m) := fun a => by
    apply hinj
    rw [← he, map_sum]
    simp only [hL, he, serAct_lines]
    rw [← lines_sum]
    congr 1
    funext j
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hEu : IsUnit E := by
    refine Matrix.mulVec_surjective_iff_isUnit.1 fun c => ?_
    obtain ⟨s, x, f, h⟩ := (hS (lines U d c)).mpr ⟨c, rfl⟩
    refine ⟨∑ j, f j • fun m => lev (b.repr (x j) m), hinj ?_⟩
    rw [h, Matrix.mulVec_sum, lines_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, ← hE, b.sum_repr, ← serAct_lines, ← he]
  have hφe : ∀ a : Fin n → A, e (∑ k, a k • φ (b k)) = (E * P.map lev).mulVec fun m => lev (a m) := fun a => by
    have : ∑ k, a k • φ (b k) = ∑ m, (P.mulVec a m) • b m := by
      simp only [hP, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [this, hE, ← Matrix.mulVec_mulVec]
    congr 1
    funext m
    exact RingHom.map_mulVec lev P a m
  have h1 : ∀ k, ∃ c, (E * P.map lev).mulVec (Pi.single k 1) = T.mulVec c := fun k => by
    obtain ⟨c, hc⟩ := (hS' (L (φ (b k)))).mp ⟨1, fun _ => b k, fun _ => 1, by simp [serAct_one]⟩
    refine ⟨c, hinj ?_⟩
    have h2 := hφe (Pi.single k 1)
    rw [show (∑ m, (Pi.single k 1 : Fin n → A) m • φ (b m)) = φ (b k) by simp [Pi.single_apply],
      show (fun m => lev ((Pi.single k 1 : Fin n → A) m)) = Pi.single k 1 by
        funext m; simp [Pi.single_apply, apply_ite lev]] at h2
    rw [← h2, ← he, hc, ← lines_zero_eq U hU]
    rfl
  have h2 : ∀ k, ∃ c, T.mulVec (Pi.single k 1) = (E * P.map lev).mulVec c := fun k => by
    obtain ⟨s, x, f, h⟩ := (hS' (lines (fun _ => 0) d (Pi.single k 1))).mpr ⟨_, rfl⟩
    choose a ha using hφ
    refine ⟨∑ j, f j • fun m => lev (a (x j) m), hinj ?_⟩
    rw [← lines_zero_eq U hU, h, Matrix.mulVec_sum, lines_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, ← hφe, ← ha, ← serAct_lines, ← he]
  choose c1 hc1 using h1
  choose c2 hc2 using h2
  have e1 : E * P.map lev = T * Matrix.of fun j k => c1 k j := by
    ext1 j k
    have := congrFun (hc1 k) j
    rw [Matrix.mulVec_single_one] at this
    exact this
  have e2 : T = (E * P.map lev) * Matrix.of fun j k => c2 k j := by
    ext1 j k
    have := congrFun (hc2 k) j
    rw [Matrix.mulVec_single_one] at this
    exact this
  have hH : (Matrix.of fun j k => c1 k j : Mx F⟦X⟧ n n) * (Matrix.of fun j k => c2 k j) = 1 := by
    rw [e1, mul_assoc] at e2
    ext1 j k
    have := congrFun (congrFun e2 j) k
    rw [hT, Matrix.diagonal_mul, ← mul_one (Matrix.diagonal _), Matrix.diagonal_mul] at this
    exact (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this).symm
  have hHu : IsUnit (Matrix.of fun j k => c1 k j : Mx F⟦X⟧ n n) := IsUnit.of_mul_eq_one _ hH
  have e3 : E * Γ.map lev = Matrix.diagonal (fun j => C (χ ^ (-U j))) * E.map (rescale χ) := by
    ext1 j k
    have h3 : (E * Γ.map lev) j k = e (∑ m, Γ m k • b m) j := by rw [hE]; rfl
    rw [h3, Matrix.diagonal_mul]
    ext m
    have := coeff_eq_of_apply U hd (e (∑ m, Γ m k • b m)) (e (b k)) (χ ^ ((m : ℤ) - U j)) (m - U j)
      (by rw [← he, ← he, hΓ]) j
    rw [sub_add_cancel, zc_nat, zc_nat] at this
    rw [this, coeff_C_mul, Matrix.map_apply, coeff_rescale, sub_eq_add_neg, zpow_add₀ hχ, zpow_natCast]
    simp only [E, Matrix.of_apply]
    ring
  obtain ⟨G, hG⟩ := hEu
  refine ⟨G⁻¹, hHu.unit, ?_, ?_⟩
  · rw [IsUnit.unit_spec, mul_assoc, ← e1, ← hG, Units.inv_mul_cancel_left]
  · rw [eq_comm, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, hG, e3, mul_assoc, ← Matrix.map_mul, ← hG,
      Units.mul_inv_cancel_left, hT, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [rescale_C_X_pow, ← mul_assoc, ← map_mul, ← zpow_natCast, Int.toNat_of_nonneg (hU j), ← zpow_add₀ hχ]
    simp
