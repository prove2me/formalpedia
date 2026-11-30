-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartSections.finrank_chartLatQ_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:55:11.112371+00:00
-- url     : https://prove2.me/submissions/ecb41479-4d9d-4eb2-9dc5-ca2d9c08eb7b

import Mathlib
import Definitions.hex_9c.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefSectionsAsymptotic
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftSectionBound
import Definitions.hex_ea.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFujitaOne
import Definitions.hex_6b.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_Imports
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_a2.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankChartLatQShiftLe
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartSections
namespace GlobalTheory.CompanionTheory.ChartSections
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (b : K → ℤ) (e : K → ℕ) (M : ℕ), (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) → (∀ k, e k ≤ M) →
    FiniteDimensional ℚ (chartLatQ y (b + fun _ => (M : ℤ)) 1) →
    Module.finrank ℚ (chartLatQ y (b + fun k => (e k : ℤ)) 1) ≤
      Module.finrank ℚ (chartLatQ y (b + fun _ => (M : ℤ)) 1) := by
  intro K _ ι _ Ω _ _ y b e M hy he hfd
  choose j hj using hy
  have hu0 : (∏ k, y ⟨k, j k⟩ ^ (M - e k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hj k)
  have hmem : ∀ s ∈ chartLatQ y (b + fun k => (e k : ℤ)) 1,
      s * ∏ k, y ⟨k, j k⟩ ^ (M - e k) ∈ chartLatQ y (b + fun _ => (M : ℤ)) 1 := by
    intro s hs c hc
    have h1 : s * ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * (b + fun k => (e k : ℤ) : K → ℤ) k)) ∈ chartRingQ y c := hs c hc
    have hq : ∀ k, y ⟨k, j k⟩ / y ⟨k, c k⟩ ∈ chartRingQ y c :=
      fun k => Algebra.subset_adjoin ⟨⟨k, j k⟩, rfl⟩
    have h2 : ∏ k, (y ⟨k, j k⟩ / y ⟨k, c k⟩) ^ (M - e k) ∈ chartRingQ y c :=
      prod_mem fun k _ => pow_mem (hq k) _
    have heq : s * (∏ k, y ⟨k, j k⟩ ^ (M - e k)) *
          ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * (b + fun _ => (M : ℤ) : K → ℤ) k)) =
        (s * ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * (b + fun k => (e k : ℤ) : K → ℤ) k))) *
          ∏ k, (y ⟨k, j k⟩ / y ⟨k, c k⟩) ^ (M - e k) := by
      rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      have hck := hc k
      have hek := he k
      have hz : y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * (b + fun _ => (M : ℤ) : K → ℤ) k)) =
          y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * (b + fun k => (e k : ℤ) : K → ℤ) k)) * (y ⟨k, c k⟩ ^ (M - e k))⁻¹ := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hck]
        congr 1
        simp only [Pi.add_apply, Nat.cast_one, one_mul]
        omega
      rw [hz, div_pow, div_eq_mul_inv]
      ring
    show s * (∏ k, y ⟨k, j k⟩ ^ (M - e k)) *
      ∏ k, y ⟨k, c k⟩ ^ (-(((1 : ℕ) : ℤ) * (b + fun _ => (M : ℤ) : K → ℤ) k)) ∈ chartRingQ y c
    rw [heq]
    exact mul_mem h1 h2
  let f : chartLatQ y (b + fun k => (e k : ℤ)) 1 →ₗ[ℚ] chartLatQ y (b + fun _ => (M : ℤ)) 1 :=
    { toFun := fun s => ⟨s.1 * ∏ k, y ⟨k, j k⟩ ^ (M - e k), hmem s.1 s.2⟩
      map_add' := fun s t => Subtype.ext (add_mul _ _ _)
      map_smul' := fun r s => Subtype.ext (smul_mul_assoc _ _ _) }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun s t hst => ?_
  exact Subtype.ext (mul_right_cancel₀ hu0 (congrArg Subtype.val hst))
end GlobalTheory.CompanionTheory.ChartSections
