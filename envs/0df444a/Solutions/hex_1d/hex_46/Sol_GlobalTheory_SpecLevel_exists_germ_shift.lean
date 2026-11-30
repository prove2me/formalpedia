-- Prove2me | solution 1 for GlobalTheory.SpecLevel.exists_germ_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:22:50.240125+00:00
-- url     : https://prove2.me/submissions/d5a74283-105c-4167-986c-80200c628ee4

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFormalConvergence
import Definitions.hex_05.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LePreimageOfUnit
import Definitions.hex_24.hex_45.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibresStatement
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Definitions.hex_46.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfRationalPoints
import Theorems.hex_f8.hex_e2.Thm_GlobalTheory_AnArc_FSumShift_eq
import Theorems.hex_f4.hex_d9.Thm_GlobalTheory_AnArc_Sum_add_Pw_div
import Theorems.hex_f4.hex_04.Thm_GlobalTheory_AnArc_coeff_FSumShift
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_AnArc_e_mul_intCast
import Theorems.hex_35.hex_4a.Thm_GlobalTheory_AnArc_shift_mem_Theta
import Theorems.hex_08.hex_7a.Thm_GlobalTheory_ArcPts_exists_formal_convergence
import Theorems.hex_08.hex_55.Thm_GlobalTheory_Conv_ev_single
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.SpecLevel
namespace GlobalTheory.SpecLevel
theorem _root_.solution {O : Type} [CommRing O] [StarRing O] (A : AnArc O) (Γ : Germs) (k : ℕ) [NeZero k] :
    ∃ T₀ : ℝ, ∀ w : ℂ, T₀ < w.im → ∀ la : A.La, (∀ α, (k : ℤ) ∣ A.be la.y α) → ∀ α, ∀ th ∈ A.Theta k α, ∀ z,
      ∃ F : Γ.R w, IsFShift A k α th la z F ∧ Γ.ev w F = A.Sum k α th w (z + (k : ℂ)⁻¹ • A.Pw w la) := by
  obtain ⟨T₀, h₀⟩ := exists_formal_convergence O A
  refine ⟨T₀, fun w hw la hla α th hth z => ?_⟩
  have hk : (k : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨hm, hev⟩ := ((h₀ T₀ le_rfl k).1 _ _ (A.shift_mem_Theta hth la)).1 z
  refine ⟨Subalgebra.inclusion (Γ.le T₀ w hw)
    (⟨_, Conv.single_mem_halfRing T₀ (A.be la.y α / k) (Complex.exp (A.lin la z))⟩ * ⟨_, hm⟩),
    ⟨⟨NeZero.ne k, hla α⟩, fun n => ?_⟩, ?_⟩
  · rw [Subalgebra.coe_inclusion, MulMemClass.coe_mul,
      ← A.FSumShift_eq k la (Int.mul_ediv_cancel' (hla α)).symm, AnArc.coeff_FSumShift]
    refine (finsum_cond_eq_sum_of_cond_iff _ fun {m} _ => ?_).symm
    rw [AnArc.mem_level, eq_sub_iff_add_eq]
  · rw [Γ.ev_eq T₀ w hw, map_mul, hev w hw, Conv.ev_single hw, ← AnArc.e_mul_intCast]
    obtain ⟨m, hm⟩ := hla α
    rw [A.Sum_add_Pw_div, hm, Int.mul_ediv_cancel_left _ (NeZero.ne (k : ℤ))]
    congr 3
    push_cast
    field_simp
end GlobalTheory.SpecLevel
