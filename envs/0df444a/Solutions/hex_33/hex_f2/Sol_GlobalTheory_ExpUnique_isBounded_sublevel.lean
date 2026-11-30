-- Prove2me | solution 1 for GlobalTheory.ExpUnique.isBounded_sublevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:44:45.068249+00:00
-- url     : https://prove2.me/submissions/e0daca6c-1c5d-477f-a098-4f5b9b4abf35

import Mathlib
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueRealLinearOfEventuallyAddModDiscrete
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_15.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitOnInjectiveOfCommRing
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
import Definitions.hex_1c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExpEqOfPeriodsOfMarking
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open Filter Topology Set
open GlobalTheory GlobalTheory.ExpUnique
namespace GlobalTheory.ExpUnique
theorem _root_.solution {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {q : V → ℝ} (hq : Continuous q) (h2 : ∀ (r : ℝ) z, q (r • z) = r ^ 2 * q z) (hp : ∀ z, z ≠ 0 → 0 < q z)
    (c : ℝ) : Bornology.IsBounded {z | q z ≤ c} := by
  have := FiniteDimensional.proper_real V
  obtain ⟨m, hm, hle⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le' hq.continuousOn (a := 0) fun z hz =>
    hp z (by rintro rfl; simp at hz)
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := max 1 (c / m))).subset fun z (hz : q z ≤ c) => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  rw [not_le, max_lt_iff, div_lt_iff₀ hm] at hlt
  have h0 : ‖z‖ ≠ 0 := by linarith [hlt.1]
  have h1 := hle (‖z‖⁻¹ • z) (by simp [norm_smul, h0])
  have h3 : q z = ‖z‖ ^ 2 * q (‖z‖⁻¹ • z) := by rw [← h2, smul_inv_smul₀ h0]
  have h4 : ‖z‖ ^ 2 * m ≤ c := (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans (h3 ▸ hz)
  nlinarith [mul_pos hm (sub_pos.2 hlt.1)]
end GlobalTheory.ExpUnique
