-- Prove2me | solution 1 for GlobalTheory.AmpleModel.not_isAmpleLB_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:45:45.558836+00:00
-- url     : https://prove2.me/submissions/9b511964-165f-4d15-bf33-8628c7cfc803

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Theorems.hex_99.hex_4c.Thm_GlobalTheory_AmpleModel_isField_global
import Theorems.hex_0c.hex_af.Thm_GlobalTheory_AmpleModel_coord_ne_bot
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_AmpleModel_coord_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LBGerm GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
variable (K : Type) [Field K] (N : ℕ)
namespace GlobalTheory.AmpleModel
theorem _root_.solution : IsGenerated (LB.triv (PSpace K 1)) ∧ ¬ IsAmpleLB (LB.triv (PSpace K 1)) := by
  refine ⟨isGenerated_triv _, fun h => ?_⟩
  have hq := isAmpleLB_triv_iff.1 h
  obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 (coord_ne_bot K)
  obtain ⟨_, ⟨r, -, rfl⟩, hxr, hle⟩ := Opens.isBasis_iff_nbhd.1 (Scheme.IsQuasiAffine.isBasis_basicOpen (PSpace K 1)) hx
  have hr : r ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hxr
    exact hxr
  obtain ⟨d, hd⟩ := (isField_global K 1).mul_inv_cancel hr
  rw [(PSpace K 1).basicOpen_of_isUnit (IsUnit.of_mul_eq_one d hd)] at hle
  exact coord_ne_top K (top_le_iff.1 hle)
end GlobalTheory.AmpleModel
