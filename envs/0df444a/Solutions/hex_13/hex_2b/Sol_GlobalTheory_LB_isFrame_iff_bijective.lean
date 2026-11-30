-- Prove2me | solution 1 for GlobalTheory.LB.isFrame_iff_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:11.197354+00:00
-- url     : https://prove2.me/submissions/f9757b89-7ee2-45cd-8f93-afaceb4ad91c

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_fd.hex_fe.Thm_GlobalTheory_LB_isFrame_of_bijective
import Theorems.hex_7c.hex_2b.Thm_GlobalTheory_QCoh_res_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {F : X.Modules} {U : X.Opens} {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution [F.IsQuasicoherent] (hU : IsAffineOpen U) (e : Γ(F, U)) :
    IsFrame e ↔ Function.Bijective fun a : Γ(X, U) => a • e := by
  refine ⟨fun h => ?_, isFrame_of_bijective hU⟩
  have := h U le_rfl
  rwa [QCoh.res_self] at this
end GlobalTheory.LB
