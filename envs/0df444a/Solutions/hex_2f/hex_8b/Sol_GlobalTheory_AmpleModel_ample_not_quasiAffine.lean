-- Prove2me | solution 1 for GlobalTheory.AmpleModel.ample_not_quasiAffine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:16:30.376745+00:00
-- url     : https://prove2.me/submissions/9e30a071-cf74-47af-8274-e87e6783632c

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Theorems.hex_3b.hex_45.Thm_GlobalTheory_AmpleModel_not_isAmpleLB_triv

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
theorem _root_.solution : IsAmpleLB (O1 K 1) ∧ ¬ (PSpace K 1).IsQuasiAffine :=
  ⟨isAmple_projective_O_one K 1, fun h => (not_isAmpleLB_triv K).2 (isAmpleLB_triv_iff.2 h)⟩
end GlobalTheory.AmpleModel
