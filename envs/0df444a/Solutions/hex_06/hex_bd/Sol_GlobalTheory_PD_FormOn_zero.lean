-- Prove2me | solution 1 for GlobalTheory.PD.FormOn.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:12:05.286901+00:00
-- url     : https://prove2.me/submissions/965f8b21-f672-4793-abaf-6fdcf001818c

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormOneAddMulSmul
import Definitions.hex_5d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarAdditiveComplexLinearOne
import Definitions.hex_93.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIsFormDelDbarSmooth
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_75.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExactFormsLeClosedForms
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Theorems.hex_a9.hex_a6.Thm_GlobalTheory_CxForm_HolAtlas_isForm_algebra
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory.CechDR GlobalTheory.CxForm GlobalTheory.CxPts
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ContDiff
open GlobalTheory GlobalTheory.PD
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
namespace GlobalTheory.PD
namespace FormOn
theorem _root_.solution (S : Set M) : FormOn A S 0 := by
  have h := (HolAtlas.isForm_algebra M n A).1
  have h0 := ((HolAtlas.isForm_algebra M n A).2 0 1 1 h h).2.2
  rw [zero_smul] at h0
  exact FormOn.of_isForm A h0 S
end FormOn
end GlobalTheory.PD
