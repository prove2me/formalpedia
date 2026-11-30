-- Prove2me | solution 1 for P2M_GlobalTheory_Amp_StabHaar_pEl_mul__d9d7ef994c31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:39:30.395743+00:00
-- url     : https://prove2.me/submissions/2d5d5268-e18a-4a55-90a0-aced513e68ba

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_6b.hex_a5.Thm_GlobalTheory_Amp_StabHaar_hm_apply
import Theorems.hex_13.hex_48.Thm_GlobalTheory_Amp_Rad_pEl_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (y y' : Amb k r) :
    pEl k r y.1 y.2 * pEl k r y'.1 y'.2 = pEl k r (y.1 + y'.1) (y.2 + y'.2 + hm y.1 y'.1) := by
  refine (Rad.pEl_mul _ _ _ _).trans ?_
  congr 2
  ext a b
  exact (hm_apply _ _ a b).symm
end GlobalTheory.Amp.StabHaar
