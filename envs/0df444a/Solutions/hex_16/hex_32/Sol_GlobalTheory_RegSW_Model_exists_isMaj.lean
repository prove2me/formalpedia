-- Prove2me | solution 1 for GlobalTheory.RegSW.Model.exists_isMaj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:35.626623+00:00
-- url     : https://prove2.me/submissions/89ea3116-5f54-4525-a490-54e9eb1cb321

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Theorems.hex_cd.hex_91.Thm_GlobalTheory_AdelicU_Frames_exists_isLatticeFrame_isMajorantFrame
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open MeasureTheory Matrix Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSW GlobalTheory.RegSW.Model
namespace GlobalTheory.RegSW.Model
theorem _root_.solution {D : D7} (V : HSp D) : ∃ a, IsMaj V a :=
  let ⟨a, _, h⟩ := @AdelicU.Frames.exists_isLatticeFrame_isMajorantFrame _ _ _ _ _ _ _ _ _ (AdelicU.isCMExt_host D) _ (isHermND_gram V) _
    (isLattice_frameLat_host V)
  ⟨a, h⟩
end GlobalTheory.RegSW.Model
