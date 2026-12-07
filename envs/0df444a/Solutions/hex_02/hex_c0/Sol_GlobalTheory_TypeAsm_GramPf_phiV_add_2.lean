-- Prove2me | solution 2 for GlobalTheory.TypeAsm.GramPf.phiV_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:10.247801+00:00
-- url     : https://prove2.me/submissions/b5606d99-2d40-4d44-b31a-1401ee6d0373

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Theorems.hex_28.hex_56.Thm_GlobalTheory_TypeAsm_GramPf_crd_add
import Theorems.hex_06.hex_9b.Thm_GlobalTheory_TypeAsm_GramPf_rv_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.GramPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}
namespace GlobalTheory.TypeAsm.GramPf
theorem _root_.solution (C : Choice X 1) (τ : D.what₂.Tau) (x y : (VS D).V) :
    GlobalTheory.TypeAsm.phiV C τ (x + y) = GlobalTheory.TypeAsm.phiV C τ x + GlobalTheory.TypeAsm.phiV C τ y := by
  unfold GlobalTheory.TypeAsm.phiV
  rw [crd_add, rv_add, Matrix.mulVec_add]
end GlobalTheory.TypeAsm.GramPf
