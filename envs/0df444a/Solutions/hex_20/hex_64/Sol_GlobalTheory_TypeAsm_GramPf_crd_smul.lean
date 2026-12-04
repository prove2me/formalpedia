-- Prove2me | solution 1 for GlobalTheory.TypeAsm.GramPf.crd_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:49.590704+00:00
-- url     : https://prove2.me/submissions/9cd83aec-761d-42cc-9c5a-a365ec51230c

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_f8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopTermLem
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof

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
theorem _root_.solution (c : D.host.E) (x : (VS D).V) : X.crd (c • x) = X.ιE.symm c • X.crd x := by
  conv_lhs => rw [← X.ιE.apply_symm_apply c, ← Formalism.L2.SG.Pf.toV_crd X x, ← Formalism.L2.SG.Pf.toV_smul,
    Formalism.L2.SG.Pf.crd_toV]
end GlobalTheory.TypeAsm.GramPf
