-- Prove2me | solution 2 for GlobalTheory.T.exists_pointKernel_realised_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:22:46.103687+00:00
-- url     : https://prove2.me/submissions/2e4d9d5d-e25f-454f-9b3d-28e3dcf5b939

import Mathlib
import Definitions.hex_5f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPointKernelRealisedModels
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_b5.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPointKernelRealisedModelsStatement
import Theorems.hex_4c.hex_54.Thm_GlobalTheory_LvT_Built_KerExt_exists_kerPt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word) (B : Built.Dat D u) (i : ℕ) (sp : Split (B.J.A i) B.J.T) (sp' : Split (B.J.A (i + 1)) B.J.T) (M : PtModel B.ch i) (M' : PtModel B.ch (i + 1)) (R : B.Real i sp M) (R' : B.Real (i + 1) sp' M') (k : B.Ker i) , Built.Dat.KerEq k → ∃ K : KerPt M M', K.TgtEq ∧ Built.Dat.KerIs R R' K k := by
  first | exact @GlobalTheory.LvT.Built.KerExt.exists_kerPt | exact GlobalTheory.LvT.Built.KerExt.exists_kerPt | (intros; apply GlobalTheory.LvT.Built.KerExt.exists_kerPt <;> assumption)
end _root_.GlobalTheory.T
