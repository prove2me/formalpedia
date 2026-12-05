-- Prove2me | solution 1 for GlobalTheory.TypeAsm.GramPf.rv_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:07:26.230648+00:00
-- url     : https://prove2.me/submissions/f0b70c56-9b61-4268-9248-fb7922791507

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
theorem solution (v : InfinitePlace X.B.I.F) (a b : Fin X.B.I.n → X.B.I.E) :
    rv X.B.I v (a + b) = rv X.B.I v a + rv X.B.I v b := by
  unfold rv
  rw [← Matrix.mulVec_add]
  congr 1
  ext i
  simp
