-- Prove2me | solution 1 for GlobalTheory.DSSU.Triv.classS_one_classU_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:52:37.802328+00:00
-- url     : https://prove2.me/submissions/5e109e44-b095-4a9b-8bc4-ffce4f6693a2

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_7e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationRankOne
import Theorems.hex_73.hex_2e.Thm_GlobalTheory_DSSU_Triv_classS_one
import Theorems.hex_07.hex_08.Thm_GlobalTheory_DSSU_Triv_classU_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DSSU GlobalTheory.DSSU.Triv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.DSSU.Triv
theorem _root_.solution : (∀ ε : Fin 1 → Bool, ClassS ε) ∧ ClassU 0 :=
  ⟨classS_one, classU_zero⟩
end GlobalTheory.DSSU.Triv
