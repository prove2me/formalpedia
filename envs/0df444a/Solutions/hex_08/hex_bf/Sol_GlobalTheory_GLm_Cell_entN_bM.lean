-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.entN_bM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:31:07.21874+00:00
-- url     : https://prove2.me/submissions/bb06f332-eb6f-4669-93b8-b8833ad7cad9

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_bb.hex_4f.Thm_GlobalTheory_GLm_Cell_entN_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
theorem _root_.solution {p q r s : ℕ} (z : Mt g (p + q)) (z' : Mt g (r + s)) (t : Mt g (p + r)) (t' : Mt g (q + s))
    (E : Fin p → Fin s → ZMod g) {u v : ℕ} (hu : u < p + q + (r + s)) (hv : v < p + q + (r + s)) :
    entN (bM p q r s z z' t t' E) u v = bld p q r (entN z) (entN z') (entN t) (entN t') (entR E) u v :=
  entN_fun _ hu hv
end GlobalTheory.GLm.Cell
