-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.entN_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:32:06.513839+00:00
-- url     : https://prove2.me/submissions/c68fdcc1-7036-4393-89eb-8548e91fe109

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
theorem _root_.solution (a c i : ℕ) {n : ℕ} (M : Mt g n) {u v : ℕ} (hu : u < n) (hv : v < n) :
    entN (cj a c i M) u v = entN M (sigI a c i u) (sigI a c i v) :=
  entN_fun (fun u v => entN M (sigI a c i u) (sigI a c i v)) hu hv
end GlobalTheory.GLm.Cell
