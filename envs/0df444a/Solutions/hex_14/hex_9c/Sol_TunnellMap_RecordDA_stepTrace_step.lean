-- Prove2me | solution 1 for TunnellMap.RecordDA.stepTrace_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:23.563991+00:00
-- url     : https://prove2.me/submissions/89c2d339-0208-4f38-ac5a-0e5f88cc80b1

import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Theorems.hex_bc.hex_1a.Thm_TunnellMap_RecordDA_stepTrace_stepK
import Theorems.hex_34.hex_c5.Thm_TunnellMap_RecordDA_stepK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (frames : FrameFamily n) {E : DARun n}
    (hgen : GenStarted E) :
    (stepTrace frames E).map Prod.snd = step frames E := by
  rw [stepTrace_stepK, stepK_eq hn frames hgen]
end TunnellMap.RecordDA
