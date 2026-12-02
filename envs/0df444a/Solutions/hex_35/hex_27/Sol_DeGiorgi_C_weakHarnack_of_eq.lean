-- Prove2me | solution 1 for DeGiorgi.C_weakHarnack_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:49:04.898193+00:00
-- url     : https://prove2.me/submissions/2c49899a-2021-4e93-90e2-37a4765ad2c0

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates

set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution (hd : 2 < (d : ℝ)) :
    C_weakHarnack_of d = C_weakHarnack d hd :=
  dif_pos hd
end DeGiorgi
