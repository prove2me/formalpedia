-- Prove2me | solution 1 for OrientedLatticeShift.borel_number
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T05:29:58.911483+00:00
-- url     : https://prove2.me/submissions/79829eaf-7881-42ca-8a62-cedebf05c195

import Definitions.hex_3e.hex_e7.Def_OrientedLatticeShift
import Theorems.hex_2d.hex_fb.Thm_OrientedLatticeShift_borel_lower
import Theorems.hex_c5.hex_22.Thm_OrientedLatticeShift_borel_upper

set_option autoImplicit false
open OrientedLatticeShift

theorem solution (d : ℕ) (hd : 1 < d) :
    IsLeast {k : ℕ | HasBorel d k} 5 :=
  ⟨⟨P5, oriented_P5, borel_upper d hd⟩, fun k hc => borel_lower d hd k hc⟩
