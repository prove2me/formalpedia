-- Prove2me | solution 1 for O3.belowWeight_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:48.585098+00:00
-- url     : https://prove2.me/submissions/3570751e-2d4a-4ee0-ac92-893d528c6989

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (M tau : ℝ) :
    belowWeight M tau 0 = 0 := rfl
end O3
