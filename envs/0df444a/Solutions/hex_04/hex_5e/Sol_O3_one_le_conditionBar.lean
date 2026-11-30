-- Prove2me | solution 1 for O3.one_le_conditionBar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:46.586658+00:00
-- url     : https://prove2.me/submissions/a23e286b-c41d-4171-844d-e939cba04720

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    1 ≤ P.conditionBar := le_max_left _ _
end O3
