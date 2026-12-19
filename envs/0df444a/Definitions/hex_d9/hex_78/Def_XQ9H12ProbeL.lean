-- Prove2me | Definitions.hex_d9.hex_78.Def_XQ9H12ProbeL
-- name    : XQ9H12ProbeL
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T06:33:57.655798+00:00
-- url     : https://prove2.me/theorems/d978d572-d005-5e0f-b2e4-e75da6693ae0

import Mathlib
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
import Definitions.hex_c2.hex_6d.Def_YuQ9_E794c
import Definitions.hex_95.hex_b3.Def_XQ9H03
import Definitions.hex_ce.hex_bf.Def_XQ9H11R
import Definitions.hex_61.hex_ed.Def_YuQ9_E700
import Definitions.hex_36.hex_a5.Def_YuQ9_E701
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_b5.hex_76.Def_YuQ9_E799
import Definitions.hex_4d.hex_fd.Def_YuQ9_E800
import Definitions.hex_5c.hex_94.Def_YuQ9_E801
import Definitions.hex_63.hex_5c.Def_XQ9H10R
import Definitions.hex_1b.hex_38.Def_XQ9H02
import Definitions.hex_b9.hex_95.Def_XQ9H00R

namespace ProbeL

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.Stein

#check @YuHalf.Cert.B
#check @YuQ9.Cert.Base97Eval.BoxParams

theorem probeL_typeStar {ι : Type*} [Fintype ι] : True := trivial

end ProbeL


