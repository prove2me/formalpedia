-- Prove2me | solution 1 for Light.Need.Ok.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T08:11:13.557205+00:00
-- url     : https://prove2.me/submissions/3ecdd1e5-b509-4f96-b75c-97707bc0506e

import Definitions.hex_80.hex_a6.Def_Submission_ThreeSumApsp_Lang_Calls
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_36.hex_78.Def_Submission_ThreeSumApsp_Lang_WordSize
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks

set_option autoImplicit false
section
open Light
open ThreeSumApsp
namespace Light
namespace Need.Ok
theorem _root_.solution {r r' : Need} {lim : Limits} {fr fr' d d' : ℕ} (h : r.Ok lim fr d)
    (hw : r'.word ≤ r.word) (hc : fr' + r'.cells ≤ fr + r.cells)
    (hd : d' + r'.depth ≤ d + r.depth) : r'.Ok lim fr' d' :=
  ⟨le_trans (by exact_mod_cast hw) h.word, hc.trans h.cells, h.space, hd.trans h.depth⟩
end Need.Ok
end Light
