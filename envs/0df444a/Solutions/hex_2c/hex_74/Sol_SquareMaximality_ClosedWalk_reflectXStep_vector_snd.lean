-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.reflectXStep_vector_snd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:30:48.095495+00:00
-- url     : https://prove2.me/submissions/bca3c217-efe1-45bc-b250-d18ad757e73f

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (d : Step) :
    (reflectXStep d).vector.2 = d.vector.2 := by
  cases d <;> rfl
end SquareMaximality.ClosedWalk
