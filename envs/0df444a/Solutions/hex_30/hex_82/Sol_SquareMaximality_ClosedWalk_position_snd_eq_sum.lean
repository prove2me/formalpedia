-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.position_snd_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:31:02.75268+00:00
-- url     : https://prove2.me/submissions/052f4ceb-2cb9-4fa9-9e3d-2c178e2d4a24

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n t : ℕ} (ω : Word n) :
    (position ω t).2 = ∑ j ∈ Finset.range t, (stepAt ω j).2 := by
  rw [position, Prod.snd_sum]
end SquareMaximality.ClosedWalk
