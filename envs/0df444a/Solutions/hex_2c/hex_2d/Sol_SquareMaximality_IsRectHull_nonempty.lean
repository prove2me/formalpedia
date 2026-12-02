-- Prove2me | solution 1 for SquareMaximality.IsRectHull.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:47.283588+00:00
-- url     : https://prove2.me/submissions/15f9d387-a6be-437e-8fbf-c0150bf90a85

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    S.Nonempty := by
  obtain ⟨p, hp, _⟩ := hHull.2.2.2.1
  exact ⟨p, hp⟩
end IsRectHull
end SquareMaximality
