-- Prove2me | solution 1 for SquareMaximality.Windows.mem_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:04:24.831427+00:00
-- url     : https://prove2.me/submissions/9cab4062-36b4-4a9d-88dc-1a3bc04769b7

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows
namespace SquareMaximality.Windows
theorem _root_.solution {L x : ℕ} : x ∈ line L ↔ x ≤ L := by
  simp [line]
end SquareMaximality.Windows
