-- Prove2me | Definitions.hex_1a.hex_23.Def_AdaptiveRefresh_Main_Reduction_PackedWeightedGraph
-- name    : AdaptiveRefresh_Main_Reduction_PackedWeightedGraph
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:17:58.389297+00:00
-- url     : https://prove2.me/theorems/1a238540-c18e-5c2c-bb6d-4f6be1c89e14
-- title:
--   Packed weighted-edge insertion and deletion instructions
-- statement:
--   Insertion appends an edge and registers its position. Deletion moves the final edge into the vacant slot, copies its weight, and clears the deleted identity's index.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

set_option autoImplicit false
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

def exactOutputHead (i : ℕ) : ℕ := i + i + i + 1

def exactDeleteRegisters (base id : ℕ) : ℕ → ℕ
  | 1 => 1
  | 2 => base
  | 3 => id
  | _ => 0

def exactDeleteMemory (nm : ℕ → ℕ) (base id : ℕ) : ℕ → ℕ :=
  let count := nm 0
  let pos := nm (base + id)
  let tail := exactOutputHead (count - 1)
  let hole := exactOutputHead (pos - 1)
  let movedId := nm tail
  Function.update
    (Function.update
      (Function.update
        (Function.update (Function.update nm hole movedId) (hole + 1) (nm (tail + 1)))
        (hole + 1 + 1) (nm (tail + 1 + 1)))
      (base + movedId) pos)
    0 (count - 1)

def packedWeightedDelete : List ArithmeticInstruction :=
  exactDeleteKernel ++ [.realLoad 0 5, .realStore 8 0, .natConst 19 0, .natStore 6 19]

def packedWeightedInsert : List ArithmeticInstruction :=
  [.natLoad 4 0, .natAdd 5 4 4, .natAdd 5 5 4, .natAdd 5 5 1,
   .natAdd 6 2 3, .natAdd 7 4 1, .natAdd 10 5 1, .natAdd 11 10 1,
   .natStore 5 3, .natStore 10 8, .natStore 11 9, .realStore 4 0,
   .natStore 6 7, .natStore 0 7]

private def packedInsertState (s : ArithmeticState) (base : ℕ) (e : Edge) : ArithmeticState :=
  {nr := fun r => match r with
      | 1 => 1
      | 2 => base
      | 3 => e.id
      | 8 => e.u
      | 9 => e.v
      | _ => 0
   rr := fun _ => e.weight
   nm := s.nm
   rm := s.rm}

private def packedInsertNatural (nm : ℕ → ℕ) (base : ℕ) (e : Edge) : ℕ → ℕ :=
  let head := exactOutputHead (nm 0)
  let len := nm 0 + 1
  Function.update (Function.update
    (Function.update (Function.update (Function.update nm head e.id) (head + 1) e.u)
      (head + 1 + 1) e.v) (base + e.id) len) 0 len

end AdaptiveRefresh.Main.Reduction


