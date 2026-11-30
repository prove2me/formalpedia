-- Prove2me | Definitions.hex_90.hex_44.Def_NRR_PrimeModel_PrimeSymmetry
-- name    : NRR_PrimeModel_PrimeSymmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:06:50.151586+00:00
-- url     : https://prove2.me/theorems/90440441-5e05-588a-9059-2aa7277e1ec3
-- title:
--   Prime Symmetry
-- statement:
--   Definitions and structural lemmas for Prime Symmetry, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/PrimeSymmetry.lean

import Definitions.hex_13.hex_aa.Def_NRR_PrimeModel_CoordinateDecomposition
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
namespace NRR
open Equiv
variable {p : ℕ}
def primeSymmetrySubgroup (hp : Nat.Prime p) :
    Subgroup (Equiv.Perm (Fin p)) := by
  classical
  exact if p = 2 then ⊤ else alternatingGroup (Fin p)
abbrev PrimeSymmetry (hp : Nat.Prime p) := primeSymmetrySubgroup hp
def PrimeSymmetry.toPerm (hp : Nat.Prime p) :
    PrimeSymmetry hp →* Equiv.Perm (Fin p) :=
  (primeSymmetrySubgroup hp).subtype
end NRR


