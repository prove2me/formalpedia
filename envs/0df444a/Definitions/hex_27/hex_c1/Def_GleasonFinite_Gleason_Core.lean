-- Prove2me | Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
-- name    : GleasonFinite_Gleason_Core
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:49:57.081927+00:00
-- url     : https://prove2.me/theorems/27c1bfc9-0b89-5e03-a3e8-a94d98a13762
-- title:
--   Core
-- statement:
--   Definitions and structural lemmas for Core, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Core.lean

module
public import Definitions.hex_2b.hex_e6.Def_GleasonFinite_Gleason_Reduction
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped ComplexOrder
namespace Gleason
variable {N : ℕ}
end Gleason
end


