-- Prove2me | Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
-- name    : GleasonFinite_Gleason_Descent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:26:08.041929+00:00
-- url     : https://prove2.me/theorems/cfe438d4-6788-5f3e-89d2-9a2934942a13
-- title:
--   Descent
-- statement:
--   Definitions and structural lemmas for Descent, from Zayn Blore (zblore/gleason-finite-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Gleason's theorem in finite-dimensional complex Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Descent.lean

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
namespace Gleason
variable {N : ℕ}
namespace ProjectionPackage
variable (OP : ProjectionPackage N)
end ProjectionPackage
end Gleason
end


