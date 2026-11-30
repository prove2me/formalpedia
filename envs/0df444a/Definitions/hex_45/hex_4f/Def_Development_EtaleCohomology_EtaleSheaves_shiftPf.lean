-- Prove2me | Definitions.hex_45.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_shiftPf
-- name    : Development_EtaleCohomology_EtaleSheaves_shiftPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:22.471994+00:00
-- url     : https://prove2.me/theorems/454f1bb9-0ea0-5b38-bbd2-1105df16b261
-- title:
--   shift Pf
-- statement:
--   Definitions and structural lemmas for shift Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/shiftPf.lean

import Definitions.hex_87.hex_f7.Def_Development_EtaleCohomology_EtaleSheaves_CxDescPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.E.shiftPf
section Cat
variable {C : Type*} [Category C]
abbrev pre {X X' : C} (u : X ⟶ X') (Y : C) : (X' ⟶ Y) → (X ⟶ Y) := fun h => u ≫ h
end Cat
variable {R : Type} [CommRing R]
abbrev Qt (R : Type) [CommRing R] := HomotopyCategory.quotient (Shv R) (ComplexShape.up ℤ)
end LateralTheory.E.shiftPf


