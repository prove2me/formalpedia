-- Prove2me | Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
-- name    : Komlos_ShiftDistance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:37:34.89688+00:00
-- url     : https://prove2.me/theorems/36f223ca-e571-43f1-874f-ba542171f7ed
-- title:
--   Shift Distance
-- statement:
--   Definitions and structural lemmas for Shift Distance, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/ShiftDistance.lean

module
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finsupp Finset
variable {E : Type*}
noncomputable def tvDist (P Q : E →₀ ℝ) : ℝ := 2⁻¹ * (P - Q).sum fun _ r ↦ |r|
noncomputable def overlap (P Q : E →₀ ℝ) : ℝ := mass (P ⊓ Q)
noncomputable def shiftDist [AddCommGroup E] (P : E →₀ ℝ) (u : E) : ℝ := tvDist P (tr u P)
end Komlos


