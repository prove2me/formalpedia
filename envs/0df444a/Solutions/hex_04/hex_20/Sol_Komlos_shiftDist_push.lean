-- Prove2me | solution 1 for Komlos.shiftDist_push
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:54:11.12159+00:00
-- url     : https://prove2.me/submissions/5beb7a39-9e90-4919-a39e-7d044b7b6d8f

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_13.hex_ac.Def_Komlos_Transport
public import Theorems.hex_c2.hex_a2.Thm_Komlos_tvDist_push
public import Theorems.hex_ff.hex_36.Thm_Komlos_tr_push

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
variable {e : E →+ F} {he : Function.Injective e}
namespace Komlos
theorem _root_.solution (u : E) (P : E →₀ ℝ) : shiftDist (push e he P) (e u) = shiftDist P u := by
  rw [shiftDist, tr_push, tvDist_push, shiftDist]
end Komlos
