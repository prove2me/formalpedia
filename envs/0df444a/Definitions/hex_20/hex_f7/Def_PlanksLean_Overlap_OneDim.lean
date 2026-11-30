-- Prove2me | Definitions.hex_20.hex_f7.Def_PlanksLean_Overlap_OneDim
-- name    : PlanksLean_Overlap_OneDim
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:01:26.029223+00:00
-- url     : https://prove2.me/theorems/20f780b3-3005-51ca-acab-a2a3e76c93db
-- title:
--   One Dim
-- statement:
--   Definitions and structural lemmas for One Dim, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/OneDim.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Set
noncomputable section
namespace Annulus
def nearCount {α : Type*} (T : Finset α) (u : α → ℝ) (x s : ℝ) : ℕ :=
  (T.filter fun j => |x - u j| ≤ s).card
end Annulus
end


