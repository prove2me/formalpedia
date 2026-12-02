-- Prove2me | solution 1 for TuranStability.card_edgeSet_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:08:23.704186+00:00
-- url     : https://prove2.me/submissions/a5fb1d4e-b033-4fc2-91c3-d6673d7ad610

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_c8.hex_0b.Thm_TuranStability_Furedi_card_edgeSet_add_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {V : Type*} [Fintype V]
namespace TuranStability
theorem _root_.solution {W : Type*} [Finite W] (G : SimpleGraph W) {p : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) :
    ∃ f : W → Fin p, G.edgeSet.ncard + (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤
      ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard :=
  _root_.Furedi.card_edgeSet_add_le G hp hG
end TuranStability
