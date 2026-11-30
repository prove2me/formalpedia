-- Prove2me | Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
-- name    : Development_EtaleCohomology_DivisorCycles_OpenCosetPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:45:56.708706+00:00
-- url     : https://prove2.me/theorems/70dd3a33-f29e-5339-994a-7315ed460f17
-- title:
--   Open Coset Pf
-- statement:
--   Definitions and structural lemmas for Open Coset Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/OpenCosetPf.lean

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CosetOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
namespace LateralTheory.DivDb.OpenCosetPf
open LateralTheory.DivDb
def J {Γ C : Type} [Group Γ] [Field C] {n : ℕ} (r : Γ →* GL (Fin n) C) (S : Set Γ) : Ideal (MP C n) where
  carrier := {q | ∀ x ∈ S, ev (r x : Mat C n) q = 0}
  zero_mem' := fun x _ => by simp [ev]
  add_mem' := fun {a b} ha hb x hx => by
    have h1 := ha x hx; have h2 := hb x hx
    simp only [ev, map_add] at *; rw [h1, h2, add_zero]
  smul_mem' := fun c q hq x hx => by
    have h1 := hq x hx
    simp only [ev, smul_eq_mul, map_mul] at *; rw [h1, mul_zero]
end LateralTheory.DivDb.OpenCosetPf
namespace LateralTheory.DivDb
end LateralTheory.DivDb


