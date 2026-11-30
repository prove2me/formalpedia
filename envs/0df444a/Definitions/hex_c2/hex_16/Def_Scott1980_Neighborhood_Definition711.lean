-- Prove2me | Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
-- name    : Scott1980_Neighborhood_Definition711
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:41:30.46115+00:00
-- url     : https://prove2.me/theorems/c2162594-2b83-5817-b301-277f4366ea00
-- title:
--   Definition711
-- statement:
--   Definitions and structural lemmas for Definition711, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_9b.hex_70.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_master

set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
def PDmemFinJoin {n : ℕ} (xs : Fin n → V.Element) (W : Set (Set α)) : Prop :=
  ∃ (X : Fin n → Set α) (_hX : ∀ i, (xs i).mem (X i)),
    V.PowerDomain.mem W ∧ ∀ i, V.upSet (X i) ⊆ W
def PDfinJoinZero : V.PowerDomain.Element := V.PowerDomain.bot
def PDfinJoinSucc {m : ℕ} (xs : Fin (m + 1) → V.Element) : V.PowerDomain.Element where
  mem := V.PDmemFinJoin xs
  sub hW := by obtain ⟨_, _, hPD, _⟩ := hW; exact hPD
  master_mem := by
    refine ⟨fun i => V.master, fun i => (xs i).master_mem, V.PDmem_master, fun i Z hz => hz⟩
  inter_mem h1 h2 := by
    obtain ⟨X1, hX1, hPD1, hsub1⟩ := h1
    obtain ⟨X2, hX2, hPD2, hsub2⟩ := h2
    refine ⟨fun i => X1 i ∩ X2 i, fun i => (xs i).inter_mem (hX1 i) (hX2 i),
      V.PDmem_inter hPD1 hPD2, fun i Y hY => ?_⟩
    rw [← V.upSet_inter] at hY
    rcases hY with ⟨hY1, hY2⟩
    exact ⟨hsub1 i hY1, hsub2 i hY2⟩
  up_mem h hW hsub := by
    obtain ⟨X, hX, _, hsub'⟩ := h
    exact ⟨X, hX, hW, fun i => (hsub' i).trans hsub⟩
def PDfinJoin (n : ℕ) (xs : Fin n → V.Element) : V.PowerDomain.Element :=
  match n with
  | 0 => V.PDfinJoinZero
  | _m + 1 => V.PDfinJoinSucc xs
def PDsingleton (x : V.Element) : V.PowerDomain.Element := V.PDfinJoin 1 (fun (_ : Fin 1) => x)
end NeighborhoodSystem
end Scott1980.Neighborhood


