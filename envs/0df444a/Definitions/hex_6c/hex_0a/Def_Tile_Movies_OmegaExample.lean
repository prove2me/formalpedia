-- Prove2me | Definitions.hex_6c.hex_0a.Def_Tile_Movies_OmegaExample
-- name    : Tile_Movies_OmegaExample
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:55:03.076971+00:00
-- url     : https://prove2.me/theorems/6c0aad79-c682-4337-a956-96925803f950
-- title:
--   Tile.Movies.OmegaExample
-- statement:
--   A concrete infinite assembly sequence for the Window Movie Lemma.
--
--   Definition layer of module `Tile.Movies.OmegaExample` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Movies/OmegaExample.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Definitions.hex_8a.hex_9f.Def_Tile_Movies_SeededBondGeneral

namespace Tile

namespace Movies

namespace OmegaExample

open ATAM

abbrev Label := Unit

/-- Strength one for the single glue. -/
def gluePhysics : GluePhysics Label where
  strength := fun _ => 1

/-- The only tile type: the glue `()` on every face. -/
def lineTile : TileType 2 (GluePort Label) := fun _ => some ()

/-- The cell `(n, 0)`. -/
def pos (n : ℕ) : Geometry.Position 2 := ![(n : ℤ), 0]

@[simp] theorem pos_zero_coord (n : ℕ) : pos n 0 = n := rfl

@[simp] theorem pos_one_coord (n : ℕ) : pos n 1 = 0 := rfl

/-- The seed: one tile at the origin. -/
def rawSeed : RawAssembly 2 (GluePort Label) := fun p =>
  if p = pos 0 then some lineTile else none

theorem rawSeed_support : rawSeed.support = {pos 0} := by
  ext p
  simp [Configuration.support, rawSeed]

theorem rawSeed_isAssembly : IsAssembly rawSeed := by
  rw [IsAssembly, rawSeed_support]
  constructor
  · exact Set.singleton_nonempty _
  · intro p hp q hq
    simp only [Set.mem_singleton_iff] at hp hq
    subst p
    subst q
    exact Relation.ReflTransGen.refl

theorem rawSeed_bindingConnected :
    BindingConnected gluePhysics.interactionLaw rawSeed := by
  rw [BindingConnected, rawSeed_support]
  intro p hp q hq
  simp only [Set.mem_singleton_iff] at hp hq
  subst p
  subst q
  exact Relation.ReflTransGen.refl

/-- The one-type inventory. -/
def tileSet : Finset (TileType 2 (GluePort Label)) := {lineTile}

theorem rawSeed_usesOnly : UsesOnly tileSet rawSeed := by
  intro p tile hp
  by_cases h : p = pos 0
  · subst h
    simp [rawSeed] at hp
    subst hp
    simp [tileSet]
  · simp [rawSeed, h] at hp

/-- The temperature-one ray system. -/
def system : System 2 Label where
  glue := gluePhysics
  tileSet := tileSet
  seed := rawSeed
  temperature := 1
  temperature_pos := by decide
  seed_finite := by
    rw [rawSeed_support]
    exact Set.finite_singleton _
  seed_isAssembly := rawSeed_isAssembly
  seed_usesOnly := rawSeed_usesOnly
  seed_stable := stable_one_of_bindingConnected rawSeed_bindingConnected

/-- The segment `(0,0), …, (n,0)`. -/
def lineRaw (n : ℕ) : RawAssembly 2 (GluePort Label) := fun q =>
  if q 1 = 0 ∧ 0 ≤ q 0 ∧ q 0 ≤ (n : ℤ) then some lineTile else none

theorem eq_pos_iff (q : Geometry.Position 2) (n : ℕ) :
    q = pos n ↔ q 1 = 0 ∧ q 0 = (n : ℤ) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h0⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1

theorem lineRaw_zero : lineRaw 0 = rawSeed := by
  funext q
  unfold lineRaw rawSeed
  refine if_congr ?_ rfl rfl
  rw [eq_pos_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h0⟩
    exact ⟨h1, by omega, by omega⟩

theorem lineRaw_pos_self (n : ℕ) : lineRaw n (pos n) = some lineTile := by
  simp [lineRaw]

theorem lineRaw_pos_succ (n : ℕ) : lineRaw n (pos (n + 1)) = none := by
  simp [lineRaw]

theorem lineRaw_place (n : ℕ) :
    (lineRaw n).place (pos (n + 1)) lineTile = lineRaw (n + 1) := by
  funext q
  unfold Configuration.place
  by_cases hq : q = pos (n + 1)
  · rw [if_pos hq, hq]
    simp [lineRaw]
    omega
  · rw [if_neg hq]
    unfold lineRaw
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by push_cast; omega⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      by_contra hlt
      apply hq
      rw [eq_pos_iff]
      exact ⟨h1, by push_cast at h3 ⊢; omega⟩

/-- The western neighbor of `(n + 1, 0)` is `(n, 0)`. -/
def west : Geometry.Direction 2 := ⟨0, Geometry.AxisSign.negative⟩

theorem west_neighbor (n : ℕ) :
    Geometry.Position.translate west.step (pos (n + 1)) = pos n := by
  rw [eq_pos_iff]
  constructor
  · simp [Geometry.Position.translate, west, Geometry.Direction.step]
  · simp [Geometry.Position.translate, west, Geometry.Direction.step,
      Geometry.AxisSign.coefficient]

/-- On the segment `0..n`, a tile attaches at `(n + 1, 0)`. -/
theorem canAttach_line (n : ℕ) {state : system.State}
    (hstate : state.1 = lineRaw n) :
    system.CanAttach state (pos (n + 1)) lineTile := by
  unfold System.CanAttach EnabledAt
  refine ⟨by simp [system, tileSet], ?_, ?_⟩
  · show state.1 (pos (n + 1)) = none
    rw [hstate]
    exact lineRaw_pos_succ n
  · have hwest : contribution system.glue.interactionLaw state.1 (pos (n + 1))
        lineTile west = 1 := by
      unfold contribution
      rw [west_neighbor, hstate, lineRaw_pos_self]
      simp [bondStrength, lineTile, system, gluePhysics,
        GluePhysics.interactionLaw]
    show 1 ≤ attachmentStrength system.glue.interactionLaw state.1
      (pos (n + 1)) lineTile
    exact hwest.symm.le.trans
      (Finset.single_le_sum (fun e _ => Nat.zero_le _) (Finset.mem_univ west))

/-- Legal stages of the ray, carrying their raw assemblies. -/
noncomputable def lineState : (n : ℕ) →
    {state : system.State // state.1 = lineRaw n}
  | 0 => ⟨system.seedState, lineRaw_zero.symm⟩
  | n + 1 =>
      ⟨system.attachState (lineState n).1 (pos (n + 1)) lineTile
          (canAttach_line n (lineState n).2), by
        rw [System.attachState_val, (lineState n).2, lineRaw_place]⟩

/-- The infinite eastward assembly sequence. -/
noncomputable def run : system.OmegaSequence system.seedState where
  state n := (lineState n).1
  start := rfl
  step n := system.canAttach_oneStep (lineState n).1 (pos (n + 1)) lineTile
    (canAttach_line n (lineState n).2)

/-- The window `x ≥ 3`; the ray crosses it between `(2,0)` and `(3,0)`. -/
def window : Geometry.Window 2 := fun p => decide (3 ≤ p 0)

end OmegaExample

end Movies

end Tile


