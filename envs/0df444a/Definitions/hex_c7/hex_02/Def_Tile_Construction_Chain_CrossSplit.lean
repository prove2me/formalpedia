-- Prove2me | Definitions.hex_c7.hex_02.Def_Tile_Construction_Chain_CrossSplit
-- name    : Tile_Construction_Chain_CrossSplit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:10:19.389138+00:00
-- url     : https://prove2.me/theorems/c702ddab-9c52-5efb-a170-2d8ff05b80cd
-- title:
--   Tile.Construction.Chain.CrossSplit
-- statement:
--   The cross/core split of an R5 block's own chains.
--
--   Definition layer of module `Tile.Construction.Chain.CrossSplit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/CrossSplit.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSplit

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.TemplatesAll (chainTemplates)

open Tile.Construction.Chain.RetentionHome (Lz hz Leg Leg.place Site leg PassTemplates outCells r5Transit place)

open Tile.Construction.Chain.RetentionCommit (InCube place_eq_at)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- The `chainLegs` leg carrying site `s`, with its full pass range. -/
def siteLeg (n : ℕ) : Site → ChainLeg
  | .c0tdn => ⟨⟨Tile.Construction.Model.Scale.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 0,
      11⟩, .std⟩
  | .c1tdn => ⟨⟨0, 17 * hz n + 136, 63, 1, T1 n, -7, 0, 8⟩, .std⟩
  | .c3stage4 => ⟨⟨0, 0, 21, 3, T33 n, 0, 0, hz n + 15⟩, .std⟩
  | .c3stage5 => ⟨⟨0, 17 * hz n + 272, 21, 3, T33 n, 0, 0, 2⟩, .std⟩
  | .c3tdn => ⟨⟨0, 17 * hz n + 323, 21, 3, T33 n, -7, 0, 2⟩, .std⟩

theorem siteLeg_kind (n : ℕ) (s : Site) : (siteLeg n s).kind = .std := by
  cases s <;> rfl

/-- **The crossing templates induced by the chain templates**: site `s`, pass `i` has
the template cells of pass `i` of `siteLeg n s`. -/
def passTemplates (n : ℕ) : PassTemplates n where
  cells s i := (chainTemplates n).cells (siteLeg n s) i
  box s i u hu := by
    have h := (chainTemplates n).box (siteLeg n s) i u hu
    rw [siteLeg_kind] at h
    exact h

/-- The split property of one chain leg, over all sides and passes. -/
def LegSplit (n : ℕ) (l : ChainLeg) : Prop :=
  ∀ (side : Fin 4) (i : ℤ) (u : Pt), l.leg.lo ≤ i → i ≤ l.leg.hi → kindBox n l.kind u →
    InCube (Tile.Construction.Model.Repr.halfScale n) (rot (l.leg.place i u) side) ∨
      ∃ s, siteLeg n s = l ∧ (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi

end Tile.Construction.Chain.CrossSplit

open Tile.Construction.Chain.CrossSplit in
#print axioms passTemplates


