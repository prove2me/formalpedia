-- Prove2me | Definitions.hex_8c.hex_5c.Def_Tile_Construction_Native_CommitDecoder
-- name    : Tile_Construction_Native_CommitDecoder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:11:56.194687+00:00
-- url     : https://prove2.me/theorems/8c5ca301-a99f-4f13-b635-29935cfcf14e
-- title:
--   Tile.Construction.Native.CommitDecoder
-- statement:
--   The Round 3 commit predicate and block decoder at an abstract coordinate interface.
--
--   Definition layer of module `Tile.Construction.Native.CommitDecoder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/CommitDecoder.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Native.CommitDecoder

/-- The data a §7 decoder reads, with the physical cell map left as a parameter.

* `center` is the centre cell of the block;
* `seedOf τ` is the seed tile named by a `SEEDC` tile `τ` (and `none` for other tiles);
* `sideOf τ` is the strip `d` gated by a `CENTER_d` tile `τ`;
* `entryCount d` is the number of entries of strip `d`'s LIVE segment;
* `station d k` is the `p4` station cell of entry `k` of strip `d`;
* `IsTake d k τ` holds for the take-variant `R1_SA` tile at that station;
* `IsPass d k τ` holds for the tile SELECT leaves at a station it passes over: the
  skip-variant `R1_SA` tile at a takeable entry, the copy tile at a non-takeable one;
* `entry d k c` reads the `k`-th LIVE entry of strip `d` off the fixed entry cells.

The two structural facts the decoder needs are that the take and pass classes of a
station are disjoint (they are different tile types at one cell), and that the entry
reader is monotone (it inspects positive cell atoms only). -/
structure CommitLayout (Cell Tile Side Target : Type*) where
  center : Cell
  seedOf : Tile → Option Target
  sideOf : Tile → Option Side
  entryCount : Side → ℕ
  station : Side → ℕ → Cell
  IsTake : Side → ℕ → Tile → Prop
  IsPass : Side → ℕ → Tile → Prop
  take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ
  entry : Side → ℕ → Configuration Cell Tile → Option Target
  entry_mono : ∀ d k {small large : Configuration Cell Tile} {t : Target},
    Configuration.IsSubconfiguration small large →
      entry d k small = some t → entry d k large = some t

namespace CommitLayout

variable {Cell Tile Side Target : Type*} (L : CommitLayout Cell Tile Side Target)

/-- **The commit predicate `P_k`** of entry `k` of strip `d`: entry `k` lies in the LIVE
segment, its station holds a take tile, and every earlier station holds its pass tile. -/
def Commit (d : Side) (k : ℕ) (c : Configuration Cell Tile) : Prop :=
  k < L.entryCount d ∧
    (∃ τ, c (L.station d k) = some τ ∧ L.IsTake d k τ) ∧
      ∀ j < k, ∃ τ, c (L.station d j) = some τ ∧ L.IsPass d j τ

/-- **Mutual exclusion of the commit predicates.**  If `P_k` and `P_{k'}` held with
`k < k'`, entry `k`'s station would hold a take tile (by `P_k`) and a pass tile (by
`P_{k'}`); the station holds one tile and the two classes are disjoint. -/
theorem commit_exclusive {d : Side} {k k' : ℕ} {c : Configuration Cell Tile}
    (hk : L.Commit d k c) (hk' : L.Commit d k' c) : k = k' := by
  have key : ∀ {a b : ℕ}, L.Commit d a c → L.Commit d b c → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨τ, hτ, htake⟩ := ha.2.1
    obtain ⟨σ, hσ, hpass⟩ := hb.2.2 a hab
    rw [hτ] at hσ
    cases Option.some.inj hσ
    exact L.take_not_pass d a τ htake hpass
  rcases lt_trichotomy k k' with h | h | h
  · exact (key hk hk' h).elim
  · exact h
  · exact (key hk' hk h).elim

/-- **Extension monotonicity of `P_k`.**  Every atom of `P_k` is "this cell holds a tile
of this class", and a raw extension keeps every placed tile. -/
theorem commit_mono {d : Side} {k : ℕ} {small large : Configuration Cell Tile}
    (hsub : Configuration.IsSubconfiguration small large) (h : L.Commit d k small) :
    L.Commit d k large := by
  obtain ⟨hlt, ⟨τ, hτ, htake⟩, hpass⟩ := h
  refine ⟨hlt, ⟨τ, hsub _ _ hτ, htake⟩, fun j hj => ?_⟩
  obtain ⟨σ, hσ, hp⟩ := hpass j hj
  exact ⟨σ, hsub _ _ hσ, hp⟩

open Classical in
/-- **The §7 decoder.**  Seed branch first; otherwise the centre's side gate, then the
unique committed entry (found by `Nat.find`; unique by `commit_exclusive`). -/
noncomputable def decode (c : Configuration Cell Tile) : Option Target :=
  match c L.center with
  | none => none
  | some τ =>
      match L.seedOf τ with
      | some t => some t
      | none =>
          match L.sideOf τ with
          | none => none
          | some d => if h : ∃ k, L.Commit d k c then L.entry d (Nat.find h) c else none

/-- **Exact description of a defined decode.**  Either the centre holds a seed tile naming
`t`, or it holds a non-seed tile gating a side `d`, some `P_k` holds on `d`, and entry `k`
reads `t`. -/
theorem decode_eq_some_iff (c : Configuration Cell Tile) (t : Target) :
    L.decode c = some t ↔
      ∃ τ, c L.center = some τ ∧
        (L.seedOf τ = some t ∨
          (L.seedOf τ = none ∧ ∃ d k, L.sideOf τ = some d ∧ L.Commit d k c ∧
            L.entry d k c = some t)) := by
  classical
  unfold decode
  cases hc : c L.center with
  | none => simp
  | some τ =>
      simp only [Option.some.injEq, exists_eq_left']
      cases hs : L.seedOf τ with
      | some t' => simp
      | none =>
          simp only [reduceCtorEq, false_or, true_and]
          cases hd : L.sideOf τ with
          | none => simp
          | some d =>
              dsimp only
              constructor
              · intro h
                split_ifs at h with hex
                exact ⟨d, Nat.find hex, rfl, Nat.find_spec hex, h⟩
              · rintro ⟨d', k, hd', hk, he⟩
                cases hd'
                have hex : ∃ k, L.Commit d k c := ⟨k, hk⟩
                rw [dif_pos hex, L.commit_exclusive (Nat.find_spec hex) hk]
                exact he

/-- **The seed branch.**  A `SEEDC` centre decides the decode, whatever else the block
contains. -/
theorem decode_seed {c : Configuration Cell Tile} {τ : Tile} {t : Target}
    (hc : c L.center = some τ) (hs : L.seedOf τ = some t) : L.decode c = some t :=
  (L.decode_eq_some_iff c t).mpr ⟨τ, hc, Or.inl hs⟩

/-- **The committed branch.**  A non-seed centre gating side `d` together with `P_k`
decodes to entry `k`. -/
theorem decode_commit {c : Configuration Cell Tile} {τ : Tile} {d : Side} {k : ℕ}
    {t : Target} (hc : c L.center = some τ) (hs : L.seedOf τ = none)
    (hd : L.sideOf τ = some d) (hk : L.Commit d k c) (he : L.entry d k c = some t) :
    L.decode c = some t :=
  (L.decode_eq_some_iff c t).mpr ⟨τ, hc, Or.inr ⟨hs, d, k, hd, hk, he⟩⟩

/-- **Extension invariance** (the `valid` field of `Blocks.Representation`): a defined
decode survives every raw extension.  The centre tile persists, so the branch is the same;
`P_k` persists by `commit_mono` and the entry by `entry_mono`. -/
theorem decode_mono {small large : Configuration Cell Tile}
    (hsub : Configuration.IsSubconfiguration small large) {t : Target}
    (h : L.decode small = some t) : L.decode large = some t := by
  obtain ⟨τ, hc, hbranch⟩ := (L.decode_eq_some_iff small t).mp h
  refine (L.decode_eq_some_iff large t).mpr ⟨τ, hsub _ _ hc, ?_⟩
  rcases hbranch with hs | ⟨hs, d, k, hd, hk, he⟩
  · exact Or.inl hs
  · exact Or.inr ⟨hs, d, k, hd, L.commit_mono hsub hk, L.entry_mono d k hsub he⟩

variable {simDim targetDim : ℕ} {scale : ℕ+}

/-- **The §7 decoder is a `Blocks.Representation`** for every layout of the block, with
the layout's cells taken as block offsets.  Validity is `decode_mono`, over all contents. -/
noncomputable def toRepresentation
    (L : CommitLayout (Blocks.Offset simDim scale) Tile Side Target) :
    Blocks.Representation simDim targetDim scale Tile Target where
  decode := L.decode
  valid hsub h := L.decode_mono hsub h

end CommitLayout

end Tile.Construction.Native.CommitDecoder


