-- Prove2me | Definitions.hex_9d.hex_a5.Def_Tile_Construction_Seed_MacroSeedWord_grp
-- name    : Tile_Construction_Seed_MacroSeedWord_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:31.647143+00:00
-- url     : https://prove2.me/theorems/9da587bf-1c7f-4241-b4ba-c2edeaf5fa52
-- title:
--   Seed.MacroSeedWord and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Seed.CarriedWordSelectionPrimrec`, `Tile.Construction.Seed.MacroSeedBranch`, `Tile.Construction.Seed.CodeBuilderGeometry`, `Tile.Construction.Seed.MacroSeedWord`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CarriedWordSelectionPrimrec.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/MacroSeedBranch.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/CodeBuilderGeometry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/MacroSeedWord.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_82.hex_27.Def_Tile_Construction_Model_Params
import Definitions.hex_45.hex_54.Def_Tile_Construction_Select_Fits_grp
import Definitions.hex_90.hex_37.Def_Tile_Construction_Model_Witness
import Definitions.hex_fd.hex_39.Def_Tile_Construction_Seed_ColumnsTdnGenerated
import Definitions.hex_fc.hex_22.Def_Tile_Simulation_BoundedLengthSearch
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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.List.BasicAux
import Init.Data.Nat.Log2
import Init.Util
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Logic.Function.Iterate

-- source: Tile.Construction.Seed.CarriedWordSelectionPrimrec
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CarriedWordSelectionPrimrec

open Tile.Geometry Tile.Simulation Tile.ATAM

open Tile.Construction.Encoding.SideEncoder (Mark tileAt markAt Binds LaterBinds)

open Tile.Construction.Select.CarriedWordSelection (codeTab segDir side4)

open Tile.Simulation.BoundedLengthSearch (anyBelow)

/-- Figure-13 marks as numerals `y = 0`, `f = 1`, `n = 2`. -/
def markEquiv : Mark ≃ Fin 3 where
  toFun m := match m with
    | .y => 0
    | .f => 1
    | .n => 2
  invFun i := ![Mark.y, Mark.f, Mark.n] i
  left_inv m := by cases m <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Primcodable Mark := Primcodable.ofEquiv (Fin 3) markEquiv

variable (code : CanonicalTargetCode 2)

/-- A face of a raw tile code: blank when missing or out of range. -/
def rawPort (tile : TileCode) (idx : ℕ) : Option ℕ :=
  (tile.faces.getD idx none).bind fun g =>
    if g < code.glueStrengths.length then some g else none

/-- The bond of two raw ports. -/
def rawBond (a b : Option ℕ) : ℕ :=
  Option.casesOn (motive := fun _ => ℕ) a 0 fun x =>
    Option.casesOn (motive := fun _ => ℕ) b 0 fun y =>
      if x = y then code.glueStrengths.getD x 0 else 0

/-- Face indices of a segment's binding direction and its opposite. -/
def dirIn (s : Fin 4) : ℕ := directionIndex (segDir s)

def dirOut (s : Fin 4) : ℕ := directionIndex (segDir s).opposite

/-- Tile `i` placed one `segDir s`-step from anchor `j` bonds to it. -/
def bindsRaw (j : ℕ) (s : Fin 4) (i : ℕ) : Bool :=
  rawBond code (rawPort code (code.tiles.getD i TileCode.blank) (dirIn s))
    (rawPort code (code.tiles.getD j TileCode.blank) (dirOut s)) != 0

/-- Some strictly later inventory index binds. -/
def laterRaw (j : ℕ) (s : Fin 4) (i : ℕ) : Bool :=
  anyBelow (fun k => decide (i < k) && bindsRaw code j s k) code.tiles.length

/-- The Figure-13 mark of index `i` on segment `s` of anchor `j`. -/
def markRaw (j : ℕ) (s : Fin 4) (i : ℕ) : Mark :=
  bif bindsRaw code j s i then (bif laterRaw code j s i then Mark.y else Mark.f) else Mark.n

/-- The raw flag table. -/
def codeTabRaw (r : ℕ) (s : Fin 4) : List Mark :=
  if 1 ≤ r ∧ r - 1 < code.tiles.length then
    (List.range code.tiles.length).map (markRaw code (r - 1) s)
  else []

variable (hcode : code.Valid)

end Tile.Construction.Seed.CarriedWordSelectionPrimrec



end

-- source: Tile.Construction.Seed.MacroSeedBranch
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedBranch

open Tile.Construction.Seed.Columns

/-- The TDN_12 column templates. -/
abbrev tdnTemplates : Templates := Tile.Construction.Seed.ColumnsTdn.templates

/-- Add the branch head's incoming `zm = SEED:zp` face (code `6`). -/
def headFix (e : Entry) : Entry :=
  if e.x = -41 ∧ e.y = -39 ∧ e.z = 7 then { e with c4 := 6 } else e

/-- **The branch-head templates**: the committed templates with the head face added. -/
def branchTemplates : Templates := fun b f l => (tdnTemplates b f l).map headFix

section MapChecks

variable (F : Entry → Entry)

/-- `F` keeps the coordinates, the class and the parent certificate of every entry. -/
structure KeepsShape : Prop where
  x : ∀ e, (F e).x = e.x
  y : ∀ e, (F e).y = e.y
  z : ∀ e, (F e).z = e.z
  route : ∀ e, (F e).route = e.route
  pd : ∀ e, (F e).pd = e.pd
  prev : ∀ e, (F e).prev = e.prev

variable {F}

variable {T : Templates} {P : Entry → Prop}
  (hP : ∀ b f l, ∀ e ∈ T b f l, P e)
  (hL : ∀ e e', P e → P e' → ∀ (k : ℕ) (s : ℤ), (s = 0 ∨ s = 32) → (e.route = true ∨ k = e.pd) →
    linkB e e' k s = true → linkB (F e) (F e') k s = true)

include hP hL

end MapChecks

/-- The branch head entry. -/
def headEntry : Entry := ⟨-41, -39, 7, 0, 0, 0, 4, 6, 0, false, 3, false⟩

/-- Positions, in generator order, of the committed `DST_ST` key, head-marker, gate,
exit-guard and final exit-guard entries in `branchTemplates b f l` (the templates are the
generated `Tile.Construction.Seed.ColumnsTdn` lists). A membership fact reads one position instead
of searching. -/
def keyIdx : Bool → Bool → Bool → ℕ
  | false, false, false => 79
  | false, false, true => 81
  | false, true, false => 139
  | false, true, true => 141
  | true, false, _ => 73
  | true, true, _ => 126

/-- Position of the head marker in a first-column template. -/
def markerIdx (b l : Bool) : ℕ := (if b then 291 else 295) + (if l then 2 else 0)

/-- Position of the gate in a first-column template. -/
def gateIdx (b l : Bool) : ℕ := (if b then 274 else 278) + (if l then 2 else 0)

/-- Position of the exit guard in a non-last template. -/
def exitIdx (b f : Bool) : ℕ := (if b then 233 else 237) + (if f then 156 else 0)

/-- Position of the final exit guard in a last template. -/
def finalIdx (b f : Bool) : ℕ := exitIdx b f + 4

end Tile.Construction.Seed.MacroSeedBranch



end

-- source: Tile.Construction.Seed.CodeBuilderGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Seed.CodeBuilderGeometry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Model.Witness

variable {L : Type} [DecidableEq L]

/-- Fill every geometric field of `R5CodeData` from the actual code length. -/
def ofCanonicalGeometry
    (platform : TilePlatform 3 L) (index : PlatformTileIndex platform)
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (program : ProgramData) (seedValid : program.SeedValid index 1)
    (seedOf : TileType 3 (GluePort L) → Option (TileType 2 (GluePort code.Label)))
    (sideOf : TileType 3 (GluePort L) → Option (Fin 4))
    (IsTake IsPass : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ)
    (seed_names : ∀ τ t, seedOf τ = some t → t ∈ (code.system hcode).tileSet) :
    R5CodeData platform index code hcode where
  n := code.tiles.length
  scale := Tile.Construction.Model.Repr.blockScale code.tiles.length
  scale_eq := rfl
  program := program
  seedValid := seedValid
  center := Tile.Construction.Model.Repr.centerOff code.tiles.length
  seedOf := seedOf
  sideOf := sideOf
  entryCount := fun _ => Tile.Construction.Select.Sites.siteCount code.tiles.length
  entryCount_eq := fun _ => rfl
  station := Tile.Construction.Select.Sites.station code.tiles.length
  station_coe := by intros; rfl
  IsTake := IsTake
  IsPass := IsPass
  take_not_pass := take_not_pass
  station_ne_center := by
    intro d k hk
    exact Tile.Construction.Select.Sites.station_ne_center code.tiles.length d k hk
  seed_names := seed_names

end Tile.Construction.Seed.CodeBuilderGeometry



end

-- source: Tile.Construction.Seed.MacroSeedWord
section

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedWord

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent codeTab recTile)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Encoding.SideEncoder (TargetTile tileAt)

/-- Pad a counter list to five fields with zeros. -/
def pad5 (l : List ℕ) : List ℕ := l ++ List.replicate (5 - l.length) 0

/-- The fifteen stored counter values `CB₀ CB₁ CB₃`, each block padded to five. -/
def seedCounters (n : ℕ) : List ℕ :=
  let w := (Tile.Construction.Model.Scale.widths n).1
  let wh := (Tile.Construction.Model.Scale.widths n).2
  pad5 (Tile.Construction.Model.Scale.counters n w wh 0) ++
      pad5 (Tile.Construction.Model.Scale.counters n w wh 1) ++
    pad5 (Tile.Construction.Model.Scale.counters n w wh 3)

/-- The fifteen counters as `(pristine, working)` digit pairs, working = pristine. -/
def seedCB (n : ℕ) : List (List (Bool × Bool)) :=
  (seedCounters n).map fun v =>
    (Tile.Construction.Model.Params.paddedBitsLE (Tile.Construction.Model.Scale.widths n).1 v).map
        fun b => (b, b)

/-- The probe field: the bits of `h`, least significant first. -/
def seedProbe (n : ℕ) : List Bool :=
  Tile.Construction.Model.Params.paddedBitsLE (Tile.Construction.Model.Scale.widths n).2
    (Tile.Construction.Model.Scale.height n (Tile.Construction.Model.Scale.widths n).1
        (Tile.Construction.Model.Scale.widths n).2)

/-- The only working mark of a seed word: `LIVE = (r, d)`. -/
def seedMarks (r : ℕ) (d : Fin 4) : Marks := ⟨none, none, none, some (r, d), none, none⟩

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- The seed word's content. -/
def seedContent (n : ℕ) : Content := codeContent code hcode (false, false) (seedCB n) (seedProbe n)

/-- **The seed word** of record `r` toward segment `d`. -/
def seedWord (n r : ℕ) (d : Fin 4) : List Bool :=
  true :: bits (render (seedContent code hcode n) (seedMarks r d))

theorem seedCounters_length (n : ℕ) : (seedCounters n).length = 15 := by
  simp [seedCounters, pad5, Tile.Construction.Model.Scale.counters]

/-- **The seed word has the R5 word length.** -/
theorem seedWord_length (n r : ℕ) (d : Fin 4) (hn : code.tiles.length = n) :
    (seedWord code hcode n r d).length = Tile.Construction.Model.Scale.wordLengthR5 n := by
  have h := Tile.Construction.Select.Fits.len_render (seedContent code hcode n)
    (Tile.Construction.Select.CarriedWordSelection.codeContent_wf code hcode _ _ _)
        (Tile.Construction.Model.Scale.widths n).1
    (by simp [seedContent, codeContent, seedCB, seedCounters_length])
    (by
      intro x hx
      simp only [seedContent, codeContent, seedCB, List.mem_map] at hx
      obtain ⟨v, -, rfl⟩ := hx
      simp)
    (seedMarks r d)
  have hp : (seedContent code hcode n).probe.length =
      (Tile.Construction.Model.Scale.widths n).2 := by
    simp [seedContent, codeContent, seedProbe]
  have hc : (seedContent code hcode n).n = n := by simp [seedContent, codeContent, hn]
  rw [hp, hc] at h
  simp only [seedWord, List.length_cons]
  rw [Tile.Construction.Model.Scale.wordLengthR5]
  omega

end Tile.Construction.Seed.MacroSeedWord



end


