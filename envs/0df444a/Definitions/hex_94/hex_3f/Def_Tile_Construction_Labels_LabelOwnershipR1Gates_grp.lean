-- Prove2me | Definitions.hex_94.hex_3f.Def_Tile_Construction_Labels_LabelOwnershipR1Gates_grp
-- name    : Tile_Construction_Labels_LabelOwnershipR1Gates_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:51:40.389796+00:00
-- url     : https://prove2.me/theorems/943fd60f-d3ad-4160-bd2c-82c67eaf7ddc
-- title:
--   Labels.LabelOwnershipR1Gates and 6 more modules
-- statement:
--   Definition layer of 7 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Labels.ProbeTailStringReplacePrefix`, `Tile.Construction.Labels.StringReplaceCertificate`, `Tile.Construction.Labels.ReplaceChunks`, `Tile.Construction.Labels.SourceLabelGrammar`, `Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement`, `Tile.Construction.Labels.LabelOwnershipR1Seed`, `Tile.Construction.Labels.LabelOwnershipR1Gates`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ProbeTailStringReplacePrefix.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/StringReplaceCertificate.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ReplaceChunks.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/SourceLabelGrammar.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipR1PrefixDecrement.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipR1Seed.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/LabelOwnershipR1Gates.lean

import Definitions.hex_2d.hex_02.Def_Tile_Construction_Select_Codes_grp
import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Iterators.Lemmas.Consumers.Loop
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
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.Prelude
import Mathlib
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Mathlib.Data.String.Basic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Option.Basic
import Lean.Elab.Tactic.Omega
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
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
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.BasicAux
import Init.Data.Nat.Internal.Linear
import Init.Data.Vector.Basic
import Init.Util
import Init.WFExtrinsicFix
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Multiset.Filter

-- source: Tile.Construction.Labels.ProbeTailStringReplacePrefix
section

set_option autoImplicit false

open String String.Slice.Pattern String.Slice.Pattern.Model

namespace Tile.Construction.Labels.ProbeTailStringReplacePrefix

/-- Render a matched token as its replacement and a rejected interval unchanged. -/
def renderStep (s : String.Slice) (r : String) : SearchStep s → String
  | .matched _ _ => r
  | .rejected a b => (s.slice! a b).copy

/-- Concatenate rendered search steps in their source order. -/
def renderSteps (s : String.Slice) (r : String) (xs : List (SearchStep s)) : String :=
  xs.foldr (fun x acc => renderStep s r x ++ acc) ""

end Tile.Construction.Labels.ProbeTailStringReplacePrefix



end

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

/-- Output contributed by a semantic search step. -/
def chunk {s : Slice} (replacement : String) : SearchStep s → String
  | .matched .. => replacement
  | .rejected p q => (s.slice! p q).copy

/-- Concatenate the replacement and unchanged chunks of a search certificate. -/
def output {s : Slice} (replacement : String) (steps : List (SearchStep s)) : String :=
  (steps.map (chunk replacement)).foldr (· ++ ·) ""

/-- A bounded byte-substring check certifying that no match starts in a range.
The bound is the literal's byte length, not a family-stock enumeration. -/
@[expose] def NoMatchRange (s pattern : String) (lo hi : Nat) : Prop :=
  ∀ i : Fin (s.utf8ByteSize + 1), lo ≤ i.val → i.val < hi →
    s.toByteArray.extract i.val (i.val + pattern.utf8ByteSize) ≠ pattern.toByteArray

instance (s pattern : String) (lo hi : Nat) : Decidable (NoMatchRange s pattern lo hi) := by
  unfold NoMatchRange
  infer_instance

/-- A compact semantic certificate for one literal occurrence. The slice
positions and byte checks stay behind this named boundary. -/
structure OneMatchCert (s pattern beforeText afterText : String) where
  p : s.toSlice.Pos
  q : s.toSlice.Pos
  hpre : s.toSlice.startPos < p
  hpost : q < s.toSlice.endPos
  before : NoMatchRange s pattern 0 p.offset.byteIdx
  after : NoMatchRange s pattern q.offset.byteIdx s.utf8ByteSize
  matchBytes : s.toByteArray.extract p.offset.byteIdx q.offset.byteIdx = pattern.toByteArray
  prefix_eq : (s.toSlice.slice! s.toSlice.startPos p).copy = beforeText
  suffix_eq : (s.toSlice.slice! q s.toSlice.endPos).copy = afterText

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

/-- The concatenation of a chunk list. -/
def concat (cs : List String) : String := cs.foldr (· ++ ·) ""

/-- The chunk list with every pattern chunk replaced. -/
def render (pat r : String) (cs : List String) : String :=
  concat (cs.map fun c => if c = pat then r else c)

/-- A chunk: the pattern itself, or a nonempty string admitting no start of the pattern. -/
def Chunk (pat c : String) : Prop := c = pat ∨ (0 < c.utf8ByteSize ∧ NoStartIn c pat)

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

abbrev lastChar (s : String) : Option Char := s.toList.getLast?

abbrev penult (s : String) : Option Char := s.toList.reverse[1]?

def Closed (s : String) : Prop := lastChar s = some ']'

def Unframed (s : String) : Prop := ∀ j : Fin 4, j ≠ 0 → ∀ a, s ≠ frame a j

def digit : Fin 4 → Char
  | 0 => ' '
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'

end Tile.Construction.Labels.SourceLabelGrammar



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement

open Tile.ATAM Tile.Geometry

/-- The source north17 HEAD landing grammar, parameterized by parity. Only
the horizontal and downward faces of an LU tile are occupied. -/
def q6dSourceAllows (e : Direction 3) (l : String) : Prop :=
  ∃ p : Bool,
    (e = Tile.Checker.TreeStock.xp ∧
      l = Tile.Construction.Prefix.Spelling.labelSpell
        (.north (.ln p .head 0))) ∨
    (e = Tile.Checker.TreeStock.zm ∧
      l = Tile.Construction.Prefix.Spelling.labelSpell
        (.north (.lo p .head 3)))

/-- The physical Q6D grammar rotates the two occupied source directions and
adds the frame suffix to their parity-specific north17 labels. -/
def q6dAllows (j : Fin 4) (e : Direction 3) (l : String) : Prop :=
  ∃ s, q6dSourceAllows
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) s ∧
    l = Tile.Construction.Frames.Frozen.label j s

end Tile.Construction.Labels.LabelOwnershipR1PrefixDecrement



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Seed
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Seed

open Tile.ATAM Tile.Geometry

/-- A label is permitted on a face when one of the source node, root, or
centre port generators emits it there, after the source normalization, or one
of the four additional TDN roots emits it there. The direction is an argument
to the source port generator, so launch labels can occur only on its up face. -/
def allows (e : Direction 3) (l : String) : Prop :=
  (∃ (parent : Fin 6) (mask : Fin 32),
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.node parent mask) e = some l) ∨
  (∃ (parent : Fin 5) (mask : Fin 16) (tag : Fin 5),
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.root parent mask tag) e = some l) ∨
  (∃ mask : Fin 63,
    GlueLift.liftTile Tile.Construction.Family.Seed.normalize
        (Tile.Construction.Family.Seed.centre mask) e = some l) ∨
  (∃ i : Fin 2, Tile.Construction.Family.SeedFrozenRoots.tdnRoot i e = some l) ∨
  (∃ i : Fin 2, Tile.Construction.Family.SeedFrozenRoots.oddRoot i e = some l)

end Tile.Construction.Labels.LabelOwnershipR1Seed



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- The ordinary gate has a framed RET input and a framed SELECT launch. -/
def allows (j : Fin 4) (_e : Direction 3) (l : String) : Prop :=
  l = Tile.Construction.Frames.Frozen.label j "c43-r1-RET:ret[D,gate]" ∨
  l = Tile.Construction.Frames.Frozen.label j (Tile.Construction.Frames.FrozenBgate.bfLaunch j)

/-- The side gate replaces its input with the side-specific RET wire. Its
unchanged faces retain the ordinary total-frame grammar as an upper bound. -/
def sideAllows (side outer : Fin 4) (e : Direction 3) (l : String) : Prop :=
  (e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer ∧
    l = Tile.Construction.Frames.FrozenBgateSides.inputLabel side outer) ∨
  (e ≠ Tile.Construction.Frames.FrozenBgateSides.inputDir side outer ∧
    allows (Tile.Construction.Frames.FrozenBgateSides.totalFrame side outer) e l)

end Tile.Construction.Labels.LabelOwnershipR1Gates



end


