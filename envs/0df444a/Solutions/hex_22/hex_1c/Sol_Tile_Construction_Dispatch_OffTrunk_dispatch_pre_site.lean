-- Prove2me | solution 1 for Tile.Construction.Dispatch.OffTrunk.dispatch_pre_site
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T22:33:40.645409+00:00
-- url     : https://prove2.me/submissions/6dc11fc8-cabb-4bc0-bf8b-cee2ee18c795

import Definitions.hex_bd.hex_6b.Def_Tile_Construction_Dispatch_SamePath
import Definitions.hex_8c.hex_dc.Def_Tile_Construction_Dispatch_RootPhysicalFields_grp
import Definitions.hex_c5.hex_a0.Def_Tile_Construction_Dispatch_OffTrunk
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
import Theorems.hex_2f.hex_74.Thm_Tile_Construction_Select_TrunkConsistent_delivery_siteConsistent
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_70.hex_a1.Thm_Tile_Construction_Intake_ProspectiveWordCoupling_prospective_chosen_decoded
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_57.hex_dc.Thm_Tile_Construction_Select_Output_select_exit_output
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.List.Basic
import Std.Data.String.ToNat
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Rat.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.ENNReal.Basic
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Star.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Option.NAry
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.WithBot
import Mathlib.Tactic.Tauto
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Transport.RenderFields
section

set_option autoImplicit false

namespace Tile.Construction.Transport.RenderFields

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (encF enc)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem RenderedEq.symm {c c' : Content} (h : RenderedEq c c') : RenderedEq c' c := by
  obtain ⟨hn, hd, hcb, hp, ht⟩ := h
  exact ⟨hn.symm, hd.symm, hcb.symm, hp.symm, fun r s h1 h2 => (ht r s h1 (hn ▸ h2)).symm⟩

@[simp] theorem toks_nil : toks [] = [] := rfl

theorem toks_cons (x : Sym) (l : List Sym) : toks (x :: l) = symToks x ++ toks l := by
  simp [toks]

theorem toks_append (l l' : List Sym) : toks (l ++ l') = toks l ++ toks l' := by
  simp [toks, List.flatMap_append]

theorem decode_encF (x : Sym) (l : List Bool) : decode (encF x ++ l) = symToks x ++ decode l := by
  cases x with
  | D x => rfl
  | cnt b a => rfl
  | S st => rfl
  | B st dg => rfl
  | SEG v => rfl
  | flag m em t => cases m <;> rfl
  | P x => rfl
  | E => rfl

theorem decode_bits : ∀ l : List Sym, decode (bits l) = toks l
  | [] => rfl
  | x :: l => by rw [bits_cons, decode_encF, decode_bits l, toks_cons]

/-- Equal bit rows have equal chunk lists. -/
theorem toks_eq_of_bits {l l' : List Sym} (h : bits l = bits l') : toks l = toks l' := by
  rw [← decode_bits l, h, decode_bits]

theorem shape_eq_of_toks {l l' : List Sym} (h : toks l = toks l') : shape l = shape l' := by
  simp only [shape, h]

@[simp] theorem shape_nil : shape [] = [] := rfl

theorem shape_cons (x : Sym) (l : List Sym) :
    shape (x :: l) = (symToks x).map erase ++ shape l := by
  simp [shape, toks_cons]

theorem shape_append (l l' : List Sym) : shape (l ++ l') = shape l ++ shape l' := by
  simp [shape, toks_append]

theorem length_toks (l : List Sym) : (toks l).length = (shape l).length := by
  simp [shape]

theorem shape_cnts : ∀ k : List (Bool × Bool),
    shape (k.map fun x => Sym.cnt x.1 x.2) = pairToks k
  | [] => rfl
  | p :: k => by
      rw [List.map_cons, shape_cons, shape_cnts k]
      rfl

theorem shape_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    shape (cbSyms ss i cb) = cbShape cb
  | _, [] => rfl
  | i, k :: ks => by
      rw [cbSyms, shape_cons, shape_append, shape_cnts, shape_cbSyms ss (i + 1) ks]
      rfl

theorem shape_flagSyms (L : Bool) (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark),
    shape (flagSyms L em t i ms) = flagShape ms
  | _, [] => rfl
  | i, m :: ms => by
      rw [flagSyms, shape_cons, shape_flagSyms L em t (i + 1) ms]
      rfl

theorem shape_segSyms (c : Content) (live : Option (ℕ × Fin 4)) (em t : Option ℕ) (r : ℕ)
    (s : Fin 4) : shape (segSyms c live em t r s) = segShape (c.tab r s) := by
  rw [segSyms, shape_cons, shape_flagSyms]
  rfl

theorem shape_recSyms (c : Content) (mk : Marks) (r : ℕ) :
    shape (recSyms c mk r) = recShape c r := by
  rw [recSyms, shape_cons, segsOf, shape_append, shape_append, shape_append, shape_segSyms,
    shape_segSyms, shape_segSyms, shape_segSyms]
  simp [recShape, symToks, erase]

theorem shape_recsFrom (c : Content) (mk : Marks) : ∀ r k : ℕ,
    shape (recsFrom c mk r k) = recsShape c r k
  | _, 0 => rfl
  | r, k + 1 => by
      rw [recsFrom, shape_append, shape_recSyms, shape_recsFrom c mk (r + 1) k]
      rfl

theorem shape_preSyms (c : Content) (mk : Marks) :
    shape (preSyms c mk) = .D c.dig.1 :: .D c.dig.2 :: (cbShape c.cb ++ [.S false]) := by
  rw [preSyms, shape_append, shape_append, shape_cbSyms]
  rfl

theorem shape_postSyms (c : Content) :
    shape (postSyms c) = .S false :: (c.probe.map Tok.bit ++ [.S false, .E]) := by
  have hp : ∀ l : List Bool, shape (l.map Sym.P) = l.map Tok.bit := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons, shape_cons, ih]; rfl
  rw [postSyms, shape_cons, shape_append, hp]
  rfl

/-- **The shape of a render depends on the content only.** -/
theorem shape_render (c : Content) (mk : Marks) : shape (render c mk) = renderShape c := by
  rw [render, shape_append, shape_append, shape_preSyms, shape_cons, shape_recsFrom,
    shape_postSyms]
  simp [renderShape, symToks, erase]

/-- Cancel a run of tokens drawn from one injective family, followed on both sides by a token
outside the family. -/
theorem map_append_cancel {α : Type} (f : α → Tok) (hf : Function.Injective f) (P : Tok → Prop)
    (hP : ∀ a, P (f a)) :
    ∀ (l l' : List α) (Y Y' : List Tok), (∀ t, Y.head? = some t → ¬ P t) →
      (∀ t, Y'.head? = some t → ¬ P t) → l.map f ++ Y = l'.map f ++ Y' → l = l' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], a :: l', Y, _, hY, _, h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY (f a) (by simp [h]))
  | a :: l, [], _, Y', _, hY', h => by
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at h
      exact absurd (hP a) (hY' (f a) (by simp [← h]))
  | a :: l, b :: l', Y, Y', hY, hY', h => by
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨hab, h⟩ := h
      obtain ⟨hl, hYY⟩ := map_append_cancel f hf P hP l l' Y Y' hY hY' h
      exact ⟨by rw [hf hab, hl], hYY⟩

theorem pairToks_cancel : ∀ (k k' : List (Bool × Bool)) (Y Y' : List Tok),
    (∀ t, Y.head? = some t → ¬ IsBit t) → (∀ t, Y'.head? = some t → ¬ IsBit t) →
      pairToks k ++ Y = pairToks k' ++ Y' → k = k' ∧ Y = Y'
  | [], [], _, _, _, _, h => ⟨rfl, by simpa [pairToks] using h⟩
  | [], p :: k', Y, _, hY, _, h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY (Tok.bit p.1) (by simp [h])) trivial).elim
  | p :: k, [], _, Y', _, hY', h => by
      simp only [pairToks, List.nil_append, List.cons_append] at h
      exact ((hY' (Tok.bit p.1) (by simp [← h])) trivial).elim
  | p :: k, q :: k', Y, Y', hY, hY', h => by
      simp only [pairToks, List.cons_append, List.cons.injEq, Tok.bit.injEq] at h
      obtain ⟨h1, h2, h⟩ := h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' Y Y' hY hY' h
      exact ⟨by rw [Prod.ext h1 h2, hk], hYY⟩

theorem head_S_notBit (st : Bool) (Y : List Tok) :
    ∀ t, (Tok.S st :: Y).head? = some t → ¬ IsBit t := by
  intro t ht
  simp only [List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

/-- `CB` followed by an `S` starts with an `S`. -/
theorem cbShape_append_S (cb : List (List (Bool × Bool))) (Z : List Tok) :
    ∃ Y, cbShape cb ++ (.S false :: Z) = .S false :: Y := by
  cases cb with
  | nil => exact ⟨Z, rfl⟩
  | cons k ks => exact ⟨pairToks k ++ cbShape ks ++ .S false :: Z, by simp [cbShape]⟩

theorem cbShape_cancel : ∀ (cb cb' : List (List (Bool × Bool))) (X X' : List Tok),
    cbShape cb ++ (.S false :: .B false false :: X) = cbShape cb' ++
        (.S false :: .B false false :: X') →
      cb = cb' ∧ X = X'
  | [], [], _, _, h => ⟨rfl, by simpa [cbShape] using h⟩
  | [], k :: ks, X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X')
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, [], X, X', h => by
      exfalso
      simp only [cbShape, List.nil_append, List.cons_append, List.cons.injEq, eq_self_iff_true,
          true_and] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      rw [List.append_assoc, hY] at h
      cases k with
      | nil => simp [pairToks] at h
      | cons p k => simp [pairToks] at h
  | k :: ks, k' :: ks', X, X', h => by
      simp only [cbShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
          List.append_assoc] at h
      obtain ⟨Y, hY⟩ := cbShape_append_S ks (.B false false :: X)
      obtain ⟨Y', hY'⟩ := cbShape_append_S ks' (.B false false :: X')
      rw [hY, hY'] at h
      obtain ⟨hk, hYY⟩ := pairToks_cancel k k' _ _ (head_S_notBit _ _) (head_S_notBit _ _) h
      rw [← hY, ← hY'] at hYY
      obtain ⟨hks, hX⟩ := cbShape_cancel ks ks' X X' hYY
      exact ⟨by rw [hk, hks], hX⟩

/-- Records followed by an `S` start with a `B` or an `S`, never a flag. -/
theorem recsShape_head (c : Content) (r k : ℕ) (Y : List Tok) :
    ∀ t, (recsShape c r k ++ (.S false :: Y)).head? = some t → ¬ IsF t := by
  intro t ht
  cases k with
  | zero =>
      simp only [recsShape, List.nil_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id
  | succ k =>
      simp only [recsShape, recShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
      subst ht; exact id

theorem flagShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : flagShape ms ++ Y = flagShape ms' ++ Y') : ms = ms' ∧ Y = Y' :=
  map_append_cancel (fun m => Tok.F m false false)
    (fun a b hab => by simpa using hab) IsF (fun _ => trivial) ms ms' Y Y' hY hY' h

theorem segShape_cancel (ms ms' : List Mark) (Y Y' : List Tok)
    (hY : ∀ t, Y.head? = some t → ¬ IsF t) (hY' : ∀ t, Y'.head? = some t → ¬ IsF t)
    (h : segShape ms ++ Y = segShape ms' ++ Y') : ms = ms' ∧ Y = Y' := by
  simp only [segShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and] at h
  exact flagShape_cancel ms ms' Y Y' hY hY' h

theorem segShape_head (ms : List Mark) (Y : List Tok) :
    ∀ t, (segShape ms ++ Y).head? = some t → ¬ IsF t := by
  intro t ht
  simp only [segShape, List.cons_append, List.head?_cons, Option.some.injEq] at ht
  subst ht; exact id

theorem recsShape_cancel {c c' : Content} : ∀ (r k k' : ℕ) (Y Y' : List Tok),
    recsShape c r k ++ (.S false :: Y) = recsShape c' r k' ++ (.S false :: Y') →
      k = k' ∧ (∀ i s, r ≤ i → i < r + k → c.tab i s = c'.tab i s) ∧ Y = Y'
  | _, 0, 0, _, _, h => ⟨rfl, fun _ _ h1 h2 => by omega, by simpa [recsShape] using h⟩
  | _, 0, k' + 1, _, _, h => by simp [recsShape, recShape] at h
  | _, k + 1, 0, _, _, h => by simp [recsShape, recShape] at h
  | r, k + 1, k' + 1, Y, Y', h => by
      simp only [recsShape, recShape, List.cons_append, List.cons.injEq, eq_self_iff_true, true_and,
        List.append_assoc] at h
      obtain ⟨h0, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h1, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h2, h⟩ := segShape_cancel _ _ _ _ (segShape_head _ _) (segShape_head _ _) h
      obtain ⟨h3, h⟩ := segShape_cancel _ _ _ _ (recsShape_head _ _ _ _)
        (recsShape_head _ _ _ _) h
      obtain ⟨hk, ht, hY⟩ := recsShape_cancel (r + 1) k k' Y Y' h
      refine ⟨by rw [hk], fun i s hi1 hi2 => ?_, hY⟩
      rcases Nat.lt_or_ge r i with hri | hri
      · exact ht i s (by omega) (by omega)
      · obtain rfl : i = r := by omega
        fin_cases s
        · exact h0
        · exact h1
        · exact h2
        · exact h3

/-- **RenderFields** (`docs/r5-transport-proof.md` §1.7): the bit row of a render determines the
rendered fields of its content, in particular the record count. -/
theorem render_fields_injective (c c' : Content) (mk mk' : Marks)
    (h : bits (render c mk) = bits (render c' mk')) : RenderedEq c c' := by
  have hs := shape_eq_of_toks (toks_eq_of_bits h)
  rw [shape_render, shape_render] at hs
  simp only [renderShape, List.cons.injEq, Tok.D.injEq] at hs
  obtain ⟨hd1, hd2, hs⟩ := hs
  obtain ⟨hcb, hs⟩ := cbShape_cancel _ _ _ _ hs
  obtain ⟨hn, ht, hs⟩ := recsShape_cancel 1 c.n c'.n _ _ hs
  obtain ⟨hp, -⟩ := map_append_cancel Tok.bit (fun a b hab => by simpa using hab) IsBit
    (fun _ => trivial) c.probe c'.probe _ _ (head_S_notBit _ _) (head_S_notBit _ _) hs
  exact ⟨hn, Prod.ext hd1 hd2, hcb, hp, fun r s h1 h2 => ht r s h1 (by omega)⟩

/-- Split a token equation at pieces of equal shape. -/
theorem toks_split {A B A' B' : List Sym} (h : toks (A ++ B) = toks (A' ++ B'))
    (hs : shape A = shape A') : toks A = toks A' ∧ toks B = toks B' := by
  rw [toks_append, toks_append] at h
  exact List.append_inj h (by rw [length_toks, length_toks, hs])

theorem recsFrom_add (c : Content) (mk : Marks) : ∀ (r a b : ℕ),
    recsFrom c mk r (a + b) = recsFrom c mk r a ++ recsFrom c mk (r + a) b
  | r, 0, b => by simp [recsFrom]
  | r, a + 1, b => by
      rw [show a + 1 + b = (a + b) + 1 by omega, recsFrom_succ, recsFrom_succ,
        recsFrom_add c mk (r + 1) a b, List.append_assoc, show r + 1 + a = r + (a + 1) by omega]

/-- Equal chunk lists of one record under two mark sets give equal chunk lists of each segment. -/
theorem segToks_of_recToks (c : Content) (mk mk' : Marks) (r : ℕ)
    (h : toks (recSyms c mk r) = toks (recSyms c mk' r)) (s : Fin 4) :
    toks (segSyms c mk.live mk.em mk.t r s) = toks (segSyms c mk'.live mk'.em mk'.t r s) := by
  simp only [recSyms, segsOf, toks_cons, List.append_assoc] at h
  have h := (List.append_inj h rfl).2
  have e : ∀ s : Fin 4, shape (segSyms c mk.live mk.em mk.t r s) =
      shape (segSyms c mk'.live mk'.em mk'.t r s) := fun s => by
    rw [shape_segSyms, shape_segSyms]
  obtain ⟨h0, h⟩ := toks_split h (e 0)
  obtain ⟨h1, h⟩ := toks_split h (e 1)
  obtain ⟨h2, h3⟩ := toks_split h (e 2)
  fin_cases s
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- In the LIVE segment, a T mark at ordinal `j` is seen at the same ordinal under the other
marks. -/
theorem flag_t_of_toks {em em' t' : Option ℕ} {L' : Bool} {j : ℕ} :
    ∀ (i : ℕ) (ms : List Mark),
      toks (flagSyms true em (some j) i ms) = toks (flagSyms L' em' t' i ms) →
        i ≤ j → j < i + ms.length → L' = true ∧ t' = some j
  | _, [], _, h1, h2 => by simp at h2; omega
  | i, m :: ms, h, h1, h2 => by
      rw [flagSyms, flagSyms, toks_cons, toks_cons] at h
      obtain ⟨hh, h⟩ := List.append_inj h rfl
      simp only [symToks] at hh
      injection hh with hh _
      injection hh with _ _ ht
      rcases Nat.lt_or_ge i j with hij | hij
      · exact flag_t_of_toks (i + 1) ms h (by omega) (by simp at h2; omega)
      · obtain rfl : i = j := by omega
        have e : (L' && decide (t' = some i)) = true := by simpa using ht.symm
        simpa using e

/-- **RenderMarks, general marks.** If `mk` has LIVE at a real record `lv` and T at an ordinal
of that segment, any `mk'` with the same bit row of the same content has the same LIVE and T. -/
theorem live_t_of_bits {c : Content} {mk mk' : Marks} {lv : ℕ × Fin 4} {j : ℕ}
    (h : bits (render c mk) = bits (render c mk')) (hl : mk.live = some lv) (ht : mk.t = some j)
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    mk'.live = some lv ∧ mk'.t = some j := by
  have h := toks_eq_of_bits h
  have hsplit : ∀ m : Marks, render c m = (preSyms c m ++ (Sym.B (decide (m.bstar = some 0))
      (decide (m.bdag = some 0)) :: recsFrom c m 1 (lv.1 - 1))) ++
      (recSyms c m lv.1 ++ (recsFrom c m (lv.1 + 1) (c.n - lv.1) ++ postSyms c)) := by
    intro m
    have e : recsFrom c m 1 c.n = recsFrom c m 1 (lv.1 - 1) ++
        (recSyms c m lv.1 ++ recsFrom c m (lv.1 + 1) (c.n - lv.1)) := by
      have := recsFrom_add c m 1 (lv.1 - 1) ((c.n - lv.1) + 1)
      rw [show lv.1 - 1 + ((c.n - lv.1) + 1) = c.n by omega,
        show 1 + (lv.1 - 1) = lv.1 by omega, recsFrom_succ] at this
      exact this
    rw [render, e]
    simp only [List.append_assoc, List.cons_append]
  rw [hsplit, hsplit] at h
  have hA : shape (preSyms c mk ++ (Sym.B (decide (mk.bstar = some 0))
      (decide (mk.bdag = some 0)) :: recsFrom c mk 1 (lv.1 - 1))) =
      shape (preSyms c mk' ++ (Sym.B (decide (mk'.bstar = some 0))
      (decide (mk'.bdag = some 0)) :: recsFrom c mk' 1 (lv.1 - 1))) := by
    rw [shape_append, shape_append, shape_preSyms, shape_preSyms, shape_cons, shape_cons,
      shape_recsFrom, shape_recsFrom]
    rfl
  obtain ⟨-, h⟩ := toks_split h hA
  obtain ⟨h, -⟩ := toks_split h (by rw [shape_recSyms, shape_recSyms])
  have hseg := segToks_of_recToks c mk mk' lv.1 h lv.2
  rw [segSyms, segSyms, toks_cons, toks_cons] at hseg
  obtain ⟨hh, hseg⟩ := List.append_inj hseg rfl
  simp only [symToks] at hh
  injection hh with hh _
  injection hh with hlv
  have e1 : decide (mk.live = some (lv.1, lv.2)) = true := by simp [hl]
  have hlv' : mk'.live = some lv := by
    rw [hlv] at e1
    simpa using e1
  refine ⟨hlv', ?_⟩
  rw [ht, decide_eq_true (by simp [hl] : mk.live = some (lv.1, lv.2))] at hseg
  exact (flag_t_of_toks 0 _ hseg (Nat.zero_le _) (by omega)).2

/-- **RenderMarks** (`docs/r5-transport-proof.md` §1.7): equal bit rows of two `stage … 0`
renders, with the first side's LIVE record and T ordinal in range, have the same LIVE position and
T ordinal. -/
theorem render_stage_marks {c c' : Content} {lv lv' : ℕ × Fin 4} {j j' : ℕ}
    (h : bits (render c (stage lv j c.n 0)) = bits (render c' (stage lv' j' c'.n 0)))
    (h1 : 1 ≤ lv.1) (h2 : lv.1 ≤ c.n) (h3 : j < (c.tab lv.1 lv.2).length) :
    lv = lv' ∧ j = j' := by
  have hc := render_fields_injective _ _ _ _ h
  rw [← render_congr hc] at h
  have hst : ∀ (l : ℕ × Fin 4) (i m : ℕ), stage l i m 0 =
      ⟨none, some 0, none, some l, some 0, some i⟩ := by
    intro l i m
    simp [stage, cursorMarks]
  obtain ⟨hl, ht⟩ := live_t_of_bits h (by rw [hst]) (by rw [hst]) h1 h2 h3
  rw [hst] at hl ht
  exact ⟨(Option.some.inj hl).symm, (Option.some.inj ht).symm⟩

end Tile.Construction.Transport.RenderFields



end

-- source: Tile.Construction.Select.ReachTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.ReachTable

open Tile.Construction.Select.Select

theorem getD_drop_two (os : List (List (Bool × ℕ))) (m : ℕ) :
    (os.drop 2).getD m [] = os.getD (m + 2) [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  omega

end Tile.Construction.Select.ReachTable



end

-- source: Tile.Construction.Passes.Fan.HeadPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Prefix.PolylineAdjacency

theorem axisSegment_eq (a b : Pt) :
    axisSegment a b = Tile.Construction.Prefix.Guide.axisSegment a b := rfl

theorem polyline_eq (xs : List Pt) :
    polyline xs = Tile.Construction.Prefix.Guide.polyline xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [polyline, Tile.Construction.Prefix.Guide.polyline,
        axisSegment_eq, ih]

theorem q6_polyline_flatMap (xs : List Pt) :
    Tile.Construction.Prefix.Guide.polyline xs =
      match xs with
      | [] => []
      | a :: _ => a :: (xs.zip xs.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [Tile.Construction.Prefix.Guide.polyline, ih]
      simp

/-- The source waypoint expansion, with each segment excluding its starting
corner and including its endpoint. -/
theorem headPoints_eq_segments :
    headPoints (-1) = [((-1,8,6) : Pt)] ++
      headSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [headPoints]
  change polyline headCorners = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

end Tile.Construction.Passes.Fan.HeadPolyline



end

-- source: Tile.Construction.Passes.Fan.HeadSegments
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadSegments

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Prefix.PolylineAdjacency

theorem ptPos_injective :
    Function.Injective (fun q : Pt => pos q.1 q.2.1 q.2.2) := by
  intro a b h
  apply Prod.ext
  · have hx := congrFun h 0
    simpa [pos] using hx
  · apply Prod.ext
    · have hy := congrFun h 1
      simpa [pos] using hy
    · have hz := congrFun h 2
      simpa [pos] using hz

end Tile.Construction.Passes.Fan.HeadSegments



end

-- source: Tile.Construction.Passes.Fan.HeadForkSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadForkSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Passes.Fan.HeadLocal

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem gatePosition_eq (k : Bay) :
    gatePosition k = pos (-1) 18 (-(21 * (k.val : Int))) := by
  fin_cases k <;> decide +kernel

theorem gatePoint_not_headPoints (k : Bay) :
    gatePoint k ∉ headPoints (-1) := by
  rw [headPoints_eq_segments]
  simp only [List.singleton_append,List.mem_cons,List.mem_flatMap,
    List.mem_nil_iff,or_false,not_or]
  constructor
  · fin_cases k <;> decide +kernel
  · intro h
    obtain ⟨ab,hab,hseg⟩ := h
    have hfresh : ∀ ab ∈ headSegments,
        gatePoint k ∉ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
      fin_cases k <;> decide +kernel
    exact (hfresh ab hab) hseg

end Tile.Construction.Passes.Fan.HeadForkSteps



end

-- source: Tile.Construction.Passes.Fan.HeadConsumer
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadConsumer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadRanges

open Tile.Construction.Passes.Fan.HeadForkSteps

theorem gatePosition_ne_headPosition (k : Bay)
    (i : Fin (headPoints (-1)).length) :
    gatePosition k ≠ headPosition i := by
  intro h
  have hp : gatePoint k = point (headPoints (-1)) i := by
    apply ptPos_injective
    simpa [gatePoint,gatePosition_eq,headPosition] using h
  exact gatePoint_not_headPoints k (by
    rw [hp]
    exact List.getElem_mem i.isLt)

end Tile.Construction.Passes.Fan.HeadConsumer



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem detRow_spec {mask : Nat} {row : List (Bool × Nat)} (h : detRow mask row = true) :
    ∃ o, row = [o] ∧ mask.testBit o.2 = true := by
  rcases row with _ | ⟨o, _ | ⟨o', rest⟩⟩
  · simp [detRow] at h
  · exact ⟨o, rfl, h⟩
  · simp [detRow] at h

theorem detFrom_sound (mask n : Nat) :
    ∀ (ks : List Nat) (rows : List (List (Bool × Nat))) (i : Nat),
      detFrom mask n i ks rows = true → ∀ j, mask.testBit (i + j) = true → 4 ≤ ks.getD j 0 →
        i + j < n ∧ ∀ b : Bool, ∃ o, rows.getD (2 * j + b.toNat) [] = [o] ∧
          mask.testBit o.2 = true
  | [], _, _, _, j, _, hk => by simp at hk
  | k :: ks, rows, i, h, j, hm, hk => by
    simp only [detFrom, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨h0, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hm
      simp only [List.getD_cons_zero] at hk
      rcases h0 with (hn | hn) | ⟨⟨hi, hr0⟩, hr1⟩
      · rw [hm] at hn; cases hn
      · omega
      · refine ⟨by omega, fun b => ?_⟩
        cases b
        · simpa using detRow_spec hr0
        · simpa using detRow_spec hr1
    | succ j =>
      simp only [List.getD_cons_succ] at hk
      obtain ⟨hlt, hb⟩ := detFrom_sound mask n ks (rows.drop 2) (i + 1) hrest j
        (by rw [show i + 1 + j = i + (j + 1) by omega]; exact hm) hk
      refine ⟨by omega, fun b => ?_⟩
      obtain ⟨o, ho, hmo⟩ := hb b
      refine ⟨o, ?_, hmo⟩
      rw [Tile.Construction.Select.ReachTable.getD_drop_two] at ho
      rw [show 2 * (j + 1) + b.toNat = 2 * j + b.toNat + 2 by omega]
      exact ho

theorem det_sound {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) :
    s < D.n ∧ ∀ b : Bool, ∃ o, D.opts s b = [o] ∧ mask.testBit o.2 = true := by
  have hk' : 4 ≤ D.keyTable.getD s 0 := hk
  obtain ⟨hn, hb⟩ := detFrom_sound mask D.n D.keyTable D.optTable 0 h s
    (by simpa using hm) hk'
  exact ⟨by simpa using hn, fun b => by simpa [Data.opts] using hb b⟩

theorem pick_of_single {D : Data} {s : Nat} {b : Bool} {o : Bool × Nat}
    (h : D.opts s b = [o]) : D.pick s b false = o := by
  rw [pick_false, h]; rfl

theorem path_scan {D : Data} {mask : Nat} (h : detCheck D mask = true) {s t : Nat}
    {input out : List Bool} (p : OutputPath D s input out t) :
    mask.testBit s = true → D.tableScan s (lift input) = (t, out) ∧ mask.testBit t = true := by
  induction p with
  | nil s => exact fun hm => ⟨rfl, hm⟩
  | cons s b bs out t r hr hs hb hk _ ih =>
    intro hm
    obtain ⟨-, hdet⟩ := det_sound h hm hk
    obtain ⟨o, ho, hmo⟩ := hdet b
    have hro : (r.bp, r.t) = o := by
      have hmem := ((D.mem_rows r).mp hr).2
      rw [hs, hb, ho] at hmem
      simpa using hmem
    have hmt : mask.testBit r.t = true := by rw [← hro] at hmo; exact hmo
    obtain ⟨hscan, hmT⟩ := ih hmt
    refine ⟨?_, hmT⟩
    simp only [lift_cons, Data.tableScan, pick_of_single ho, ← hro, hscan]

theorem row_det {D : Data} {mask : Nat} (h : detCheck D mask = true) {s : Nat}
    (hm : mask.testBit s = true) (hk : 4 ≤ D.keyOf s) {r : Row} (hr : r ∈ D.rows)
    (hs : r.s = s) : (r.bp, r.t) = D.pick s r.b false := by
  obtain ⟨-, hdet⟩ := det_sound h hm hk
  obtain ⟨o, ho, -⟩ := hdet r.b
  have hmem := ((D.mem_rows r).mp hr).2
  rw [hs, ho] at hmem
  rw [pick_of_single ho]
  simpa using hmem

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Transport.TrunkTraces
section

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

end Columns

section Root

variable (root : Root)

theorem phaseExit_key (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).key = root.phaseKey phase.val := by
  dsimp only [phaseExit, scanExit]

theorem phaseExit_trace (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).trace = phaseTrace root phase (phaseExit root phase).column := by
  dsimp only [phaseExit, scanExit, phaseTrace]

theorem phaseExit_column (phase : Fin (root.content.n + 1)) :
    (phaseExit root phase).column.val + 1 = (root.phaseWord phase.val).bits.length :=
  (phaseExit root phase).final

end Root

end Tile.Construction.Transport.TrunkTraces



end

-- source: Tile.Construction.Transport.WitnessTransport
section

set_option autoImplicit false

namespace Tile.Construction.Transport.WitnessTransport

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {block : Position 2} {target : TileType 2 (GluePort code.Label)}

/-- **ReprDecode.** A witness in a state is the exact represented value of its block. -/
theorem _root_.Tile.Construction.Prefix.DecoderWitness.ExactDecoderWitness.represented_eq
    {st : (simulator code hcode hseed).State}
    (w : ExactDecoderWitness code hcode hseed st block target) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice st.1
        block = some target := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  exact w.decode

end

end Tile.Construction.Transport.WitnessTransport



end

-- source: Tile.Construction.Align.PaceDeterminism
section

set_option autoImplicit false

namespace Tile.Construction.Align.PaceDeterminism

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Align.Chain (sideTable)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root SourcePiece)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- `alpaCheck` reads only `n`, the machine tables and the two header states of the table. -/
theorem alpaCheck_congr {T T' : BFTable} (hn : T.data.n = T'.data.n)
    (hk : T.data.keyTable = T'.data.keyTable) (ho : T.data.optTable = T'.data.optTable)
    (ha : T.alignStart = T'.alignStart) (hp : T.paceStart = T'.paceStart) :
    alpaCheck (recTree T.data) T = alpaCheck (recTree T'.data) T' := by
  unfold alpaCheck detAt detCheck recTree
  rw [hn, hk, ho, ha, hp]

theorem check_0e : alpaCheck (recTree BF.data) (sideTable 0 false) = true := by decide +kernel

/-- The parity-`o` table of each side has the machine tables and header states of the
parity-`e` table of that side. -/
theorem check_0o : alpaCheck (recTree BF0o.data) (sideTable 0 true) = true :=
  (alpaCheck_congr (T := sideTable 0 true) (T' := sideTable 0 false) rfl rfl rfl rfl rfl).trans
    check_0e

theorem check_1e : alpaCheck (recTree BF1e.data) (sideTable 1 false) = true := by decide +kernel

theorem check_1o : alpaCheck (recTree BF1o.data) (sideTable 1 true) = true :=
  (alpaCheck_congr (T := sideTable 1 true) (T' := sideTable 1 false) rfl rfl rfl rfl rfl).trans
    check_1e

theorem check_2e : alpaCheck (recTree BF2e.data) (sideTable 2 false) = true := by decide +kernel

theorem check_2o : alpaCheck (recTree BF2o.data) (sideTable 2 true) = true :=
  (alpaCheck_congr (T := sideTable 2 true) (T' := sideTable 2 false) rfl rfl rfl rfl rfl).trans
    check_2e

theorem check_3e : alpaCheck (recTree BF3e.data) (sideTable 3 false) = true := by decide +kernel

theorem check_3o : alpaCheck (recTree BF3o.data) (sideTable 3 true) = true :=
  (alpaCheck_congr (T := sideTable 3 true) (T' := sideTable 3 false) rfl rfl rfl rfl rfl).trans
    check_3e

theorem sideTable_alpa (side : Fin 4) (odd : Bool) :
    alpaCheck (recTree (sideTable side odd).data) (sideTable side odd) = true := by
  fin_cases side <;> cases odd
  exacts [check_0e, check_0o, check_1e, check_1o, check_2e, check_2o, check_3e, check_3o]

theorem detAt_spec {t : Tile.Checker.IndexTree.T Rec} {D : Data} {s : Nat}
    (h : detAt t D s = true) : ∃ mask : Nat, detCheck D mask = true ∧ mask.testBit s = true := by
  unfold detAt at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, h.1, h.2⟩

theorem alpa_spec {t : Tile.Checker.IndexTree.T Rec} {T : BFTable} (h : alpaCheck t T = true) :
    detAt t T.data T.alignStart = true ∧ detAt t T.data T.paceStart = true := by
  unfold alpaCheck at h
  rw [Bool.and_eq_true] at h
  exact h

theorem phaseStart_cases (T : BFTable) (j i : Nat) :
    (T.phaseStart j i).val = T.alignStart ∨ (T.phaseStart j i).val = T.paceStart := by
  unfold BFTable.phaseStart
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every phase start of a root has a deterministic active closure. -/
theorem phaseStart_det (root : Root) (phase : Nat) :
    ∃ mask : Nat,
      detCheck (sideTable root.side (root.phaseParity phase)).data mask = true ∧
        mask.testBit (root.phaseStart phase) = true := by
  obtain ⟨ha, hp⟩ := alpa_spec (sideTable_alpa root.side (root.phaseParity phase))
  have e : root.phaseStart phase =
      ((sideTable root.side (root.phaseParity phase)).phaseStart root.chosen.val phase).val := rfl
  rw [e]
  rcases phaseStart_cases (sideTable root.side (root.phaseParity phase)) root.chosen.val phase
    with hs | hs
  · rw [hs]; exact detAt_spec ha
  · rw [hs]; exact detAt_spec hp

theorem row_ext {r r' : Row} (hs : r.s = r'.s) (hb : r.b = r'.b)
    (h : (r.bp, r.t) = (r'.bp, r'.t)) : r = r' := by
  cases r; cases r'
  simp only [Prod.mk.injEq] at h
  simp_all

/-- **Every installed column trace of a phase of a root has the canonical row.** -/
theorem column_row (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c) :
    tr.row = (phaseTrace root phase c).row := by
  have hM := Tile.Construction.Transport.TrunkTraces.sideTable_machine root.side
      (root.phaseParity phase.val)
  obtain ⟨mask, hdet, hm⟩ := phaseStart_det root phase.val
  have p := hM.outputPath tr.path
  obtain ⟨hscan, hmT⟩ := path_scan hdet p hm
  have hrun := Tile.Construction.Transport.TrunkTraces.phase_run root phase
  have hdrop := Tile.Construction.Transport.TrunkTraces.scanRun_drop hrun c.val
  rw [List.drop_eq_getElem_cons c.isLt, hscan] at hdrop
  have hk : 4 ≤ (sideTable root.side (root.phaseParity phase.val)).data.keyOf tr.state :=
    hdrop.2.1
  have hr := hM.rows_eq ▸ tr.row_mem
  have hdet' := row_det hdet hmT hk hr tr.source_eq
  have hfst : (sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val)) =
      (tr.state, tr.writtenPrefix) := hscan
  have hst : ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
      (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 =
      tr.state := by rw [hfst]
  have hcs : (phaseTrace root phase c).row.s =
      ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
        (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1 := rfl
  have hcan : ((phaseTrace root phase c).row.bp, (phaseTrace root phase c).row.t) =
      (sideTable root.side (root.phaseParity phase.val)).data.pick
        ((sideTable root.side (root.phaseParity phase.val)).data.tableScan
          (root.phaseStart phase.val) (lift ((root.phaseWord phase.val).bits.take c.val))).1
        ((root.phaseWord phase.val).bits[c.val]'c.isLt) false := rfl
  apply row_ext
  · rw [hcs, hst]
    exact tr.source_eq
  · exact tr.read_eq
  · rw [hdet', hcan, hst, tr.read_eq]

/-- Every installed exit of a phase sits at the canonical final column. -/
theorem exit_column (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.column = (phaseExit root phase).column := by
  apply Fin.ext
  have h1 := ex.final
  have h2 := Tile.Construction.Transport.TrunkTraces.phaseExit_column root phase
  omega

/-- **Every installed exit of a phase has the canonical final row.** -/
theorem exit_row (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) :
    ex.trace.row = (phaseExit root phase).trace.row := by
  rw [column_row root phase ex.column ex.trace,
      Tile.Construction.Transport.TrunkTraces.phaseExit_trace,
    exit_column root phase ex]

theorem station_moves (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : CbpColumn root.side (root.phaseParity phase.val) (root.phaseStart phase.val)
      (root.phaseWord phase.val).bits c) :
    (SourcePiece.cbpStation root phase c tr).moves =
      (SourcePiece.cbpStation root phase c (phaseTrace root phase c)).moves := by
  simp only [SourcePiece.moves]
  rw [column_row root phase c tr]

theorem extra_moves (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    (SourcePiece.cbpExtra root phase ex key).moves =
      (SourcePiece.cbpExtra root phase (phaseExit root phase) rfl).moves := by
  simp only [SourcePiece.moves, CbpExit.extraMoves]
  rw [exit_row root phase ex, exit_column root phase ex]

theorem return_moves (root : Root) (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    (SourcePiece.cbpReturn root phase ex key).moves =
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves := by
  simp only [SourcePiece.moves, CbpExit.returnMoves]
  rw [key, Tile.Construction.Transport.TrunkTraces.phaseExit_key]

end Tile.Construction.Align.PaceDeterminism



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- Every local SELECT station edge keeps the input word, side, parity and frame, and either
advances one slot in the same column or enters the first slot of the next column. -/
theorem stationEdge_facts {before after : SelectStationRole}
    (edge : SelectStationEdge before after) :
    before.word = after.word ∧ before.side = after.side ∧ before.odd = after.odd ∧
      before.frame = after.frame ∧
      ((after.slot.val = before.slot.val + 1 ∧ after.column.val = before.column.val) ∨
        (after.slot.val = 0 ∧ after.column.val = before.column.val + 1 ∧
          before.slot.val + 1 = ((Tile.Construction.Passes.Out.OutgoingSource.cbpData before.side
              before.odd).slots
            before.trace.row.b before.trace.row.bp).length)) :=
  match edge with
  | .serial _ _ word side odd frame column _ _ _ next =>
      ⟨word, side, odd, frame, Or.inl ⟨next, column.symm⟩⟩
  | .pending _ _ refinement next =>
      ⟨refinement.1, refinement.2.1, refinement.2.2.1, refinement.2.2.2.1,
        Or.inl ⟨next, refinement.2.2.2.2.1.symm⟩⟩
  | .nextColumn _ _ word side odd frame last first column _ _ =>
      ⟨word, side, odd, frame, Or.inr ⟨first, column, last⟩⟩

/-- **Every registered SELECT station has a receiver C′/D′ ancestor** whose SELECT data it
carries. -/
theorem select_station_ancestor (ancestry : AuthenticatedAncestry raw) :
    ∀ (child : history.NonseedOccurrence) (role : SelectStationRole)
      (choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      (ancestry.registration child).source = .selectStation role choice →
      ∃ (src : history.NonseedOccurrence) (context : ReceiverContext code)
        (index : Fin (context.cdMoves hcode hseed).length),
        Anc raw src child ∧ (ancestry.registration src).source = .receiver context (.cd index) ∧
        role.word = context.selectWord ∧ role.side = context.selectSide ∧ role.odd = false ∧
        role.frame = context.selectFrame hcode hseed := by
  intro child
  induction hn : history.rank child using Nat.strong_induction_on generalizing child with
  | _ n ih =>
  intro role choice hsrc
  rcases ancestry.source_edge child with hinit | ⟨parent, href, hedge⟩
  · rw [hsrc] at hinit
    simp only [AuthSource.Initial] at hinit
  · have hpc : ParentOf raw parent child := href
    have hlt := parentOf_rank_lt hpc
    rw [hsrc] at hedge
    generalize hps : (ancestry.registration parent).source = ps at hedge
    cases hedge with
    | receiverSelect context index _ _ word side parity frame =>
        exact ⟨parent, context, index, Relation.ReflTransGen.single hpc, hps, word, side,
          parity, frame⟩
    | selectStation before _ oldChoice _ edge =>
        rw [← hn] at ih
        obtain ⟨hw, hs, ho, hf, -⟩ := stationEdge_facts edge
        obtain ⟨src, context, index, hanc, hreg, hw', hs', ho', hf'⟩ :=
          ih _ hlt parent rfl before oldChoice hps
        exact ⟨src, context, index, hanc.tail hpc, hreg, hw.symm.trans hw', hs.symm.trans hs',
          ho.symm.trans ho', hf.symm.trans hf'⟩

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Progress.CaseClaimNoEntry
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseClaimNoEntry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Seed.Interior

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The centre depends only on the receiver block. -/
theorem centre_eq {c₁ c₂ : ReceiverContext code} (h : c₁.receiver = c₂.receiver) :
    c₁.centre hcode hseed = c₂.centre hcode hseed := by
  unfold ReceiverContext.centre
  rw [h]

end

end Tile.Construction.Progress.CaseClaimNoEntry



end

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

/-- **RootCanon.** A dispatch root whose word is the live exit output of SELECT on the seed-counter
input `rowWord dig (seedCB n) (seedProbe n) p s` renders like `codeContent dig (seedCB n)
(seedProbe n)`, has LIVE `(p, s)`, and its chosen record is the exit's T ordinal. -/
theorem rootContent_of_output (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
    {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4} {odd : Bool}
    (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd 3)
        (hodd : odd = false)
    (dig : Bool × Bool) (p : ℕ) (s : Fin 4) (hp : 1 ≤ p ∧ p ≤ code.tiles.length)
    (hw : word.bits = Tile.Construction.Select.Payload.rowWord code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) p s)
    (hρ : ρ.word.bits = exit.output) :
    Tile.Construction.Transport.RenderFields.RenderedEq ρ.content
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) ∧
      ρ.live = (p, s) ∧
      exit.output = true :: Tile.Construction.Select.SiteIndex.bits (render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
              (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (p, s) ρ.chosen.val code.tiles.length
            0)) := by
  have hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) :=
    Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  obtain ⟨j, hj, hout⟩ := select_exit_output code hcode exit hodd dig _ _ p s hp hfr hw
  have h := ρ.word_eq
  rw [hρ, hout] at h
  have h' := List.cons.inj h |>.2
  have hc := Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ h'
  obtain ⟨hlv, hjc⟩ := Tile.Construction.Transport.RenderFields.render_stage_marks h' hp.1 hp.2 hj
  refine ⟨hc.symm, hlv.symm, ?_⟩
  rw [hout, hjc]

end Tile.Construction.Select.Output



end

-- source: Tile.Construction.Labels.ForeignIntakeCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

include hcode in
/-- Canonical inventory records identify their index under the original
code validity condition; no uniqueness of raw tile encodings is assumed. -/
theorem recTile_injective (a b : Nat)
    (ha : 1≤a ∧ a≤code.tiles.length) (hb : 1≤b ∧ b≤code.tiles.length)
    (h : Tile.Construction.Select.CarriedWordSelection.recTile code a
        ha=Tile.Construction.Select.CarriedWordSelection.recTile code b hb) : a=b := by
  have he : (code.tiles.map code.decodeTile)[a-1]'(by simp only [List.length_map]; omega) =
      (code.tiles.map code.decodeTile)[b-1]'(by simp only [List.length_map]; omega) := by
    simpa only [List.getElem_map,Tile.Construction.Select.CarriedWordSelection.recTile,
        Tile.Construction.Encoding.SideEncoder.tileAt] using h
  have hi := (List.Nodup.getElem_inj_iff hcode.tiles_nodup).mp he
  omega

end

end Tile.Construction.Labels.ForeignIntakeCoupling



end

-- source: Tile.Construction.Intake.ProspectiveWordCoupling
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProspectiveWordCoupling

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- Actual claims at one receiver centre have the same complete context,
including in an omega history. -/
theorem claim_context_unique_any
    {history : SourceHistory code hcode hseed G} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {q₁ q₂ : history.NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code}
    (h₁ : (ancestry.registration q₁).source=.receiver c₁ .claim)
    (h₂ : (ancestry.registration q₂).source=.receiver c₂ .claim)
    (hr : c₁.receiver=c₂.receiver) : c₁=c₂ := by
  have n₁ := (ancestry.registration q₁).node_eq
  have n₂ := (ancestry.registration q₂).node_eq
  rw [h₁] at n₁
  rw [h₂] at n₂
  have p₁ := congrArg Prod.fst n₁
  have p₂ := congrArg Prod.fst n₂
  simp only [AuthSource.move,ReceiverRole.move] at p₁ p₂
  have hq : q₁=q₂ := Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position history
    (p₁.symm.trans ((Tile.Construction.Progress.CaseClaimNoEntry.centre_eq hr).trans p₂))
  subst hq
  rw [h₁] at h₂
  exact (AuthSource.receiver.inj h₂).1

end

end Tile.Construction.Intake.ProspectiveWordCoupling



end

-- source: Tile.Construction.Dispatch.OriginalDispatchProgram
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OriginalDispatchProgram

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

/-- The existing authenticated SELECT and receiver-claim ancestry fixes the
actual original physical dispatch program at the prospective sender. -/
theorem registered_prospective_original_program
    (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (src : cert.history.NonseedOccurrence)
    (d : Dispatch.Occurrence)
    (hreg : (cert.ancestry.registration src).source = .dispatch d)
    (howner : d.source.root.word.sender = sel.root.word.sender) :
    d.source.root.word.bits = sel.root.word.bits ∧
    d.source.root.side = sel.root.side ∧
    d.source.root.parity = sel.root.parity ∧
    d.source.root.frame = sel.root.frame := by
  let ρ : Dispatch.Root := d.source.root

  -- The *registered* root retains a real selected station, last return,
  -- same-word binding, and full root-output equality.
  have hbind :
      SelectedRootBinding cert.ancestry.registration src ρ :=
    cert.ancestry.selected_root src d hreg
  obtain ⟨chosenOcc, terminalOcc, aRole, aFinal, lastChoice,
      hselected, hselectedEarlier, hterminalEarlier,
      hselectReg, hreturnReg, htakeA,
      hroleFinal, htakePrefixA, houtputA, hextra, hlast,
      hroleSender, hroleSide, hrest⟩ := hbind
  rcases hrest with
    ⟨hroleParity, hroleFrame, hfinalSide, hfinalParity, hfinalFrame⟩

  -- The registered SELECT role and the observed prospective TAKE each
  -- descend from an actual C'/D' and a registered claim in this history.
  obtain ⟨cdA, ctxA, idxA, hancA, hcdA, hwordA, hsideA,
      hoddA, hframeA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      chosenOcc aRole (some ρ.selected) hselectReg
  obtain ⟨claimA, hclaimAncA, hclaimA⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdA ctxA (.cd idxA) hcdA trivial

  obtain ⟨cdP, ctxP, idxP, hancP, hcdP, hwordP, hsideP,
      hoddP, hframeP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.select_station_ancestor cert.ancestry
      sel.take sel.role sel.choice sel.take_reg
  obtain ⟨claimP, hclaimAncP, hclaimP⟩ :=
    Tile.Construction.Invariant.SourceAncestry.claim_ancestor cert.ancestry
      cdP ctxP (.cd idxP) hcdP trivial

  have hsenderA : ctxA.receiver = ρ.word.sender := by
    calc
      ctxA.receiver = ctxA.selectWord.sender := rfl
      _ = aRole.word.sender :=
        (congrArg WordVersion.sender hwordA).symm
      _ = ρ.word.sender := hroleSender

  have hsenderP : ctxP.receiver = sel.root.word.sender := by
    calc
      ctxP.receiver = ctxP.selectWord.sender := rfl
      _ = sel.role.word.sender :=
        (congrArg WordVersion.sender hwordP).symm
      _ = sel.context.receiver := by
        rw [sel.word_eq]
        rfl
      _ = x := sel.receiver_eq
      _ = sel.root.word.sender := sel.root_sender.symm

  have hctx : ctxA = ctxP :=
    Tile.Construction.Intake.ProspectiveWordCoupling.claim_context_unique_any
      cert.ancestry hclaimA hclaimP
      (hsenderA.trans (howner.trans hsenderP.symm))

  -- The original input, before SELECT writes any marks, is now fixed.
  have hactualInputWord : aFinal.word = sel.role.word := by
    calc
      aFinal.word = aRole.word := hroleFinal.symm
      _ = ctxA.selectWord := hwordA
      _ = ctxP.selectWord :=
        congrArg ReceiverContext.selectWord hctx
      _ = sel.role.word := hwordP.symm
  have hactualInput :
      aFinal.word.bits =
        Tile.Construction.Select.Payload.rowWord code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
          sel.p sel.s := by
    rw [hactualInputWord]
    exact sel.input

  have hactualEven : aFinal.odd = false := by
    calc
      aFinal.odd = ρ.parity := hfinalParity
      _ = aRole.odd := hroleParity.symm
      _ = false := hoddA

  -- Physical frame/side/parity are those of the unique receiver context.
  have hside : ρ.side = sel.root.side := by
    calc
      ρ.side = aRole.side := hroleSide.symm
      _ = ctxA.selectSide := hsideA
      _ = ctxP.selectSide :=
        congrArg ReceiverContext.selectSide hctx
      _ = sel.role.side := hsideP.symm
      _ = sel.root.side := sel.root_side.symm

  have hparity : ρ.parity = sel.root.parity := by
    calc
      ρ.parity = aRole.odd := hroleParity.symm
      _ = false := hoddA
      _ = sel.role.odd := sel.even.symm
      _ = sel.root.parity := sel.root_parity.symm

  have hframe : ρ.frame = sel.root.frame := by
    calc
      ρ.frame = aRole.frame := hroleFrame.symm
      _ = ctxA.selectFrame hcode hseed := hframeA
      _ = ctxP.selectFrame hcode hseed :=
        congrArg (fun c : ReceiverContext code =>
          c.selectFrame hcode hseed) hctx
      _ = sel.role.frame := hframeP.symm
      _ = sel.root.frame := sel.root_frame.symm

  -- Existing source-side decoded-value theorem for the prospective TAKE.
  obtain ⟨hpP, hdecP⟩ :=
    Tile.Construction.Intake.ProspectiveWordCoupling.prospective_chosen_decoded cert sel

  -- Existing sender invariant at this *same actual* registered occurrence.
  have hinv :=
    Tile.Construction.Transport.SenderPrime.inv_all
      (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)
      cert.ancestry src
  rw [hreg] at hinv
  change Tile.Construction.Transport.SenderPrime.DispatchInv cert.raw src ρ at hinv
  obtain ⟨hanchoredA, hcanonicalA, a, ha, hchosenNumber,
      b, hb, w, hbacked⟩ := hinv
  have hdecA := w.represented_eq
  rw [cert.decode_eq, hb, howner, sel.root_sender] at hdecA
  have hrecEq :
      Tile.Construction.Select.CarriedWordSelection.recTile code a ha =
        Tile.Construction.Select.CarriedWordSelection.recTile code
          (sel.root.chosen.val + 1) hpP :=
    Option.some.inj (hdecA.symm.trans hdecP)
  have hrecord :
      a = sel.root.chosen.val + 1 :=
    Tile.Construction.Labels.ForeignIntakeCoupling.recTile_injective
      (hcode := hcode) a (sel.root.chosen.val + 1)
      ha hpP hrecEq
  have hchosen :
      ρ.chosen.val = sel.root.chosen.val := by
    omega

  -- The root-content/output consumer preserves the ORIGINAL codeContent
  -- (including the digits, seed counters and probe) and the chosen mark.
  -- No final wFin or spent word appears anywhere in these expressions.
  let full (j : Nat) : List Bool :=
    true :: Tile.Construction.Select.SiteIndex.bits
      (Tile.Construction.Passes.Out.CarriedWord.render
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode sel.dig
          (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length))
        (Tile.Construction.Passes.Out.CarriedWord.stage (sel.p, sel.s) j code.tiles.length 0))

  have hfullA : aFinal.exit.output = full ρ.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode ρ aFinal.exit hactualEven
      sel.dig sel.p sel.s sel.hp hactualInput houtputA).2.2

  have hfullP : sel.exit.output = full sel.root.chosen.val :=
    (Tile.Construction.Select.Output.rootContent_of_output
      code hcode sel.root sel.exit sel.even
      sel.dig sel.p sel.s sel.hp sel.input sel.root_word).2.2

  have hbits : ρ.word.bits = sel.root.word.bits := by
    calc
      ρ.word.bits = aFinal.exit.output := houtputA
      _ = full ρ.chosen.val := hfullA
      _ = full sel.root.chosen.val := congrArg full hchosen
      _ = sel.exit.output := hfullP.symm
      _ = sel.root.word.bits := sel.root_word.symm

  exact ⟨hbits, hside, hparity, hframe⟩

end

end Tile.Construction.Dispatch.OriginalDispatchProgram



end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Pointwise equality on an exact index list preserves its full concatenated blocks. -/
theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a,a ∈ l → f a=g a) : l.flatMap f=l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



end

-- source: Tile.Construction.Dispatch.RootPhysicalFields
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.RootPhysicalFields

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

theorem original_bits_recover (a b : Root)
    (hw : a.word.bits = b.word.bits) :
    Tile.Construction.Transport.RenderFields.RenderedEq a.content b.content ∧
      a.live = b.live ∧ a.chosen.val = b.chosen.val := by
  have hbits :
      Tile.Construction.Select.SiteIndex.bits
          (Tile.Construction.Passes.Out.CarriedWord.render a.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n 0)) =
      Tile.Construction.Select.SiteIndex.bits
          (Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n 0)) :=
    (List.cons.inj (a.word_eq.symm.trans (hw.trans b.word_eq))).2
  have hcontent : Tile.Construction.Transport.RenderFields.RenderedEq a.content b.content :=
    Tile.Construction.Transport.RenderFields.render_fields_injective _ _ _ _ hbits
  have hlen :
      (a.content.tab a.live.1 a.live.2).length = a.content.n :=
    a.wellFormed a.live.1 a.live.2 a.firstLive a.lastLive
  have hchosen :
      a.chosen.val < (a.content.tab a.live.1 a.live.2).length := by
    rw [hlen]
    exact a.chosen.isLt
  obtain ⟨hlive, hj⟩ :=
    Tile.Construction.Transport.RenderFields.render_stage_marks hbits
      a.firstLive a.lastLive hchosen
  exact ⟨hcontent, hlive, hj⟩

/-- The reusable main theorem. Only four fields of the original Root
    are hypotheses. All other equalities are source consequences. -/
theorem physicalProgramEq_of_original
    (a b : Root)
    (hw : a.word.bits = b.word.bits)
    (hs : a.side = b.side)
    (hp : a.parity = b.parity)
    (hf : a.frame = b.frame) :
    PhysicalProgramEq a b := by
  obtain ⟨hc, hl, hj⟩ := original_bits_recover a b hw
  have hn : a.content.n = b.content.n := hc.1

  have hraw : ∀ k : Nat, a.rawPhaseWord k = b.rawPhaseWord k := by
    intro k
    have hr :
        Tile.Construction.Passes.Out.CarriedWord.render a.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k) =
        Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n k) := by
      calc
        _ = Tile.Construction.Passes.Out.CarriedWord.render b.content
            (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k) :=
          Tile.Construction.Transport.RenderFields.render_congr hc _
        _ = _ := by rw [hl, hj, hn]
    change
      true :: Tile.Construction.Select.SiteIndex.bits
        (Tile.Construction.Passes.Out.CarriedWord.render a.content
          (Tile.Construction.Passes.Out.CarriedWord.stage a.live a.chosen.val a.content.n k)) =
      true :: Tile.Construction.Select.SiteIndex.bits
        (Tile.Construction.Passes.Out.CarriedWord.render b.content
          (Tile.Construction.Passes.Out.CarriedWord.stage b.live b.chosen.val b.content.n k))
    exact congrArg (fun x => true :: Tile.Construction.Select.SiteIndex.bits x) hr

  have hff : a.fupFirstFrame = b.fupFirstFrame := by
    simp only [Root.fupFirstFrame, hf, hn]
  have hfp : a.fupFirstParity = b.fupFirstParity := by
    simp only [Root.fupFirstParity, hp, hn]
  have hfanBits : a.fanWord.bits = b.fanWord.bits := by
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  have hfanFrame : a.fanFrame = b.fanFrame := by
    simp only [Root.fanFrame, hff]

  refine {
    contentRendered := hc
    live := hl
    chosenVal := hj
    count := hn
    rawPhase := hraw
    phaseWordBits := ?_
    phaseStart := ?_
    phaseKey := ?_
    phaseFrame := ?_
    phaseParity := ?_
    fupWordBits := ?_
    fupFirstFrame := hff
    fupFrame := ?_
    fupFirstParity := hfp
    fupParity := ?_
    fanWordBits := hfanBits
    fanFrame := hfanFrame
    fanParity := ?_
    fanStateAt := ?_
    fanFinalState := ?_
    bayWordBits := ?_
    bayFrame := ?_
  }
  · intro k
    change a.rawPhaseWord k = b.rawPhaseWord k
    exact hraw k
  · intro k
    have hargs : (a.side,a.parity,a.chosen.val) = (b.side,b.parity,b.chosen.val) :=
      Prod.ext hs (Prod.ext hp hj)
    exact congrArg (fun q : Fin 4 × Bool × Nat =>
      ((Tile.Construction.Align.Chain.phaseT q.1 q.2.1 k).phaseStart q.2.2 k).val) hargs
  · intro k
    simp only [Root.phaseKey, hj, hn]
  · intro k
    simp only [Root.phaseFrame, hf]
  · intro k
    simp only [Root.phaseParity, hp]
  · intro k
    change a.rawPhaseWord (a.content.n + 1) =
      b.rawPhaseWord (b.content.n + 1)
    rw [hn]
    exact hraw _
  · intro k
    change a.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 k.val) =
      b.fupFirstFrame.shift (Tile.Construction.Passes.Fup.Stage.ofsAt 0 k.val)
    rw [hff]
  · intro k
    simp only [Root.fupParity, hfp]
  · simp only [Root.fanParity, hfp]
  · intro k
    simp only [Root.fanStateAt, hfanBits]
  · simp only [Root.fanFinalState, hfanBits]
  · intro bay fa fb
    change
      ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
        a.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay)) =
      ((Tile.Construction.Passes.Fan.StructuralWord.fanRun
          Tile.Construction.Passes.Fan.StructuralWord.fanInit
        b.fanWord.bits).1.map (Tile.Construction.Passes.Fan.StructuralWord.bayBit bay))
    rw [hfanBits]
  · intro bay
    change a.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay)) =
      b.fanFrame.shift
        (Tile.Checker.TreeStock.pos 0 17 (Tile.Construction.Passes.Fan.Core.bayZ bay))
    rw [hfanFrame]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State}
  {alpha : (code.system hcode).State}

end Tile.Construction.Dispatch.RootPhysicalFields



end

-- source: Tile.Construction.Dispatch.PhysicalTrunkEq
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.PhysicalTrunkEq

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.Construction.Dispatch.RootPhysicalFields

open Tile.Construction.Intake.DeliveryMoves

noncomputable section

/-- Reuse the checked full-list congruence API even when the index bounds
    are only propositionally equal. There are no path/certificate assumptions. -/
theorem finRange_flatMap_transport
    {α : Type} {m n : Nat} (hm : m = n)
    (f : Fin m → List α) (g : Fin n → List α)
    (hfg : ∀ i : Fin m, f i = g (Fin.cast hm i)) :
    (List.finRange m).flatMap f =
      (List.finRange n).flatMap g := by
  subst n
  apply Tile.Construction.Intake.DeliveryPrefixParents.flatMap_congr_mem
  intro i _
  simpa using hfg i

/-- W7 phase block. A canonical column row is generated from tableScan;
    neither the scan proof nor the original WordVersion metadata is read. -/
theorem phaseMoves_congr (a b : Root)
    (h : PhysicalProgramEq a b) (hs : a.side = b.side)
    (k : Nat) (ha : k < a.content.n + 1)
    (hb : k < b.content.n + 1) :
    phaseMoves a ⟨k, ha⟩ = phaseMoves b ⟨k, hb⟩ := by
  have hp : a.parity=b.parity := by
    have hh := congrArg Bool.not (h.phaseParity 0)
    simpa only [Root.phaseParity,Tile.Construction.Align.PaceJ.passParity,Bool.not_not] using hh
  simp only [
    phaseMoves, pieceMoves, placed,
    SourcePiece.frame, SourcePiece.moves,
    Tile.Construction.Transport.TrunkTraces.phaseTrace,
    Tile.Construction.Transport.TrunkTraces.phaseExit,
    Tile.Construction.Transport.TrunkTraces.scanColumn,
    Tile.Construction.Transport.TrunkTraces.scanExit,
    CbpExit.extraMoves, CbpExit.returnMoves,
    hs, hp, h.phaseParity k, h.phaseFrame k,
    h.phaseWordBits k, h.phaseStart k, h.phaseKey k
  ]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply finRange_flatMap_transport (congrArg List.length (h.phaseWordBits k))
    intro i
    rfl
  · rfl

/-- The FUP list includes the stations, prefix, *ordered* segments and head.
    All row/length/frame/parity dependencies occur in PhysicalProgramEq. -/
theorem fupMoves_congr (a b : Root)
    (h : PhysicalProgramEq a b) (hs : a.side = b.side)
    (pass : Fin 9) :
    Tile.Construction.Intake.DeliveryMoves.fupMoves a pass =
        Tile.Construction.Intake.DeliveryMoves.fupMoves b pass := by
  simp only [
    Tile.Construction.Intake.DeliveryMoves.fupMoves, pieceMoves, placed,
    SourcePiece.frame, SourcePiece.moves,
    hs, h.fupWordBits pass, h.fupParity pass, h.fupFrame pass
  ]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply finRange_flatMap_transport (congrArg List.length (h.fupWordBits pass))
    intro i
    rfl
  · apply congrArg₂ List.append
    · rfl
    · apply congrArg₂ List.append
      · apply finRange_flatMap_transport (congrArg List.length (h.fupWordBits pass))
        intro i
        rfl
      · rfl

/-- The FAN list contains the stations, full reset, the precise fork-length prefix
    of the head, and the gate; source proof arguments are erased. -/
theorem fanMoves_congr (a b : Root)
    (h : PhysicalProgramEq a b) (hs : a.side = b.side)
    (bay : Fin 3) :
    fanMoves a bay = fanMoves b bay := by
  simp only [
    fanMoves, pieceMoves, placed,
    SourcePiece.frame, SourcePiece.moves,
    hs, h.fanWordBits, h.fanParity, h.fanFrame,
    h.fanStateAt
  ]
  simp only [List.append_assoc]
  apply congrArg₂ List.append
  · apply finRange_flatMap_transport (congrArg List.length h.fanWordBits)
    intro i
    rfl
  · rfl

/-- Exact equality of the canonical dispatch trunk, including ordered
    positions and complete six-face tiles. Historical metadata may differ. -/
theorem trunkMoves_eq_of_physicalProgramEq
    (a b : Root) (h : PhysicalProgramEq a b)
    (hs : a.side = b.side) (bay : Fin 3) :
    trunkMoves a bay = trunkMoves b bay := by
  have hn : a.content.n + 1 = b.content.n + 1 :=
    congrArg (fun n : Nat => n + 1) h.count
  have hPhases :
      (List.finRange (a.content.n + 1)).flatMap (phaseMoves a) =
      (List.finRange (b.content.n + 1)).flatMap (phaseMoves b) := by
    apply finRange_flatMap_transport hn
      (phaseMoves a) (phaseMoves b)
    intro i
    simpa [Fin.cast] using
      phaseMoves_congr a b h hs i.val i.isLt
        (by simpa only [← h.count] using i.isLt)
  have hFup :
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves a) =
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves b) := by
    apply Tile.Construction.Intake.DeliveryPrefixParents.flatMap_congr_mem
    intro pass _
    exact fupMoves_congr a b h hs pass
  have hFan : fanMoves a bay = fanMoves b bay :=
    fanMoves_congr a b h hs bay
  simp only [trunkMoves]
  rw [hPhases, hFup, hFan]

/-- Requested four-observable-fields interface. -/
theorem trunkMoves_eq_of_original
    (a b : Root)
    (hw : a.word.bits = b.word.bits)
    (hs : a.side = b.side)
    (hp : a.parity = b.parity)
    (hf : a.frame = b.frame)
    (bay : Fin 3) :
    trunkMoves a bay = trunkMoves b bay :=
  trunkMoves_eq_of_physicalProgramEq a b
    (physicalProgramEq_of_original a b hw hs hp hf) hs bay

end

end Tile.Construction.Dispatch.PhysicalTrunkEq



end

-- source: Tile.Construction.Dispatch.SamePath
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.SamePath

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed phaseMoves fanMoves trunkMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An occurrence's move is the move at its index of its placed piece. -/
theorem move_eq_get (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    (d.position, d.tile) = (pieceMoves d.source)[d.index.val]'(by
      simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt) := by
  simp only [pieceMoves, placed, List.getElem_map]
  rfl

theorem move_mem (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    (d.position, d.tile) ∈ pieceMoves d.source := by
  rw [move_eq_get]
  exact List.getElem_mem _

/-- The owner of a dispatch occurrence is the sender of its root. -/
theorem owner_eq (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    d.owner = d.source.root.word.sender := by
  obtain ⟨_, _, src, _, _, _⟩ := d
  cases src <;> rfl

section Trunk

variable (root : Root) (bay : Fin 3)

theorem phase_mem {m : Tile.Construction.Intake.DeliveryLinks.Move}
    (phase : Fin (root.content.n + 1))
    (h : m ∈ phaseMoves root phase) : m ∈ trunkMoves root bay := by
  unfold trunkMoves
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨phase, List.mem_finRange _, h⟩))

theorem fup_mem {m : Tile.Construction.Intake.DeliveryLinks.Move} (pass : Fin 9)
    (h : m ∈ Tile.Construction.Intake.DeliveryMoves.fupMoves root pass) : m ∈
        trunkMoves root bay := by
  unfold trunkMoves
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨pass, List.mem_finRange _, h⟩))

theorem fan_mem {m : Tile.Construction.Intake.DeliveryLinks.Move} (h : m ∈ fanMoves root bay) :
    m ∈ trunkMoves root bay := by
  unfold trunkMoves
  exact List.mem_append_right _ h

theorem station_mem (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length)
    (tr : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits c) :
    pieceMoves (.cbpStation root phase c tr) ⊆ trunkMoves root bay := by
  intro m hm
  have he : pieceMoves (.cbpStation root phase c tr) =
      pieceMoves (.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c)) := by
    unfold pieceMoves
    rw [Tile.Construction.Align.PaceDeterminism.station_moves root phase c tr]
    rfl
  rw [he] at hm
  apply phase_mem root bay phase
  unfold phaseMoves
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨c, List.mem_finRange _, hm⟩))

theorem extra_mem (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    pieceMoves (.cbpExtra root phase ex key) ⊆ trunkMoves root bay := by
  intro m hm
  have he : pieceMoves (.cbpExtra root phase ex key) =
      pieceMoves (.cbpExtra root phase (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase) rfl) := by
    unfold pieceMoves
    rw [Tile.Construction.Align.PaceDeterminism.extra_moves root phase ex key]
    rfl
  rw [he] at hm
  apply phase_mem root bay phase
  unfold phaseMoves
  exact List.mem_append_left _ (List.mem_append_right _ hm)

theorem return_mem (phase : Fin (root.content.n + 1))
    (ex : CbpExit (root.phaseWord phase.val) root.side (root.phaseParity phase.val)
      (root.phaseStart phase.val)) (key : ex.key = root.phaseKey phase.val) :
    pieceMoves (.cbpReturn root phase ex key) ⊆ trunkMoves root bay := by
  intro m hm
  have he : pieceMoves (.cbpReturn root phase ex key) =
      pieceMoves (.cbpReturn root phase (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase) rfl) := by
    unfold pieceMoves
    rw [Tile.Construction.Align.PaceDeterminism.return_moves root phase ex key]
    rfl
  rw [he] at hm
  apply phase_mem root bay phase
  unfold phaseMoves
  exact List.mem_append_right _ hm

end Trunk

/-- **Every dispatch occurrence is on the canonical trunk of its own root toward `bay`, or
is off-trunk.** -/
theorem mem_trunk_or_offTrunk (bay : Fin 3)
    (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence) :
    (d.position, d.tile) ∈ trunkMoves d.source.root bay ∨ OffTrunk bay d := by
  have hmem := move_mem d
  obtain ⟨ref, parent, src, idx, choice, hch⟩ := d
  cases src with
  | cbpStation root phase c tr =>
    exact Or.inl (station_mem root bay phase c tr hmem)
  | cbpExtra root phase ex key =>
    exact Or.inl (extra_mem root bay phase ex key hmem)
  | cbpReturn root phase ex key =>
    exact Or.inl (return_mem root bay phase ex key hmem)
  | fupStation root pass c =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold Tile.Construction.Intake.DeliveryMoves.fupMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c, List.mem_finRange _, hmem⟩)))
  | fupPrefix root pass =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold Tile.Construction.Intake.DeliveryMoves.fupMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  | fupSegment root pass s =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold Tile.Construction.Intake.DeliveryMoves.fupMoves
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨s, List.mem_finRange _, hmem⟩))
  | fupHead root pass =>
    refine Or.inl (fup_mem root bay pass ?_)
    unfold Tile.Construction.Intake.DeliveryMoves.fupMoves
    exact List.mem_append_right _ hmem
  | fanStation root c =>
    refine Or.inl (fan_mem root bay ?_)
    unfold fanMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c, List.mem_finRange _, hmem⟩)))
  | fanReset root live =>
    refine Or.inl (fan_mem root bay ?_)
    unfold fanMoves
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmem))
  | fanHead root live =>
    by_cases hi : idx.val ≤ Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay
    · refine Or.inl (fan_mem root bay ?_)
      unfold fanMoves
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [move_eq_get]
      have hlt : idx.val < (pieceMoves (SourcePiece.fanHead root live)).length := by
        simp only [pieceMoves, placed, List.length_map]; exact idx.isLt
      have hlt2 : idx.val < ((pieceMoves (SourcePiece.fanHead root live)).take
          (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)).length := by
        rw [List.length_take]; omega
      have hin := List.getElem_mem hlt2
      rw [List.getElem_take] at hin
      exact hin
    · exact Or.inr (Or.inl ⟨root, live, rfl, Nat.lt_of_not_le hi⟩)
  | fanGate root live b =>
    by_cases hb : b = bay
    · subst hb
      refine Or.inl (fan_mem root b ?_)
      unfold fanMoves
      exact List.mem_append_right _ hmem
    · exact Or.inr (Or.inr ⟨root, live, b, rfl, hb⟩)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

/-- **Same-path identity for dispatch (membership form).** Every registered dispatch
occurrence of the sender `x` of a source selection is a move of `pre sel bay fork`, unless it
is a FAN head cell after the chosen bay's fork or another bay's gate. -/
theorem dispatch_mem_pre (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence}
        {d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) :
    (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork ∨
        OffTrunk bay d := by
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [← owner_eq, hsender, sel.root_sender]
  obtain ⟨hw, hs, hp, hf⟩ :=
    Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program cert
        sel o d hreg howner
  have htrunk := Tile.Construction.Dispatch.PhysicalTrunkEq.trunkMoves_eq_of_original _ _ hw hs hp
      hf bay
  rcases mem_trunk_or_offTrunk bay d with h | h
  · left
    rw [htrunk] at h
    unfold Tile.Construction.Intake.DeliveryPrefixStock.pre
        Tile.Construction.Intake.DeliveryMoves.delivery
    exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact Or.inr h

end

end Tile.Construction.Dispatch.SamePath



end

-- source: Tile.Construction.Dispatch.OffTrunk
section

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OffTrunk

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed phaseMoves fanMoves trunkMoves delivery)

open Tile.Construction.Dispatch.SamePath (OffTrunk move_eq_get fan_mem)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem place_inj (f : NativeFrame) : Function.Injective f.place := by
  intro u v h
  apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
  exact add_left_cancel h

theorem get_congr {α : Type} {l l' : List α} (h : l = l') (i : Nat) (hi : i < l.length) :
    l[i]'hi = l'[i]'(h ▸ hi) := by
  subst h; rfl

theorem headPoints_length : (Tile.Construction.Passes.Fan.Route.headPoints (-1)).length = 136 := by
    decide +kernel

theorem fanHead_length (root : Root) (live : root.fanFinalState = .done) :
    (pieceMoves (.fanHead root live)).length = (Tile.Construction.Passes.Fan.Route.headPoints
        (-1)).length := by
  simp only
      [pieceMoves, placed, SourcePiece.moves,
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead,
    List.length_map, List.length_finRange]

theorem fanHead_pos (root : Root) (live : root.fanFinalState = .done) (i : Nat)
    (hi : i < (pieceMoves (.fanHead root live)).length) :
    ((pieceMoves (.fanHead root live))[i]).1 =
      root.fanFrame.place (Tile.Construction.Passes.Fan.HeadSegments.headPosition
        ⟨i, lt_of_lt_of_eq hi (fanHead_length root live)⟩) := by
  simp only [pieceMoves, placed, SourcePiece.moves, SourcePiece.frame,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.fanHead, List.getElem_map,
        List.getElem_finRange]
  rfl

theorem fanGate_pos (root : Root) (live : root.fanFinalState = .done) (b : Fin 3)
    {m : Tile.Construction.Intake.DeliveryLinks.Move} (hm : m ∈ pieceMoves (.fanGate root live b)) :
    m.1 = root.fanFrame.place (Tile.Construction.Select.Select.pos (-1) 18
        (Tile.Construction.Passes.Fan.Core.bayZ b)) := by
  simp only [pieceMoves, placed, SourcePiece.moves, SourcePiece.frame, List.map_cons,
    List.map_nil, List.mem_singleton] at hm
  subst hm
  rfl

theorem gate_eq (b : Fin 3) :
    Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b) =
      Tile.Construction.Passes.Fan.HeadForkSteps.gatePosition b := by
  rw [Tile.Construction.Passes.Fan.HeadForkSteps.gatePosition_eq]
  fin_cases b <;> decide

theorem gate_ne_head (b : Fin 3) (i : Fin (Tile.Construction.Passes.Fan.Route.headPoints
    (-1)).length) :
    Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b) ≠
      Tile.Construction.Passes.Fan.HeadSegments.headPosition i := by
  rw [gate_eq]
  exact Tile.Construction.Passes.Fan.HeadConsumer.gatePosition_ne_headPosition b i

theorem gate_ne_gate {b b' : Fin 3} (h : b ≠ b') :
    Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b) ≠
      Tile.Construction.Select.Select.pos (-1) 18 (Tile.Construction.Passes.Fan.Core.bayZ b') := by
  rw [gate_eq, gate_eq]
  fin_cases b <;> fin_cases b' <;> first | exact absurd rfl h | decide

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem delivery_mem_iff (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3)
    (m : Tile.Construction.Intake.DeliveryLinks.Move) :
    m ∈ delivery sel bay ↔ m ∈ commonM sel ∨
      m ∈ (headM sel.root).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1) ∨
      m ∈ gateM sel.root bay := by
  show m ∈ Tile.Construction.Intake.DeliveryMoves.selectContinuation sel ++
    (((List.finRange (sel.root.content.n + 1)).flatMap (phaseMoves sel.root) ++
      (List.finRange 9).flatMap (Tile.Construction.Intake.DeliveryMoves.fupMoves sel.root)) ++
    (((((List.finRange sel.root.fanWord.bits.length).flatMap fun c =>
        pieceMoves (.fanStation sel.root c)) ++
      pieceMoves (.fanReset sel.root (Tile.Construction.Transport.BayWord.fanFinalState_done
          sel.root))) ++
      (headM sel.root).take (Tile.Construction.Passes.Fan.HeadBays.bayForkNat bay + 1)) ++
      gateM sel.root bay)) ↔ _
  unfold commonM
  simp only [List.mem_append, or_assoc]

theorem head_take_mem (root : Root) (j k : Nat) (hj : j < (headM root).length) (hk : j ≤ k) :
    (headM root)[j] ∈ (headM root).take (k + 1) := by
  have hlt2 : j < ((headM root).take (k + 1)).length := by
    rw [List.length_take]; omega
  have hin := List.getElem_mem hlt2
  rw [List.getElem_take] at hin
  exact hin

/-- Every move of the delivery toward `bay` is a move of the delivery toward `b'`, the chosen
gate, or a head cell strictly after `b'`'s fork. -/
theorem delivery_cases (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay b' : Fin 3)
    {a : Tile.Construction.Intake.DeliveryLinks.Move} (ha : a ∈ delivery sel bay) :
    a ∈ delivery sel b' ∨ a ∈ gateM sel.root bay ∨
      ∃ (j : Nat) (hj : j < (headM sel.root).length),
        Tile.Construction.Passes.Fan.HeadBays.bayForkNat b' < j ∧ a = (headM sel.root)[j] := by
  rcases (delivery_mem_iff sel bay a).mp ha with hc | ht | hg
  · exact Or.inl ((delivery_mem_iff sel b' a).mpr (Or.inl hc))
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.length_take] at hj
    have hjl : j < (headM sel.root).length := by omega
    rw [List.getElem_take]
    by_cases hb : j ≤ Tile.Construction.Passes.Fan.HeadBays.bayForkNat b'
    · exact Or.inl ((delivery_mem_iff sel b' _).mpr
        (Or.inr (Or.inl (head_take_mem sel.root j _ hjl hb))))
    · exact Or.inr (Or.inr ⟨j, hjl, by omega, rfl⟩)
  · exact Or.inr (Or.inl hg)

/-- **Off-trunk dispatch versus `pre`.** At a site of `pre sel bay fork` occupied by a registered
owner-`x` dispatch occurrence `d`, either `d`'s move is in `pre`, or `d` is off-trunk and the
`pre` move at that site belongs to the outgoing arm. -/
theorem dispatch_pre_site_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence}
        {d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, a.1 = d.position →
      (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork ∨
        (OffTrunk bay d ∧ a ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork) := by
  intro a ha hpos
  rcases Tile.Construction.Dispatch.SamePath.dispatch_mem_pre cert sel bay fork hreg hsender with
      h | hoff
  · exact Or.inl h
  unfold Tile.Construction.Intake.DeliveryPrefixStock.pre at ha
  rcases List.mem_append.mp ha with hd | harm
  swap
  · exact Or.inr ⟨hoff, harm⟩
  left
  have howner : d.source.root.word.sender = sel.root.word.sender := by
    rw [← Tile.Construction.Dispatch.SamePath.owner_eq, hsender, sel.root_sender]
  obtain ⟨hw, hs, hp, hf⟩ :=
    Tile.Construction.Dispatch.OriginalDispatchProgram.registered_prospective_original_program cert
        sel o d hreg howner
  have hP := Tile.Construction.Dispatch.RootPhysicalFields.physicalProgramEq_of_original _ _ hw hs
      hp hf
  -- the off-trunk move lies in the delivery toward some `b'`, and the common sites agree
  have hfinish : ∀ b' : Fin 3, (d.position, d.tile) ∈ delivery sel b' →
      a ∈ delivery sel b' → (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre
          sel bay fork := by
    intro b' hdb hab
    have ht := Tile.Construction.Select.TrunkConsistent.delivery_siteConsistent sel b' a hab _ hdb
        hpos
    have hmove : (d.position, d.tile) = a := Prod.ext hpos.symm ht.symm
    rw [hmove]
    exact ha
  have hdone := Tile.Construction.Transport.BayWord.fanFinalState_done sel.root
  rcases hoff with ⟨root, live, hsrc, hi⟩ | ⟨root, live, b, hsrc, hb⟩
  · -- a FAN head cell after the chosen fork: it is on the trunk toward bay 2
    have hroot : root = d.source.root := by rw [hsrc]; rfl
    have hlenEq : pieceMoves (.fanHead root live) = pieceMoves (.fanHead sel.root hdone) := by
      subst hroot
      simp only [pieceMoves, SourcePiece.frame, SourcePiece.moves, hP.fanFrame, hP.fanParity, hs]
    have hiL : d.index.val < (pieceMoves (.fanHead sel.root hdone)).length := by
      have h0 : d.index.val < (pieceMoves d.source).length := by
        simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt
      exact lt_of_lt_of_eq h0
        ((congrArg (fun P => (pieceMoves P).length) hsrc).trans (congrArg List.length hlenEq))
    have hm : (d.position, d.tile) = (pieceMoves (.fanHead sel.root hdone))[d.index.val] := by
      have h0 : d.index.val < (pieceMoves d.source).length := by
        simp only [pieceMoves, placed, List.length_map]; exact d.index.isLt
      have h1 : d.index.val < (pieceMoves (.fanHead root live)).length :=
        lt_of_lt_of_eq h0 (congrArg (fun P => (pieceMoves P).length) hsrc)
      have e1 := move_eq_get d
      have e2 := get_congr (congrArg pieceMoves hsrc) d.index.val h0
      have e3 := get_congr hlenEq d.index.val h1
      exact e1.trans (e2.trans e3)
    have hlen136 := fanHead_length sel.root hdone
    rw [headPoints_length] at hlen136
    have hin2 : (d.position, d.tile) ∈ delivery sel 2 := by
      rw [hm]
      refine (delivery_mem_iff sel 2 _).mpr (Or.inr (Or.inl ?_))
      have hk : d.index.val ≤ Tile.Construction.Passes.Fan.HeadBays.bayForkNat 2 := by
        show d.index.val ≤ 135
        omega
      exact head_take_mem sel.root d.index.val _ hiL hk
    rcases delivery_cases sel bay 2 hd with h2 | hg | ⟨j, hj, hj2, -⟩
    · exact hfinish 2 hin2 h2
    · exfalso
      have h1 := fanGate_pos sel.root hdone bay hg
      have h2 : (d.position, d.tile).1 = sel.root.fanFrame.place
          (Tile.Construction.Passes.Fan.HeadSegments.headPosition
            ⟨d.index.val, lt_of_lt_of_eq hiL (fanHead_length sel.root hdone)⟩) := by
        exact (congrArg Prod.fst hm).trans (fanHead_pos sel.root hdone _ hiL)
      have heq := h1.symm.trans (hpos.trans h2)
      exact gate_ne_head bay _ (place_inj _ heq)
    · exfalso
      have h135 : Tile.Construction.Passes.Fan.HeadBays.bayForkNat 2 = 135 := rfl
      have hl : (headM sel.root).length = 136 := by
        unfold headM; rw [fanHead_length, headPoints_length]
      omega
  · -- another bay's gate: it is on the trunk toward its own bay
    have hroot : root = d.source.root := by rw [hsrc]; rfl
    have hgEq : pieceMoves (.fanGate root live b) = pieceMoves (.fanGate sel.root hdone b) := by
      subst hroot
      simp only [pieceMoves, SourcePiece.frame, SourcePiece.moves, hP.fanFrame, hP.fanParity, hs]
    have hmem : (d.position, d.tile) ∈ pieceMoves (.fanGate sel.root hdone b) := by
      have := Tile.Construction.Dispatch.SamePath.move_mem d
      rw [hsrc, hgEq] at this
      exact this
    have hinb : (d.position, d.tile) ∈ delivery sel b :=
      (delivery_mem_iff sel b _).mpr (Or.inr (Or.inr hmem))
    have hdpos := fanGate_pos sel.root hdone b hmem
    rcases delivery_cases sel bay b hd with h2 | hg | ⟨j, hj, -, hja⟩
    · exact hfinish b hinb h2
    · exfalso
      have h1 := fanGate_pos sel.root hdone bay hg
      have heq := h1.symm.trans (hpos.trans hdpos)
      exact gate_ne_gate (Ne.symm hb) (place_inj _ heq)
    · exfalso
      have h1 := fanHead_pos sel.root hdone j hj
      have heq := hdpos.symm.trans (hpos.symm.trans ((congrArg Prod.fst hja).trans h1))
      exact gate_ne_head b _ (place_inj _ heq)

end

end Tile.Construction.Dispatch.OffTrunk



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Dispatch in
open Tile.Construction.Dispatch.OffTrunk in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit) in
open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed phaseMoves fanMoves trunkMoves delivery) in
open Tile.Construction.Dispatch.SamePath (OffTrunk) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha) {x : Position 2} {u : TileType 2 (GluePort code.Label)} (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3) (fork : EntryRef) {o : cert.history.NonseedOccurrence} {d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence} (hreg : (cert.ancestry.registration o).source = .dispatch d) (hsender : d.owner = x),
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, a.1 = d.position →
      (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork ∨
        (OffTrunk bay d ∧ a ∈ Tile.Construction.Arm.Passes.armMoves sel.root bay fork) :=
  @Tile.Construction.Dispatch.OffTrunk.dispatch_pre_site_proof
end
