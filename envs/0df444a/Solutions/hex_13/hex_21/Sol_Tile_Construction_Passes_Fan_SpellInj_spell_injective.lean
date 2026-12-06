-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.SpellInj.spell_injective
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T04:31:42.546277+00:00
-- url     : https://prove2.me/submissions/b5460b0f-b4dd-4f51-b177-09d48c0fa4d3

import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Theorems.hex_f2.hex_b8.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_lo
import Theorems.hex_01.hex_0d.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_d
import Theorems.hex_1d.hex_d3.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_northPath
import Theorems.hex_d0.hex_f2.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_cp
import Theorems.hex_dc.hex_91.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_oddRepair
import Theorems.hex_45.hex_81.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_resetLive
import Theorems.hex_fc.hex_0d.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_tailFork
import Theorems.hex_e6.hex_84.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_lowerEdge
import Theorems.hex_40.hex_f5.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_bfLaunch
import Theorems.hex_22.hex_b9.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_bi
import Theorems.hex_d4.hex_1e.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_store
import Theorems.hex_2f.hex_16.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_q
import Theorems.hex_c4.hex_ff.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_evenDrop
import Theorems.hex_08.hex_b8.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_bridge
import Theorems.hex_3c.hex_b6.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_ln
import Theorems.hex_65.hex_fc.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_branch
import Theorems.hex_15.hex_0c.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_sa
import Theorems.hex_94.hex_38.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_returnPath
import Theorems.hex_cb.hex_dd.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_evenJog
import Theorems.hex_10.hex_76.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_guideEdge
import Theorems.hex_9c.hex_70.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_excEdge
import Theorems.hex_34.hex_21.Thm_Tile_Construction_Passes_Fan_SpellInj_inj_bfReaderStart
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Nat.Lemmas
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.String.Basic
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.List.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.Core
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Core

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Fan.Core

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralMachine

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStateCode

open Tile.Construction.Passes.Fan.Core

theorem stateRank_injective : Function.Injective stateRank :=
  stateEquivRank.injective

end Tile.Construction.Passes.Fan.StructuralStateCode



end

-- source: Tile.Construction.Passes.Fan.SpellWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

theorem ssn (p : Parity) (s : State) :
    stateSourceName p s = paritySpell p ++ (":k" ++ stateName s) := by
  rw [stateSourceName, String.append_assoc]; rfl

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Passes.Fan.SpellWord (ssn)

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

theorem list_fld_split {a c r r' : List Char} (ha : ∀ x ∈ a, x ∉ sepChars)
    (hc : ∀ x ∈ c, x ∉ sepChars) (hr : sepHeadB r = true) (hr' : sepHeadB r' = true)
    (h : a ++ r = c ++ r') : a = c ∧ r = r' := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, h⟩
    | cons y ys =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr
      exact hc y (by simp) (by simpa using hr)
  | cons x xs ih =>
    cases c with
    | nil =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr'
      exact ha x (by simp) (by simpa using hr')
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨h1, h2⟩ := ih (fun z hz => ha z (by simp [hz])) (fun z hz => hc z (by simp [hz])) ht
      exact ⟨by rw [h1], h2⟩

theorem fld_lit {s : String} (h : (s.toList.all fun c => !sepChars.contains c) = true) : Fld s := by
  intro c hc hm
  have := List.all_eq_true.mp h c hc
  simp [List.contains_iff_mem, hm] at this

theorem fld_par (p : Parity) : Fld (paritySpell p) := by
  cases p <;> exact fld_lit (by decide)

theorem fld_bit (b : Bool) : Fld (bitSpell b) := by
  cases b <;> exact fld_lit (by decide)

theorem fld_nat (n : Nat) : Fld (toString n) := by
  intro c hc hm
  have hd : c.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
    (by simpa using hc)
  simp only [sepChars, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd

theorem fld_ite (c : Prop) [Decidable c] {a b : String} (ha : Fld a) (hb : Fld b) :
    Fld (if c then a else b) := by
  split <;> assumption

theorem par_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bit_inj {p q : Bool} (h : bitSpell p = bitSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem nat_inj {m n : Nat} (h : toString m = toString n) : m = n := Nat.repr_injective h

theorem ite_inj {a b : String} (hab : a ≠ b) {c c' : Bool}
    (h : (if c = true then a else b) = (if c' = true then a else b)) : c = c' := by
  cases c <;> cases c' <;> simp_all

theorem bay_inj {k k' : Bay} (h : bayName k = bayName k') : k = k' := by
  unfold bayName at h
  apply Fin.ext
  have := k.isLt; have := k'.isLt
  split_ifs at h <;> omega

section Peel

/-- `fld_split` with the remainders as character lists. -/
theorem fld_split_l {a c : String} {r r' : List Char} (ha : Fld a) (hc : Fld c)
    (hr : sepHeadB r = true) (hr' : sepHeadB r' = true) (h : a.toList ++ r = c.toList ++ r') :
    a = c ∧ r = r' :=
  have ⟨h1, h2⟩ := list_fld_split ha hc hr hr' h
  ⟨String.toList_injective h1, h2⟩

/-- Equal state-name numbers name the same state. -/
theorem state_inj {s t : State} (h : toString (stateRank s).val = toString (stateRank t).val) : s = t :=
  Tile.Construction.Passes.Fan.StructuralStateCode.stateRank_injective (Fin.ext (nat_inj h))

/-- A remainder that starts with a separator character. -/
theorem sh_comma (r : List Char) : sepHeadB (',' :: r) = true := rfl

theorem sh_rbrack (r : List Char) : sepHeadB (']' :: r) = true := rfl

end Peel

theorem inj_guideIn (p : Parity) (s : State) (g' : Label)
    (h : spell (.guide p s .entrance) = spell g') : (.guide p s .entrance : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_guideFork (p : Parity) (s : State) (g' : Label)
    (h : spell (.guide p s .fork) = spell g') : (.guide p s .fork : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_excIn (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.excursion p s b .entrance) = spell g') : (.excursion p s b .entrance : Label) =
        g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_excOut (p : Parity) (s : State) (b : Bool) (g' : Label)
    (h : spell (.excursion p s b .exit) = spell g') : (.excursion p s b .exit : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_resetDormant (p : Parity) (s : State) (g' : Label)
    (h : spell (.resetStart p (.dormant s)) = spell g') : (.resetStart p (.dormant s) : Label) =
        g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_westIn (p : Parity) (g' : Label)
    (h : spell (.west p .entrance) = spell g') : (.west p .entrance : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_westEdge (p : Parity) (i : Fin 29) (g' : Label)
    (h : spell (.west p (.edge i)) = spell g') : (.west p (.edge i) : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_westArrive (p : Parity) (g' : Label)
    (h : spell (.west p .arrive) = spell g') : (.west p .arrive : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_tailEdge (p : Parity) (i : Nat) (g' : Label)
    (h : spell (.route p (.tailEdge i)) = spell g') : (.route p (.tailEdge i) : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_lowerStart (p : Parity) (f : Bool) (g' : Label)
    (h : spell (.route p (.lowerStart f)) = spell g') : (.route p (.lowerStart f) : Label) =
        g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_upperStart (p : Parity) (g' : Label)
    (h : spell (.route p .upperStart) = spell g') : (.route p .upperStart : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_headEdge (p : Parity) (i : Nat) (g' : Label)
    (h : spell (.route p (.headEdge i)) = spell g') : (.route p (.headEdge i) : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_gateWire (p : Parity) (k : Bay) (g' : Label)
    (h : spell (.gateWire p k) = spell g') : (.gateWire p k : Label) = g' := by
  ((
      
          rcases g' with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> ((
                         (
                             dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
                               excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell] at *
                             (try simp only [ssn, stateName, ← String.append_assoc, String.reduceAppend] at *) <;>
                             try simp only [String.append_assoc, String.reduceAppend] at *))) <;> ((
                                        first
                                            | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                            | exact absurd h (by decide +kernel)
                                            | (replace h := congrArg String.toList h
                                               (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                   try
                                                       simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                         List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                         and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                          (
                                                              obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                     with_reducible first
                                                         | (first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                         | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                           | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  with_reducible first
                                                                      | (first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                      | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_par _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_edge _
                                                                        | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                               with_reducible first
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                                           with_reducible first
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                              with_reducible first
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.state_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bay_inj (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.par_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.bit_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.edge_inj hx; subst hx')
                                                                | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                              (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Passes.Fan.SpellWord in (
                                                                  try
                                                                      simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                        List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                        and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

/-- **The FAN source spelling is injective.** -/
theorem spell_injective_proof : Function.Injective spell := by
  intro g g' h
  ((
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _))
  · exact inj_lo (h := h)
  · exact inj_ln (h := h)
  · exact inj_bi (h := h)
  · exact inj_cp (h := h)
  · exact inj_branch (h := h)
  · exact inj_q (h := h)
  · exact inj_d (h := h)
  · exact inj_sa (h := h)
  · exact inj_store (h := h)
  · exact inj_northPath (h := h)
  · exact inj_evenJog (h := h)
  · exact inj_evenDrop (h := h)
  · exact inj_oddRepair (h := h)
  · exact inj_returnPath (h := h)
  · exact inj_bridge (h := h)
  · exact inj_guideIn (h := h)
  · exact inj_guideEdge (h := h)
  · exact inj_guideFork (h := h)
  · exact inj_excIn (h := h)
  · exact inj_excEdge (h := h)
  · exact inj_excOut (h := h)
  · exact inj_resetLive (h := h)
  · exact inj_resetDormant (h := h)
  · exact inj_westIn (h := h)
  · exact inj_westEdge (h := h)
  · exact inj_westArrive (h := h)
  · exact inj_tailEdge (h := h)
  · exact inj_tailFork (h := h)
  · exact inj_lowerStart (h := h)
  · exact inj_upperStart (h := h)
  · exact inj_lowerEdge (h := h)
  · exact inj_headEdge (h := h)
  · exact inj_gateWire (h := h)
  · exact inj_bfLaunch (h := h)
  · exact inj_bfReaderStart (h := h)

end Tile.Construction.Passes.Fan.SpellInj



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.SpellInj in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.Spelling in
theorem solution :
    Function.Injective spell :=
  @Tile.Construction.Passes.Fan.SpellInj.spell_injective_proof
end
