-- Prove2me | solution 1 for Tile.Construction.Prefix.PrefixeTypedProbe.probe_label_off
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:13:37.78184+00:00
-- url     : https://prove2.me/submissions/e65a5723-c431-4130-b75d-324b42a50b53

import Definitions.hex_33.hex_58.Def_Tile_Construction_Prefix_PrefixeTypedOff
import Definitions.hex_a6.hex_ee.Def_Tile_Construction_Passes_Delay_TrvRouteExclusion_grp
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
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
import Mathlib.Data.List.Infix
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Init.Data.Char.Basic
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
import Mathlib.Computability.Primrec.List

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



end

-- source: Tile.Construction.Prefix.PrefixeTypedOff
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedOff

/-- A string that is `String.ofList` of a separating stem is `Off`. -/
theorem off_of_sep (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : SepC pc) :
    Off p := by
  intro rest c hc hpre
  subst hp
  rw [String.toList_ofList] at hpre
  obtain ⟨h1, h2⟩ := h c hc
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append pc rest) with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- `Off` is stable under appending. -/
theorem Off.append {ℓ : String} (h : Off ℓ) (x : String) : Off (ℓ ++ x) := by
  intro rest c hc hpre
  rw [String.toList_append, List.append_assoc] at hpre
  exact h _ c hc hpre

end Tile.Construction.Prefix.PrefixeTypedOff



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars sourceName_eq)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem nameChars_cons (s : State) : ∃ r : List Char, nameChars s = 'P' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem ofList_P (r : List Char) : String.ofList ('P' :: r) = "P" ++ String.ofList r := by
  have h1 : ("P" : String) = String.ofList ['P'] := by rfl
  rewrite [h1, ← String.ofList_append]
  rfl

/-- **Every PROBE state name begins with `P`.** -/
theorem probe_name_stem (s : State) : ∃ r : String, sourceName s = "P" ++ r := by
  obtain ⟨r, hr⟩ := nameChars_cons s
  exact ⟨String.ofList r, by rw [sourceName_eq, hr, ofList_P]⟩

theorem probe_label_off_lo : ∀ p s n, Off (labelSpell (.north (.lo p s n))) := by
  intro p s n
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_ln : ∀ p s n, Off (labelSpell (.north (.ln p s n))) := by
  intro p s n
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_bi : ∀ p s, Off (labelSpell (.north (.bi p s))) := by
  intro p s
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_cp : ∀ p s, Off (labelSpell (.north (.cp p s))) := by
  intro p s
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_branch : ∀ p s b, Off (labelSpell (.north (.branch p s b))) := by
  intro p s b
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_q : ∀ p s b, Off (labelSpell (.north (.q p s b))) := by
  intro p s b
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_d : ∀ p s b, Off (labelSpell (.north (.d p s b))) := by
  intro p s b
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_sa : ∀ p s b, Off (labelSpell (.north (.sa p s b))) := by
  intro p s b
  obtain ⟨r, hr⟩ := probe_name_stem s
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_store : ∀ tr e, Off (labelSpell (.north (.store tr e))) := by
  intro tr e
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_northPath : ∀ tr e, Off (labelSpell (.north (.northPath tr e))) := by
  intro tr e
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_evenJog : ∀ tr e, Off (labelSpell (.north (.evenJog tr e))) := by
  intro tr e
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_evenDrop : ∀ tr e, Off (labelSpell (.north (.evenDrop tr e))) := by
  intro tr e
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_oddRepair : ∀ tr e, Off (labelSpell (.north (.oddRepair tr e))) := by
  intro tr e
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_returnPath : ∀ tr e, Off (labelSpell (.north (.returnPath tr e))) := by
  intro tr e
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

theorem probe_label_off_bridge : ∀ tr e o, Off (labelSpell (.north (.bridge tr e o))) := by
  intro tr e o
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨r, hr⟩ := probe_name_stem c
  cases p <;> ((
                  (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                      paritySpell, guidePortSpell, resetKeySpell]
                   try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                     String.reduceAppend]
                   (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       repeat (first
                           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                       exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                           (by decide +kernel)))
                           | apply Off.append))))))

/-- **Every typed PROBE label is spelled outside the fine odd Q6SER namespace**, at both
parities. -/
theorem probe_label_off_proof (l : Label) : Off (labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n => exact probe_label_off_lo p s n
    | ln p s n => exact probe_label_off_ln p s n
    | bi p s => exact probe_label_off_bi p s
    | cp p s => exact probe_label_off_cp p s
    | branch p s b => exact probe_label_off_branch p s b
    | q p s b => exact probe_label_off_q p s b
    | d p s b => exact probe_label_off_d p s b
    | sa p s b => exact probe_label_off_sa p s b
    | store tr e => exact probe_label_off_store tr e
    | northPath tr e => exact probe_label_off_northPath tr e
    | evenJog tr e => exact probe_label_off_evenJog tr e
    | evenDrop tr e => exact probe_label_off_evenDrop tr e
    | oddRepair tr e => exact probe_label_off_oddRepair tr e
    | returnPath tr e => exact probe_label_off_returnPath tr e
    | bridge tr e o => exact probe_label_off_bridge tr e o
  | guide p s port =>
    obtain ⟨r, hr⟩ := probe_name_stem s
    cases p <;> cases port <;> ((
                                   (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                                       paritySpell, guidePortSpell, resetKeySpell]
                                    try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                      String.reduceAppend]
                                    (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                        repeat (first
                                            | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                        exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                                            (by decide +kernel)))
                                            | apply Off.append))))))
  | resetStart p key =>
    cases key with
    | continueKey => cases p <;> ((
                                     (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                                         paritySpell, guidePortSpell, resetKeySpell]
                                      try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                        String.reduceAppend]
                                      (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                          repeat (first
                                              | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                          exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                                              (by decide +kernel)))
                                              | apply Off.append))))))
    | terminalKey => cases p <;> ((
                                     (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                                         paritySpell, guidePortSpell, resetKeySpell]
                                      try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                        String.reduceAppend]
                                      (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                          repeat (first
                                              | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                                          exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                                              (by decide +kernel)))
                                              | apply Off.append))))))
    | dormant s =>
      obtain ⟨r, hr⟩ := probe_name_stem s
      cases p <;> ((
                      (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
                          paritySpell, guidePortSpell, resetKeySpell]
                       try simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                         String.reduceAppend]
                       (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                           repeat (first
                               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.PrefixeTypedOff in (
                           exact Tile.Construction.Prefix.PrefixeTypedOff.off_of_sep _ _ String.ofList_toList.symm
                               (by decide +kernel)))
                               | apply Off.append))))))

end Tile.Construction.Prefix.PrefixeTypedProbe



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.PrefixeTypedProbe in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Prefix.PrefixeTypedOff in
open Tile.Construction.Passes.Lift.SpellChars (nameChars) in
open Tile.Construction.Prefix.ProbeState in
open Tile.Construction.Prefix.ProbeReader in
theorem solution :
    ∀ (l : Label),
    Off (labelSpell l) :=
  @Tile.Construction.Prefix.PrefixeTypedProbe.probe_label_off_proof
end
