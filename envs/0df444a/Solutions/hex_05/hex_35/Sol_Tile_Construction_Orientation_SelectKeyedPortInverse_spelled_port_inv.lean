-- Prove2me | solution 1 for Tile.Construction.Orientation.SelectKeyedPortInverse.spelled_port_inv
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:08:59.436836+00:00
-- url     : https://prove2.me/submissions/3c783f01-22ae-4c6c-8944-d13816ae3c25

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- `]` is not a digit of a numeral. -/
theorem rbr_not_mem_toString (n : Nat) : ']' ∉ (toString n).toList := by
  intro hm
  have hd : (']').isDigit := Nat.isDigit_of_mem_toDigits (b := 10)
    (by omega) (by omega) (by simpa using hm)
  exact absurd hd (by decide)

/-- Numerals are injective. -/
theorem toString_inj {n m : ℕ} (h : toString n = toString m) : n = m := by
  have h2 := congrArg String.toList h
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList] at h2
  have := congrArg (fun l => Nat.ofDigitChars 10 l 0) h2
  simpa using this

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Orientation.SelectKeyedPortInverse
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectKeyedPortInverse

open Tile.Construction.Family.SelectKeyedRoute (Key Port Phase spell stem launchSpell parityName phaseName keyName)

theorem string_toString (s : String) : toString s = s := rfl

/-- An absent delimiter identifies the preceding field. -/
theorem delimited_prefix {α : Type*} (sep : α) :
    ∀ (a c b d : List α), sep ∉ a → sep ∉ c →
      a ++ sep :: b = c ++ sep :: d → a = c
  | [], [], _, _, _, _, _ => rfl
  | [], y :: c, b, d, _, hc, h => by
      have hy : sep = y := (List.cons.inj h).1
      exact (hc (by rw [hy] <;> exact List.mem_cons_self ..)).elim
  | x :: a, [], b, d, ha, _, h => by
      have hx : x = sep := (List.cons.inj h).1
      exact (ha (by rw [← hx] <;> exact List.mem_cons_self ..)).elim
  | x :: a, y :: c, b, d, ha, hc, h => by
      obtain ⟨hxy, ht⟩ := List.cons.inj h
      have he := delimited_prefix sep a c b d
        (fun hm => ha (List.mem_cons_of_mem x hm))
        (fun hm => hc (List.mem_cons_of_mem y hm)) ht
      exact congrArg₂ List.cons hxy he

/-- The decimal field's suffix is arbitrary; no bound is inspected. -/
theorem decimal_field_inj {i j : Nat} {a b : List Char}
    (h : Nat.toDigits 10 i ++ ']' :: a = Nat.toDigits 10 j ++ ']' :: b) :
    i = j := by
  have hs : (toString i).toList ++ ']' :: a =
      (toString j).toList ++ ']' :: b := by
    simpa only [Nat.toString_eq_ofList_toDigits, String.toList_ofList] using h
  have hd := delimited_prefix ']' _ _ _ _
    (Tile.Construction.Select.SpellInj.rbr_not_mem_toString i)
    (Tile.Construction.Select.SpellInj.rbr_not_mem_toString j) hs
  exact Tile.Construction.Select.SpellInj.toString_inj (String.toList_injective hd)

/-- All nonlaunch constructors use exactly the same outer prefix. -/
theorem nonlaunch_chars (k : Fin 4) (parity : Bool) (key : Key)
    (p : Port) (hp : p ≠ .launch) :
    (spell k parity key p).toList =
      "c43-r1-BF".toList ++ (toString k.val).toList ++ ':' ::
        ((stem parity p).toList ++ '#' :: (keyName key).toList) := by
  cases p <;>
    simp_all [spell, string_toString, String.toList_append, List.append_assoc]

/-- A regular stem begins with the literal `edge` or `reset`. -/
theorem stem_head (parity : Bool) (p : Port) (hp : p ≠ .launch) :
    ∃ c cs, (stem parity p).toList = c :: cs ∧ (c = 'e' ∨ c = 'r') := by
  cases p <;>
    simp_all [stem, string_toString, String.toList_append, List.append_assoc]

/-- ALIGN/PACE launch has `north` after the common BF prefix; FUP and
bterm launch differ already in their consumer namespace. -/
theorem launch_not_tagged (k : Fin 4) (parity : Bool) (key : Key)
    (c : Char) (cs : List Char) (hc : c = 'e' ∨ c = 'r') :
    (launchSpell k parity key).toList ≠
      "c43-r1-BF".toList ++ (toString k.val).toList ++ ':' :: c :: cs := by
  intro h
  rcases hc with rfl | rfl
  all_goals
    cases key <;>
      simp [launchSpell, string_toString, String.toList_append,
        List.append_assoc] at h

theorem launch_ne_nonlaunch (k : Fin 4) (parity parity' : Bool)
    (key key' : Key) (p : Port) (hp : p ≠ .launch) :
    spell k parity key .launch ≠ spell k parity' key' p := by
  intro h
  have hchars := congrArg String.toList h
  rw [nonlaunch_chars k parity' key' p hp] at hchars
  obtain ⟨c, cs, hs, hc⟩ := stem_head parity' p hp
  rw [hs, List.cons_append] at hchars
  exact launch_not_tagged k parity key c
    (cs ++ '#' :: (keyName key').toList) hc hchars

/-- The fixed-prefix discriminator ignores every symbolic field and suffix. -/
theorem readTag_stem (parity : Bool) (p : Port) (suffix : List Char)
    (hp : p ≠ .launch) :
    readTag ((stem parity p).toList ++ suffix) = portTag p := by
  cases p <;>
    simp_all [stem, string_toString, String.toList_append, List.append_assoc,
      readTag, prefixChar, portTag]

/-- Equality of actual same-side keyed-route labels recovers the actual
source Port. Parity and key are arbitrary and are not conclusion fields. -/
theorem spelled_port_inv_proof (k : Fin 4) (parity parity' : Bool)
    (key key' : Key) (p q : Port)
    (h : spell k parity key p = spell k parity' key' q) : p = q := by
  by_cases hp : p = .launch
  · subst p
    by_cases hq : q = .launch
    · exact hq.symm
    · exact (launch_ne_nonlaunch k parity parity' key key' q hq h).elim
  · by_cases hq : q = .launch
    · subst q
      exact (launch_ne_nonlaunch k parity' parity key' key p hp h.symm).elim
    · have hchars := congrArg String.toList h
      rw [nonlaunch_chars k parity key p hp,
        nonlaunch_chars k parity' key' q hq] at hchars
      simp only [List.append_assoc] at hchars
      have hside : (toString k.val).toList ++ ':' ::
          ((stem parity p).toList ++ '#' :: (keyName key).toList) =
          (toString k.val).toList ++ ':' ::
          ((stem parity' q).toList ++ '#' :: (keyName key').toList) :=
        List.append_cancel_left hchars
      have hcolon : ':' :: ((stem parity p).toList ++ '#' :: (keyName key).toList) =
          ':' :: ((stem parity' q).toList ++ '#' :: (keyName key').toList) :=
        List.append_cancel_left hside
      have hcore : (stem parity p).toList ++ '#' :: (keyName key).toList =
          (stem parity' q).toList ++ '#' :: (keyName key').toList :=
        (List.cons.inj hcolon).2
      have htag := congrArg readTag hcore
      rw [readTag_stem parity p _ hp, readTag_stem parity' q _ hq] at htag
      cases p with
      | tailEdge i =>
          cases q <;> simp [portTag] at htag
          rename_i j
          cases parity <;> cases parity' <;>
            simp [stem, parityName, string_toString, String.toList_append,
              List.append_assoc] at hcore
          all_goals
            exact congrArg Port.tailEdge (Fin.ext (decimal_field_inj hcore))
      | tailFork | resetWestIn | resetArrive | resetUpper =>
          cases q <;> simp [portTag] at htag
          rfl
      | resetLower ph =>
          cases q <;> simp [portTag] at htag
          rename_i ph'
          cases ph <;> cases ph' <;> cases parity <;> cases parity' <;>
            simp [stem, parityName, phaseName, string_toString,
              String.toList_append, List.append_assoc] at hcore <;> rfl
      | lowerEdge ph i =>
          cases q <;> simp [portTag] at htag
          rename_i ph' j
          cases ph <;> cases ph' <;> cases parity <;> cases parity' <;>
            simp [stem, parityName, phaseName, string_toString,
              String.toList_append, List.append_assoc] at hcore
          all_goals
            exact congrArg (Port.lowerEdge _) (Fin.ext (decimal_field_inj hcore))
      | westEdge i =>
          cases q <;> simp [portTag] at htag
          rename_i j
          cases parity <;> cases parity' <;>
            simp [stem, parityName, string_toString, String.toList_append,
              List.append_assoc] at hcore
          all_goals
            exact congrArg Port.westEdge (Fin.ext (decimal_field_inj hcore))
      | headEdge i =>
          cases q <;> simp [portTag] at htag
          rename_i j
          cases parity <;> cases parity' <;>
            simp [stem, parityName, string_toString, String.toList_append,
              List.append_assoc] at hcore
          all_goals
            exact congrArg Port.headEdge (Fin.ext (decimal_field_inj hcore))
      | launch => exact (hp rfl).elim

end Tile.Construction.Orientation.SelectKeyedPortInverse



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.SelectKeyedPortInverse in
open Tile.Construction.Family.SelectKeyedRoute (Key Port Phase spell stem launchSpell parityName phaseName keyName) in
theorem solution :
    ∀ (k : Fin 4) (parity parity' : Bool)
    (key key' : Key) (p q : Port)
    (h : spell k parity key p = spell k parity' key' q),
    p = q :=
  @Tile.Construction.Orientation.SelectKeyedPortInverse.spelled_port_inv_proof
end
