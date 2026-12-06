-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.G4SpellInj.spellFam_injective
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:17:40.526664+00:00
-- url     : https://prove2.me/submissions/cff62068-aeff-4425-870c-a9b0a232294c

import Theorems.hex_c1.hex_d2.Thm_Tile_Construction_Passes_Fup_G4SpellInj_inj_shRet
import Theorems.hex_fd.hex_b8.Thm_Tile_Construction_Passes_Fup_G4SpellInj_inj_shNp
import Theorems.hex_f4.hex_2b.Thm_Tile_Construction_Passes_Fup_G4SpellInj_inj_bridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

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

theorem fld_nat (n : Nat) : Fld (toString n) := by
  intro c hc hm
  have hd : c.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
    (by simpa using hc)
  simp only [sepChars, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd

theorem fld_ite (c : Prop) [Decidable c] {a b : String} (ha : Fld a) (hb : Fld b) :
    Fld (if c then a else b) := by
  split <;> assumption

theorem nat_inj {m n : Nat} (h : toString m = toString n) : m = n := Nat.repr_injective h

theorem ite_inj {a b : String} (hab : a ≠ b) {c c' : Bool}
    (h : (if c = true then a else b) = (if c' = true then a else b)) : c = c' := by
  cases c <;> cases c' <;> simp_all

section Peel

/-- `fld_split` with the remainders as character lists. -/
theorem fld_split_l {a c : String} {r r' : List Char} (ha : Fld a) (hc : Fld c)
    (hr : sepHeadB r = true) (hr' : sepHeadB r' = true) (h : a.toList ++ r = c.toList ++ r') :
    a = c ∧ r = r' :=
  have ⟨h1, h2⟩ := list_fld_split ha hc hr hr' h
  ⟨String.toList_injective h1, h2⟩

/-- A remainder that starts with a separator character. -/
theorem sh_comma (r : List Char) : sepHeadB (',' :: r) = true := rfl

theorem sh_rbrack (r : List Char) : sepHeadB (']' :: r) = true := rfl

theorem sh_hash (r : List Char) : sepHeadB ('#' :: r) = true := rfl

end Peel

end Tile.Construction.Passes.Fan.SpellInj



end

-- source: Tile.Construction.Passes.Fup.G4SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4SpellInj

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm fanBody fanLnBody)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Fan.SpellInj (Fld Apart sepChars fld_lit fld_nat fld_ite apart_ne nat_inj ite_inj)

theorem fld_par (p : Parity) : Fld (paritySpell p) := by
  cases p <;> exact fld_lit (by decide)

theorem fld_bit (b : Bool) : Fld (bitSpell b) := by
  cases b <;> exact fld_lit (by decide)

theorem fld_edge (e : StoreEdge) : Fld (storeEdgeSpell e) := by
  cases e <;> exact fld_lit (by decide)

theorem par_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bit_inj {p q : Bool} (h : bitSpell p = bitSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem edge_inj {p q : StoreEdge} (h : storeEdgeSpell p = storeEdgeSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

section Peel

/-- Equal shifted index numbers name the same index. -/
theorem fin_add_inj {m c : Nat} {i j : Fin m} (h : toString (i.val + c) = toString (j.val + c)) :
    i = j :=
  Fin.ext (Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj h))

end Peel

theorem inj_lo (j : Fin 9) (p : Parity) (n : ℕ) (g : Fam) (h : spellFam (.lo j p n) = spellFam g) :
    Fam.lo j p n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_ln (j : Fin 9) (p : Parity) (e : Fin 2) (g : Fam)
    (h : spellFam (.ln j p e) = spellFam g) :
    Fam.ln j p e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_bi (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.bi j p) = spellFam g) :
    Fam.bi j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_cp (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.cp j p) = spellFam g) :
    Fam.cp j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_branch (j : Fin 9) (p : Parity) (b : Bool) (g : Fam)
    (h : spellFam (.branch j p b) = spellFam g) :
    Fam.branch j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_q (j : Fin 9) (p : Parity) (b : Bool) (g : Fam) (h : spellFam (.q j p b) = spellFam g) :
    Fam.q j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_d (j : Fin 9) (p : Parity) (b : Bool) (g : Fam) (h : spellFam (.d j p b) = spellFam g) :
    Fam.d j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_sa (j : Fin 9) (p : Parity) (b : Bool) (g : Fam)
    (h : spellFam (.sa j p b) = spellFam g) :
    Fam.sa j p b = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_gIn (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.gIn j p) = spellFam g) :
    Fam.gIn j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_gEdge (j : Fin 9) (p : Parity) (i : Fin 62) (g : Fam)
    (h : spellFam (.gEdge j p i) = spellFam g) :
    Fam.gEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_gFork (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.gFork j p) = spellFam g) :
    Fam.gFork j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_reset (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.reset j p) = spellFam g) :
    Fam.reset j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_store (j : Fin 9) (p : Parity) (b : Bool) (e : StoreEdge) (g : Fam)
    (h : spellFam (.store j p b e) = spellFam g) :
    Fam.store j p b e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_np (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ) (g : Fam)
    (h : spellFam (.np j p b n) = spellFam g) :
    Fam.np j p b n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_jog (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2) (g : Fam)
    (h : spellFam (.jog j p b e) = spellFam g) :
    Fam.jog j p b e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_drop (j : Fin 9) (p : Parity) (b : Bool) (e : Fin 2) (g : Fam)
    (h : spellFam (.drop j p b e) = spellFam g) :
    Fam.drop j p b e = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_rep (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ) (g : Fam)
    (h : spellFam (.rep j p b n) = spellFam g) :
    Fam.rep j p b n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_ret (j : Fin 9) (p : Parity) (b : Bool) (n : ℕ) (g : Fam)
    (h : spellFam (.ret j p b n) = spellFam g) :
    Fam.ret j p b n = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_tEdge (j : Fin 9) (p : Parity) (i : ℕ) (g : Fam)
    (h : spellFam (.tEdge j p i) = spellFam g) :
    Fam.tEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_tFork (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.tFork j p) = spellFam g) :
    Fam.tFork j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_lStart (j : Fin 9) (p : Parity) (f : Bool) (g : Fam)
    (h : spellFam (.lStart j p f) = spellFam g) :
    Fam.lStart j p f = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_lEdge (j : Fin 9) (p : Parity) (f : Bool) (i : ℕ) (g : Fam)
    (h : spellFam (.lEdge j p f i) = spellFam g) :
    Fam.lEdge j p f i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_wIn (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.wIn j p) = spellFam g) :
    Fam.wIn j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_wEdge (j : Fin 9) (p : Parity) (i : ℕ) (g : Fam)
    (h : spellFam (.wEdge j p i) = spellFam g) :
    Fam.wEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_wArr (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.wArr j p) = spellFam g) :
    Fam.wArr j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_uStart (j : Fin 9) (p : Parity) (g : Fam) (h : spellFam (.uStart j p) = spellFam g) :
    Fam.uStart j p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_hEdge (j : Fin 9) (p : Parity) (i : ℕ) (g : Fam)
    (h : spellFam (.hEdge j p i) = spellFam g) :
    Fam.hEdge j p i = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_shLow (j : Fin 9) (p : Parity) (f : Bool) (i k : ℕ) (g : Fam)
    (h : spellFam (.shLow j p f i k) = spellFam g) :
    Fam.shLow j p f i k = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_shHead (j : Fin 9) (p : Parity) (i k : ℕ) (g : Fam)
    (h : spellFam (.shHead j p i k) = spellFam g) :
    Fam.shHead j p i k = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

theorem inj_fanLn (p : Parity) (g : Fam) (h : spellFam (.fanLn p) = spellFam g) :
    Fam.fanLn p = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

/-- **G4-d: the FUP spelling is injective on the occurring labels** (by grammar, family by
family). -/
theorem spellFam_injective_proof : Function.Injective spellFam := by
  intro f g h
  cases f
  · exact inj_lo (h := h)
  · exact inj_ln (h := h)
  · exact inj_bi (h := h)
  · exact inj_cp (h := h)
  · exact inj_branch (h := h)
  · exact inj_q (h := h)
  · exact inj_d (h := h)
  · exact inj_sa (h := h)
  · exact inj_gIn (h := h)
  · exact inj_gEdge (h := h)
  · exact inj_gFork (h := h)
  · exact inj_reset (h := h)
  · exact inj_store (h := h)
  · exact inj_np (h := h)
  · exact inj_jog (h := h)
  · exact inj_drop (h := h)
  · exact inj_rep (h := h)
  · exact inj_ret (h := h)
  · exact inj_bridge (h := h)
  · exact inj_shNp (h := h)
  · exact inj_shRet (h := h)
  · exact inj_tEdge (h := h)
  · exact inj_tFork (h := h)
  · exact inj_lStart (h := h)
  · exact inj_lEdge (h := h)
  · exact inj_wIn (h := h)
  · exact inj_wEdge (h := h)
  · exact inj_wArr (h := h)
  · exact inj_uStart (h := h)
  · exact inj_hEdge (h := h)
  · exact inj_shLow (h := h)
  · exact inj_shHead (h := h)
  · exact inj_fanLn (h := h)

end Tile.Construction.Passes.Fup.G4SpellInj



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.G4SpellInj in
open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS) in
open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm fanBody fanLnBody) in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell) in
open Tile.Construction.Passes.Fan.SpellInj (Fld Apart sepChars) in
theorem solution :
    Function.Injective spellFam :=
  @Tile.Construction.Passes.Fup.G4SpellInj.spellFam_injective_proof
end
