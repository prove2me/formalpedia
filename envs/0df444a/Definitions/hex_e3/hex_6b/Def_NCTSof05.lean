-- Prove2me | Definitions.hex_e3.hex_6b.Def_NCTSof05
-- name    : NCTSof05
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:02:35.127488+00:00
-- url     : https://prove2.me/theorems/e36be74a-e4d5-58ec-bb46-de91116bb5f5
-- title:
--   The effective subgroup test and perturbations of its action
-- statement:
--   The assignment of a subgroup test to a tailored game is primitive recursive. Normalized Hamming distance controls the effect on success probabilities of modifying a finite permutation action. The doubled action and separate challenge tests allow these bounds to be applied to the generators of the test.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Sofic/Local.lean
--   Companion modules in the same revision include MIPRE.Tailored.Data.Convert, MIPRE.Tailored.Sofic.AssocPrimrec, MIPRE.Tailored.Sofic.Hamming, MIPRE.Tailored.Sofic.Stability, MIPRE.Tailored.Sofic.Robust.

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_be.hex_df.Def_NCSubgroupTest

/- MIPRE.Tailored.Data.Convert -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# A tailored game description as a game description

`TailoredGameData.toGameData` turns a tailored game description into a `HaltingGameValue.GameData`
with the same game: the questions are the same vertices, the answers the bit vectors of length
`Λ` named by the numbers below `2 ^ Λ` (bit `i` of the number is coordinate `i`, `vecEquiv`), the
weights the same list, and the acceptance table every tuple the canonical decider accepts
(`acceptsN`, the decider on numbers). So the machinery written for game descriptions applies to
tailored ones: the quantum value is the same (`quantumValue_toGameData`), and it is r.e. from
below along a computable family (`ValueApprox.rePred_lt_quantumValue`), because the conversion is
primitive recursive (`primrec_toGameData`).
-/

namespace TailoredGameValue.TailoredGameData

open HaltingGameValue MIPRE.Cost

/-! ## Answers as numbers -/

/-- The bit vectors of length `L` as the numbers below `2 ^ L`: coordinate `i` is bit `i`. -/
def vecEquiv (L : ℕ) : Fin (2 ^ L) ≃ (Fin L → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl (Fin L)) finTwoEquiv)

theorem vecEquiv_apply (L : ℕ) (a : Fin (2 ^ L)) (i : Fin L) :
    vecEquiv L a i = (a : ℕ).testBit i := by
  have h : ((finFunctionFinEquiv.symm a i : Fin 2) : ℕ) = (a : ℕ) / 2 ^ (i : ℕ) % 2 :=
    finFunctionFinEquiv_symm_apply_val a i
  show finTwoEquiv (finFunctionFinEquiv.symm a i) = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  generalize hb : finFunctionFinEquiv.symm a i = b at h
  rw [← h]
  fin_cases b <;> rfl

/-! ## The answer length and the canonical decider, on numbers -/

variable (g : TailoredGameData)

/-- The answer length `Λ`, computed by a fold over the vertices. -/
def ansLenL : ℕ := ((List.range (g.nV + 1)).map g.lenAt).foldr max 0

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    rw [List.foldr_cons]
    exact max_le (h b List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem lenAt_le_ansLen (x : Fin (g.nV + 1)) : g.lenAt x ≤ g.ansLen :=
  Finset.le_sup (f := fun x : Fin (g.nV + 1) => g.lenAt x.val) (Finset.mem_univ x)

theorem ansLenL_eq : g.ansLenL = g.ansLen := by
  apply le_antisymm
  · refine foldr_max_le fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact g.lenAt_le_ansLen ⟨x, List.mem_range.1 hx⟩
  · refine Finset.sup_le fun x _ => le_foldr_max (List.mem_map.2 ⟨x.val, ?_, rfl⟩)
    exact List.mem_range.2 x.isLt

/-- The readable part of an answer given as a number. -/
def rdN (x a : ℕ) : List Bool := (List.range (g.lenRAt x)).map a.testBit

/-- The full answer, given as a number. -/
def flN (x a : ℕ) : List Bool := (List.range (g.lenAt x)).map a.testBit

/-- The parity of a list of bits, by a fold. -/
def parityB (l : List Bool) : Bool := l.foldr (fun b acc => !decide (b = acc)) false

theorem parityB_eq_false_iff (l : List Bool) : parityB l = false ↔ Even (l.count true) := by
  induction l with
  | nil => simp [parityB]
  | cons b l ih =>
    unfold parityB at ih ⊢
    rw [List.foldr_cons, List.count_cons]
    cases b <;> cases h : l.foldr (fun b acc => !decide (b = acc)) false <;>
      simp_all [Nat.even_add_one]

/-- Satisfaction of a linear constraint, as a Boolean function. -/
def satB (c v : List Bool) : Bool :=
  decide (c.length = v.length) &&
    !parityB ((List.range c.length).map fun i => c.getD i false && v.getD i false)

theorem zipWith_eq_range (c v : List Bool) (h : c.length = v.length) :
    List.zipWith (· && ·) c v =
      (List.range c.length).map fun i => c.getD i false && v.getD i false := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
    have hc : i < c.length := by simpa using h2
    have hv : i < v.length := h ▸ hc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]

theorem satB_iff (c v : List Bool) : satB c v = true ↔ Satisfies c v := by
  unfold satB Satisfies
  rw [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨h, ?_⟩
    rw [zipWith_eq_range c v h, ← parityB_eq_false_iff]
    exact hp
  · rintro ⟨h, he⟩
    refine ⟨h, ?_⟩
    rw [parityB_eq_false_iff, ← zipWith_eq_range c v h]
    exact he

/-- **The canonical decider on numbers**: answers given as numbers, read as bit vectors. -/
def acceptsN (x y a b : ℕ) : Bool :=
  (!decide (x = y) || decide (a = b)) && decide (a < 2 ^ g.lenAt x) &&
    decide (b < 2 ^ g.lenAt y) &&
    g.cons.all fun e =>
      !(decide (e.1 = x) && decide (e.2.1 = y) && decide (e.2.2.1 = g.rdN x a ++ g.rdN y b)) ||
        satB e.2.2.2 (g.flN x a ++ g.flN y b ++ [true])

/-- **The acceptance table**: every tuple of numbers in range that the decider accepts. -/
def accN : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).flatMap fun y =>
    (List.range (2 ^ g.ansLenL)).flatMap fun a =>
      (List.range (2 ^ g.ansLenL)).filterMap fun b =>
        if g.acceptsN x y a b = true then some (x, y, a, b) else none

/-- **A tailored game description as a game description.** -/
def toGameData : GameData := ⟨g.nV, 2 ^ g.ansLenL - 1, g.w, g.accN⟩

theorem mem_accN (x y a b : ℕ) :
    (x, y, a, b) ∈ g.accN ↔ x < g.nV + 1 ∧ y < g.nV + 1 ∧ a < 2 ^ g.ansLenL ∧
      b < 2 ^ g.ansLenL ∧ g.acceptsN x y a b = true := by
  simp only [accN, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨x', hx, y', hy, a', ha, b', hb, hab⟩
    split_ifs at hab with hacc
    cases hab
    exact ⟨hx, hy, ha, hb, hacc⟩
  · rintro ⟨hx, hy, ha, hb, hacc⟩
    exact ⟨x, hx, y, hy, a, ha, b, hb, by rw [if_pos hacc]⟩

/-! ## The canonical decider on numbers is the canonical decider -/

theorem wellFormatted_iff (x : Fin (g.nV + 1)) (a : Fin (2 ^ g.ansLen)) :
    g.WellFormatted x (vecEquiv _ a) ↔ (a : ℕ) < 2 ^ g.lenAt x := by
  unfold WellFormatted
  constructor
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    by_cases hL : i < g.ansLen
    · have := h ⟨i, hL⟩ hi
      rwa [vecEquiv_apply] at this
    · exact Nat.testBit_lt_two_pow (a.isLt.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  · intro h i hi
    rw [vecEquiv_apply]
    exact Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right two_pos hi))

theorem bit_vecEquiv (a : Fin (2 ^ g.ansLen)) {i : ℕ} (hi : i < g.ansLen) :
    bit (vecEquiv _ a) i = (a : ℕ).testBit i := by
  rw [bit, dif_pos hi, vecEquiv_apply]

theorem readable_vecEquiv (x : Fin (g.nV + 1)) (a : Fin (2 ^ g.ansLen)) :
    g.readable x (vecEquiv _ a) = g.rdN x a := by
  refine List.map_congr_left fun i hi => g.bit_vecEquiv a ?_
  have := List.mem_range.1 hi
  have hx := g.lenAt_le_ansLen x
  unfold lenAt at hx
  omega

theorem full_vecEquiv (x : Fin (g.nV + 1)) (a : Fin (2 ^ g.ansLen)) :
    g.full x (vecEquiv _ a) = g.flN x a := by
  refine List.map_congr_left fun i hi => g.bit_vecEquiv a ?_
  exact (List.mem_range.1 hi).trans_le (g.lenAt_le_ansLen x)

theorem elem_iff (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (s : Bool) :
    ((!(decide A && decide B && decide C) || s) = true) ↔ (A → B → C → s = true) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

/-- **The canonical decider on numbers is the canonical decider.** -/
theorem acceptsN_iff (x y : Fin (g.nV + 1)) (a b : Fin (2 ^ g.ansLen)) :
    g.acceptsN x y a b = true ↔ g.Accepts x y (vecEquiv _ a) (vecEquiv _ b) := by
  have hxy : (x : ℕ) = y ↔ x = y := Fin.val_inj
  have hab : (a : ℕ) = b ↔ vecEquiv _ a = vecEquiv _ b :=
    Fin.val_inj.trans (vecEquiv _).injective.eq_iff.symm
  have himp : ((!decide ((x : ℕ) = y) || decide ((a : ℕ) = b)) = true) ↔
      (x = y → vecEquiv _ a = vecEquiv _ b) := by
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff, hxy, hab]
    tauto
  unfold acceptsN Accepts
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, himp, decide_eq_true_iff,
    decide_eq_true_iff, ← g.wellFormatted_iff x a, ← g.wellFormatted_iff y b, List.all_eq_true]
  simp only [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun e _ => ?_
  rw [elem_iff, g.readable_vecEquiv, g.readable_vecEquiv, g.full_vecEquiv, g.full_vecEquiv,
    satB_iff]

/-! ## The same game -/

theorem toGameData_nA_succ : g.toGameData.nA + 1 = 2 ^ g.ansLen := by
  show 2 ^ g.ansLenL - 1 + 1 = _
  rw [g.ansLenL_eq]
  exact Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)

/-- The answers of the game description, as bit vectors. -/
def ansIdx : Fin (g.toGameData.nA + 1) ≃ (Fin g.ansLen → Bool) :=
  (finCongr g.toGameData_nA_succ).trans (vecEquiv g.ansLen)

theorem toGameData_μ (x y : Fin (g.nV + 1)) : g.toGameData.game.μ x y = g.game.μ x y := rfl

theorem toGameData_D (x y : Fin (g.nV + 1)) (a b : Fin (g.toGameData.nA + 1)) :
    g.toGameData.game.D x y a b = g.game.D x y (g.ansIdx a) (g.ansIdx b) := by
  refine (GameData.game_D g.toGameData x y a b).trans ?_
  change _ = decide (g.Accepts x y (g.ansIdx a) (g.ansIdx b))
  have hlt : ∀ c : Fin (g.toGameData.nA + 1), (c : ℕ) < 2 ^ g.ansLenL := fun c => by
    rw [g.ansLenL_eq, ← g.toGameData_nA_succ]; exact c.isLt
  have key : decide ((x.val, y.val, a.val, b.val) ∈ g.toGameData.acc) =
      decide (g.Accepts x y (g.ansIdx a) (g.ansIdx b)) := by
    rw [decide_eq_decide]
    change (x.val, y.val, a.val, b.val) ∈ g.accN ↔ _
    rw [g.mem_accN]
    simp only [x.isLt, y.isLt, hlt a, hlt b, true_and]
    exact g.acceptsN_iff x y (finCongr g.toGameData_nA_succ a) (finCongr g.toGameData_nA_succ b)
  split_ifs with h
  · obtain ⟨rfl, hne⟩ := h
    symm
    rw [decide_eq_false_iff_not]
    exact fun hacc => hne (g.ansIdx.injective (hacc.1 rfl))
  · exact key

/-- **The game description has the quantum value of the tailored one.** -/
theorem quantumValue_toGameData :
    MIPRE.quantumValue g.toGameData.game = MIPRE.quantumValue g.game :=
  MIPRE.quantumValue_eq_of_equiv g.game g.toGameData.game (Equiv.refl _) (Equiv.refl _) g.ansIdx
    g.ansIdx (fun x y => g.toGameData_μ x y) (fun x y a b => g.toGameData_D x y a b)

/-! ## The conversion is primitive recursive -/

section Primrec

theorem primrec_tuple : Primrec (equivTuple : TailoredGameData → _) :=
  Primrec.of_equiv (e := equivTuple)

theorem primrec_nV : Primrec fun g : TailoredGameData => g.nV :=
  Primrec.fst.comp primrec_tuple

theorem primrec_lenR : Primrec fun g : TailoredGameData => g.lenR :=
  Primrec.fst.comp (Primrec.snd.comp primrec_tuple)

theorem primrec_lenL : Primrec fun g : TailoredGameData => g.lenL :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_tuple))

theorem primrec_w : Primrec fun g : TailoredGameData => g.w :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_tuple)))

theorem primrec_cons : Primrec fun g : TailoredGameData => g.cons :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_tuple)))

theorem primrec_lenRAt : Primrec₂ fun (g : TailoredGameData) (x : ℕ) => g.lenRAt x :=
  (Primrec.list_getD 0).comp (primrec_lenR.comp Primrec.fst) Primrec.snd

theorem primrec_lenLAt : Primrec₂ fun (g : TailoredGameData) (x : ℕ) => g.lenLAt x :=
  (Primrec.list_getD 0).comp (primrec_lenL.comp Primrec.fst) Primrec.snd

theorem primrec_lenAt : Primrec₂ fun (g : TailoredGameData) (x : ℕ) => g.lenAt x :=
  Primrec.nat_add.comp primrec_lenRAt primrec_lenLAt

theorem primrec_ansLenL : Primrec fun g : TailoredGameData => g.ansLenL := by
  have hmap : Primrec fun g : TailoredGameData => (List.range (g.nV + 1)).map g.lenAt :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp primrec_nV)) primrec_lenAt
  exact (Primrec.list_foldr hmap (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun g => rfl

theorem primrec_testBit : Primrec₂ fun a i : ℕ => a.testBit i := by
  have h : PrimrecPred fun p : ℕ × ℕ => p.1 / 2 ^ p.2 % 2 = 1 :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 2))
      (Primrec.const 1)
  exact h.decide.of_eq fun p => Nat.testBit_eq_decide_div_mod_eq.symm

theorem primrec_rdN : Primrec fun q : TailoredGameData × ℕ × ℕ => q.1.rdN q.2.1 q.2.2 :=
  Primrec.list_map (Primrec.list_range.comp (primrec_lenRAt.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)))
    (primrec_testBit.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

theorem primrec_flN : Primrec fun q : TailoredGameData × ℕ × ℕ => q.1.flN q.2.1 q.2.2 :=
  Primrec.list_map (Primrec.list_range.comp (primrec_lenAt.comp Primrec.fst
    (Primrec.fst.comp Primrec.snd)))
    (primrec_testBit.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)

theorem primrec_parityB : Primrec parityB := by
  have hstep : Primrec₂ fun (_ : List Bool) (p : Bool × Bool) => !decide (p.1 = p.2) :=
    (Primrec.not.comp (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).decide).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const false) hstep).of_eq fun l => rfl

theorem primrec_satB : Primrec₂ satB := by
  have hlen : PrimrecPred fun p : List Bool × List Bool => p.1.length = p.2.length :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hmap : Primrec fun p : List Bool × List Bool =>
      (List.range p.1.length).map fun i => p.1.getD i false && p.2.getD i false :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (Primrec.and.comp ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst)
        Primrec.snd) ((Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact (Primrec.and.comp hlen.decide (Primrec.not.comp (primrec_parityB.comp hmap))).to₂.of_eq
    fun c v => rfl

/-- The per-constraint test of `acceptsN`, as a function of the description, the tuple and the
constraint entry. -/
def consTest (q : TailoredGameData × ℕ × ℕ × ℕ × ℕ) (e : ℕ × ℕ × List Bool × List Bool) : Bool :=
  !(decide (e.1 = q.2.1) && decide (e.2.1 = q.2.2.1) &&
      decide (e.2.2.1 = q.1.rdN q.2.1 q.2.2.2.1 ++ q.1.rdN q.2.2.1 q.2.2.2.2)) ||
    satB e.2.2.2 (q.1.flN q.2.1 q.2.2.2.1 ++ q.1.flN q.2.2.1 q.2.2.2.2 ++ [true])

set_option maxHeartbeats 1000000 in
theorem primrec_consTest : Primrec₂ consTest := by
  -- the components of the tuple and of the entry
  have hg : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.1.1 := Primrec.fst.comp Primrec.fst
  have hx : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ha : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hb : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have he1 : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.2.1 := Primrec.fst.comp Primrec.snd
  have he2 : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have he3 : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have he4 : Primrec fun p : (TailoredGameData × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × List Bool × List Bool) =>
      p.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrdx := primrec_rdN.comp (hg.pair (hx.pair ha))
  have hrdy := primrec_rdN.comp (hg.pair (hy.pair hb))
  have hflx := primrec_flN.comp (hg.pair (hx.pair ha))
  have hfly := primrec_flN.comp (hg.pair (hy.pair hb))
  have hc1 := (Primrec.eq.comp he1 hx).decide
  have hc2 := (Primrec.eq.comp he2 hy).decide
  have hc3 := (Primrec.eq.comp he3 (Primrec.list_append.comp hrdx hrdy)).decide
  have hsat := primrec_satB.comp he4
    (Primrec.list_append.comp (Primrec.list_append.comp hflx hfly) (Primrec.const [true]))
  exact (Primrec.or.comp (Primrec.not.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3))
    hsat).to₂.of_eq fun q e => rfl

theorem all_eq_foldr {α : Type*} (l : List α) (f : α → Bool) :
    l.all f = l.foldr (fun e b => f e && b) true := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.all_cons, ih, List.foldr_cons]

set_option maxHeartbeats 1000000 in
theorem primrec_acceptsN :
    Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ =>
      q.1.acceptsN q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hg : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ => q.1 := Primrec.fst
  have hx : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hy : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ => q.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ => q.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h1 := Primrec.or.comp (Primrec.not.comp (Primrec.eq.comp hx hy).decide)
    (Primrec.eq.comp ha hb).decide
  have h2 := (Primrec.nat_lt.comp ha
    (primrec_nat_pow.comp (Primrec.const 2) (primrec_lenAt.comp hg hx))).decide
  have h3 := (Primrec.nat_lt.comp hb
    (primrec_nat_pow.comp (Primrec.const 2) (primrec_lenAt.comp hg hy))).decide
  have h4 : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ × ℕ =>
      q.1.cons.foldr (fun e b => consTest q e && b) true :=
    Primrec.list_foldr (primrec_cons.comp hg) (Primrec.const true)
      (Primrec.and.comp (primrec_consTest.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4).of_eq fun q => ?_
  rw [acceptsN, all_eq_foldr]
  rfl

set_option maxHeartbeats 1000000 in
theorem primrec_accN : Primrec accN := by
  -- the innermost filter, over `b`, with the context `(g, x, y, a)`
  have hopt : Primrec₂ fun (q : TailoredGameData × ℕ × ℕ × ℕ) (b : ℕ) =>
      if q.1.acceptsN q.2.1 q.2.2.1 q.2.2.2 b = true then
        some (q.2.1, q.2.2.1, q.2.2.2, b) else none := by
    have hacc : PrimrecPred fun p : (TailoredGameData × ℕ × ℕ × ℕ) × ℕ =>
        p.1.1.acceptsN p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 = true :=
      Primrec.eq.comp (primrec_acceptsN.comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
              Primrec.snd))))) (Primrec.const true)
    exact (Primrec.ite hacc (Primrec.option_some.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
            Primrec.snd)))) (Primrec.const none)).to₂
  have hrangeA : Primrec fun q : TailoredGameData × ℕ × ℕ × ℕ =>
      List.range (2 ^ q.1.ansLenL) :=
    Primrec.list_range.comp (primrec_nat_pow.comp (Primrec.const 2)
      (primrec_ansLenL.comp Primrec.fst))
  have hA : Primrec₂ fun (q : TailoredGameData × ℕ × ℕ) (a : ℕ) =>
      (List.range (2 ^ q.1.ansLenL)).filterMap fun b =>
        if q.1.acceptsN q.2.1 q.2.2 a b = true then some (q.2.1, q.2.2, a, b) else none :=
    (Primrec.listFilterMap (hrangeA.comp ((Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))))
      (hopt.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.snd.comp Primrec.fst)))) Primrec.snd).to₂).to₂
  have hY : Primrec₂ fun (q : TailoredGameData × ℕ) (y : ℕ) =>
      (List.range (2 ^ q.1.ansLenL)).flatMap fun a =>
        (List.range (2 ^ q.1.ansLenL)).filterMap fun b =>
          if q.1.acceptsN q.2 y a b = true then some (q.2, y, a, b) else none :=
    (Primrec.list_flatMap (Primrec.list_range.comp (primrec_nat_pow.comp (Primrec.const 2)
      (primrec_ansLenL.comp (Primrec.fst.comp Primrec.fst))))
      (hA.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.snd.comp Primrec.fst)))
        Primrec.snd).to₂).to₂
  have hX : Primrec₂ fun (g : TailoredGameData) (x : ℕ) =>
      (List.range (g.nV + 1)).flatMap fun y =>
        (List.range (2 ^ g.ansLenL)).flatMap fun a =>
          (List.range (2 ^ g.ansLenL)).filterMap fun b =>
            if g.acceptsN x y a b = true then some (x, y, a, b) else none :=
    (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp
      (primrec_nV.comp Primrec.fst))) (hY.comp Primrec.fst Primrec.snd).to₂).to₂
  exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp primrec_nV))
    hX).of_eq fun g => rfl

/-- **The conversion is primitive recursive.** -/
theorem primrec_toGameData : Primrec toGameData :=
  ((Primrec.of_equiv_symm (e := GameData.equivTuple)).comp
    (primrec_nV.pair ((Primrec.nat_sub.comp (primrec_nat_pow.comp (Primrec.const 2)
      primrec_ansLenL) (Primrec.const 1)).pair (primrec_w.pair primrec_accN)))).of_eq fun _ => rfl

end Primrec

end TailoredGameValue.TailoredGameData

end

/- MIPRE.Tailored.Sofic.AssocPrimrec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The associated test is primitive recursive

`primrec_assocTest`: the map from a tailored game description to the description of its
associated subgroup test (`assocTest`, Definition I:2086) is primitive recursive, so it composes
with the halting reduction. Each of its constructions is a composition of list operations with a
`Primrec` lemma in Mathlib; three are rewritten first into a form those lemmas cover:
`allBits` as an iterate (`allBits_eq_iterate`), `List.dedup` as a fold (`dedup_eq_foldr`), and the
enumeration of the fixed literals by `List.range` (`zipIdx_map_eq`).
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue TailoredGameData

/-! ## Rewritings -/

/-- One step of `allBits`. -/
def allBitsStep (acc : List (List Bool)) : List (List Bool) :=
  acc.flatMap fun r => [false :: r, true :: r]

theorem allBits_eq_iterate (n : ℕ) : allBits n = allBitsStep^[n] [[]] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- Deduplication as a fold: keep an element unless it occurs later. -/
def dedupStep {α : Type*} [DecidableEq α] (a : α) (acc : List α) : List α :=
  if acc.idxOf a < acc.length then acc else a :: acc

theorem dedup_eq_foldr {α : Type*} [DecidableEq α] (l : List α) :
    l.dedup = l.foldr dedupStep [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, ← ih, dedupStep]
    by_cases h : a ∈ l
    · rw [List.dedup_cons_of_mem h, if_pos (List.idxOf_lt_length_iff.2 (List.mem_dedup.2 h))]
    · rw [List.dedup_cons_of_notMem h,
        if_neg (fun h' => h (List.mem_dedup.1 (List.idxOf_lt_length_iff.1 h')))]

theorem zipIdx_map_eq {α : Type*} (l : List (α × Bool)) (d : α × Bool) :
    l.zipIdx.map (fun p => (p.2, p.1.2)) =
      (List.range l.length).map fun i => (i, (l.getD i d).2) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_zipIdx] at h1
    simp [List.getElem_zipIdx, List.getD, List.getElem?_eq_getElem h1]

theorem filter_eq_filterMap {α : Type*} (p : α → Bool) (l : List α) :
    l.filter p = l.filterMap fun a => if p a then some a else none := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-! ## Primitive recursion -/

section Primrec

open Primrec

/-- The arguments `(g, x, y)` of the per-pair constructions. -/
abbrev Q := TailoredGameData × ℕ × ℕ

theorem primrec_ansLen : Primrec fun g : TailoredGameData => g.ansLen :=
  primrec_ansLenL.of_eq fun g => g.ansLenL_eq

theorem primrec_genW : Primrec genW :=
  (list_cons.comp (Primrec.id.pair (const false)) (const [])).of_eq fun _ => rfl

theorem primrec_invW : Primrec invW :=
  (list_reverse.comp (list_map Primrec.id
    ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂)).of_eq fun _ => rfl

theorem primrec_commW : Primrec₂ commW :=
  (list_append.comp (list_append.comp (list_append.comp fst snd) (primrec_invW.comp fst))
    (primrec_invW.comp snd)).to₂.of_eq fun _ _ => rfl

theorem primrec_wJ : Primrec fun _ : Q => wJ := const _

/-- `genX`, on `(g, x, i)`. -/
theorem primrec_genX : Primrec fun q : Q => genX q.1 q.2.1 q.2.2 :=
  (nat_add.comp (nat_add.comp (const 1) (nat_mul.comp (fst.comp snd)
    (primrec_ansLen.comp fst))) (snd.comp snd)).of_eq fun _ => rfl

theorem primrec_wX : Primrec fun q : Q => wX q.1 q.2.1 q.2.2 :=
  primrec_genW.comp primrec_genX

/-- `wX g x` applied to `i`, with `(g, x)` in context. -/
theorem primrec_wX₂ : Primrec₂ fun (q : TailoredGameData × ℕ) (i : ℕ) => wX q.1 q.2 i :=
  (primrec_wX.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂

theorem primrec_varsAt : Primrec₂ fun (g : TailoredGameData) (x : ℕ) => varsAt g x :=
  (list_map (list_range.comp primrec_lenAt) primrec_wX₂).to₂.of_eq fun _ _ => rfl

/-- `g` of the arguments. -/
theorem pg : Primrec fun q : Q => q.1 := fst
/-- `x` of the arguments. -/
theorem px : Primrec fun q : Q => q.2.1 := fst.comp snd
/-- `y` of the arguments. -/
theorem py : Primrec fun q : Q => q.2.2 := snd.comp snd

theorem primrec_varsX : Primrec fun q : Q => varsAt q.1 q.2.1 := primrec_varsAt.comp pg px
theorem primrec_varsY : Primrec fun q : Q => varsAt q.1 q.2.2 := primrec_varsAt.comp pg py

set_option maxHeartbeats 1000000 in
theorem primrec_fixedLits : Primrec fun q : Q => fixedLits q.1 q.2.1 q.2.2 := by
  have hV := list_append.comp primrec_varsX primrec_varsY
  have h1 : Primrec fun q : Q => (varsAt q.1 q.2.1 ++ varsAt q.1 q.2.2).map
      (fun X => (commW wJ X, true)) :=
    list_map hV ((primrec_commW.comp (const wJ) snd).pair (const true)).to₂
  have h2 : Primrec fun q : Q => (varsAt q.1 q.2.1 ++ varsAt q.1 q.2.2).map
      (fun X => (X ++ X, true)) :=
    list_map hV ((list_append.comp snd snd).pair (const true)).to₂
  have hsq : ∀ v : Q → ℕ, Primrec v → Primrec fun q : Q =>
      (varsAt q.1 (v q)).flatMap (fun X => (varsAt q.1 (v q)).map fun X' => (commW X X', true)) :=
    fun v hv => list_flatMap (primrec_varsAt.comp pg hv)
      (list_map (primrec_varsAt.comp (fst.comp fst) (hv.comp fst))
        ((primrec_commW.comp (snd.comp fst) snd).pair (const true)).to₂).to₂
  exact (list_append.comp (list_append.comp (list_append.comp (list_append.comp
    (const [(wJ, false), (wJ ++ wJ, true)]) h1) h2) (hsq _ px)) (hsq _ py)).of_eq fun _ => rfl

theorem primrec_readVars : Primrec fun q : Q => readVars q.1 q.2.1 q.2.2 :=
  (list_append.comp (list_map (list_range.comp (primrec_lenRAt.comp pg px))
      (primrec_wX₂.comp (pg.pair px |>.comp fst) snd).to₂)
    (list_map (list_range.comp (primrec_lenRAt.comp pg py))
      (primrec_wX₂.comp (pg.pair py |>.comp fst) snd).to₂)).of_eq fun _ => rfl

theorem primrec_readWords : Primrec fun q : Q => readWords q.1 q.2.1 q.2.2 :=
  (list_flatMap primrec_readVars (list_cons.comp snd (list_cons.comp
    (list_append.comp (const wJ) snd) (const []))).to₂).of_eq fun _ => rfl

theorem primrec_consAt : Primrec fun q : Q => consAt q.1 q.2.1 q.2.2 := by
  have hp : PrimrecPred fun p : Q × (ℕ × ℕ × List Bool × List Bool) =>
      p.2.1 = p.1.2.1 ∧ p.2.2.1 = p.1.2.2 :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (px.comp fst))
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (py.comp fst))
  refine (listFilterMap (primrec_cons.comp pg)
    (Primrec.ite hp (option_some.comp snd) (const none)).to₂).of_eq fun q => ?_
  rw [consAt, filter_eq_filterMap]
  congr 1
  funext e
  by_cases h : e.1 = q.2.1 ∧ e.2.1 = q.2.2 <;> simp [h]

/-- `(g, x, y)` of a pair whose first component is the arguments. -/
abbrev Q₂ (β : Type) := Q × β

set_option maxHeartbeats 1000000 in
theorem primrec_consWord : Primrec₂ fun (q : Q) (c : List Bool) => consWord q.1 q.2.1 q.2.2 c := by
  have hlx : Primrec fun p : Q × List Bool => lenAt p.1.1 p.1.2.1 :=
    primrec_lenAt.comp (pg.comp fst) (px.comp fst)
  have hly : Primrec fun p : Q × List Bool => lenAt p.1.1 p.1.2.2 :=
    primrec_lenAt.comp (pg.comp fst) (py.comp fst)
  have hlen : PrimrecPred fun p : Q × List Bool =>
      p.2.length = lenAt p.1.1 p.1.2.1 + lenAt p.1.1 p.1.2.2 + 1 :=
    Primrec.eq.comp (list_length.comp snd) (succ.comp (nat_add.comp hlx hly))
  have hbJ : PrimrecPred fun p : Q × List Bool =>
      p.2.getD (lenAt p.1.1 p.1.2.1 + lenAt p.1.1 p.1.2.2) false = true :=
    Primrec.eq.comp ((list_getD false).comp snd (nat_add.comp hlx hly)) (const true)
  have hJ : Primrec fun p : Q × List Bool =>
      if p.2.getD (lenAt p.1.1 p.1.2.1 + lenAt p.1.1 p.1.2.2) false = true then wJ else [] :=
    Primrec.ite hbJ (const wJ) (const [])
  -- the selected variables at `x`, then at `y`
  have hsel : ∀ (v : Q × List Bool → ℕ) (off : Q × List Bool → ℕ), Primrec v → Primrec off →
      Primrec fun p : Q × List Bool => ((List.range (lenAt p.1.1 (v p))).filterMap fun i =>
        if p.2.getD (off p + i) false = true then some i else none).flatMap (wX p.1.1 (v p)) :=
    fun v off hv hoff => list_flatMap (listFilterMap (list_range.comp (primrec_lenAt.comp
      (pg.comp fst) hv)) (Primrec.ite (Primrec.eq.comp ((list_getD false).comp (snd.comp fst)
        (nat_add.comp (hoff.comp fst) snd)) (const true)) (option_some.comp snd)
          (const none)).to₂) (primrec_wX₂.comp ((pg.comp fst).comp fst |>.pair (hv.comp fst))
            snd).to₂
  have hX := hsel (fun p => p.1.2.1) (fun _ => 0) (px.comp fst) (const 0)
  have hY := hsel (fun p => p.1.2.2) (fun p => lenAt p.1.1 p.1.2.1) (py.comp fst) hlx
  refine (Primrec.ite hlen (list_append.comp (list_append.comp hJ hX) hY)
    (const wJ)).to₂.of_eq fun q c => ?_
  simp only [consWord, filter_eq_filterMap, zero_add]

theorem primrec_dedupStep {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (dedupStep (α := α)) := by
  have h : PrimrecPred fun p : α × List α => p.2.idxOf p.1 < p.2.length :=
    Primrec.nat_lt.comp (list_idxOf.comp fst snd) (list_length.comp snd)
  exact (Primrec.ite h snd (list_cons.comp fst snd)).to₂

/-- `List.idxOf` on words, with the structural `BEq` of lists, is the one with the `BEq` of
decidable equality, which Mathlib's `Primrec.list_idxOf` is stated for. -/
theorem idxOf_word (l : List Word) (w : Word) :
    l.idxOf w = @List.idxOf _ instBEqOfDecidableEq w l := by
  unfold List.idxOf
  congr 1
  funext v
  by_cases h : v = w <;> simp [h]

theorem primrec_consWords : Primrec fun q : Q => consWords q.1 q.2.1 q.2.2 := by
  have hmap : Primrec fun q : Q => (consAt q.1 q.2.1 q.2.2).map fun e =>
      consWord q.1 q.2.1 q.2.2 e.2.2.2 :=
    list_map primrec_consAt (primrec_consWord.comp fst (snd.comp (snd.comp (snd.comp snd)))).to₂
  have hstep : Primrec₂ fun (_ : Q) (p : Word × List Word) => dedupStep p.1 p.2 :=
    ((primrec_dedupStep (α := Word)).comp fst snd).comp₂ (Primrec₂.right)
  refine (list_foldr hmap (const []) hstep).of_eq fun q => ?_
  rw [consWords, dedup_eq_foldr]

theorem primrec_words : Primrec fun q : Q => words q.1 q.2.1 q.2.2 :=
  (list_append.comp (list_append.comp (list_map primrec_fixedLits (fst.comp snd).to₂)
    primrec_readWords) primrec_consWords).of_eq fun _ => rfl

theorem primrec_fixedLen : Primrec fun p : Q × List Bool =>
    (fixedLits p.1.1 p.1.2.1 p.1.2.2).length :=
  list_length.comp (primrec_fixedLits.comp fst)

theorem primrec_readLen : Primrec fun p : Q × List Bool =>
    (readWords p.1.1 p.1.2.1 p.1.2.2).length :=
  list_length.comp (primrec_readWords.comp fst)

/-- The fixed literals of a clause, enumerated. -/
def clauseFixed (p : Q × List Bool) : List (ℕ × Bool) :=
  (List.range (fixedLits p.1.1 p.1.2.1 p.1.2.2).length).map fun i =>
    (i, ((fixedLits p.1.1 p.1.2.1 p.1.2.2).getD i ([], false)).2)

/-- The readable literals of a clause. -/
def clauseRead (p : Q × List Bool) : List (ℕ × Bool) :=
  (List.range (readVars p.1.1 p.1.2.1 p.1.2.2).length).map fun t =>
    ((fixedLits p.1.1 p.1.2.1 p.1.2.2).length + 2 * t +
      (if p.2.getD t false = true then 1 else 0), true)

/-- The constraint literals of a clause. -/
def clauseCons (p : Q × List Bool) : List (ℕ × Bool) :=
  ((consAt p.1.1 p.1.2.1 p.1.2.2).filterMap fun e => if e.2.2.1 = p.2 then some e else none).map
    fun e => ((fixedLits p.1.1 p.1.2.1 p.1.2.2).length + (readWords p.1.1 p.1.2.1 p.1.2.2).length +
      @List.idxOf _ instBEqOfDecidableEq (consWord p.1.1 p.1.2.1 p.1.2.2 e.2.2.2)
        (consWords p.1.1 p.1.2.1 p.1.2.2), true)

theorem clause_eq (q : Q) (r : List Bool) :
    clause q.1 q.2.1 q.2.2 r = clauseFixed (q, r) ++ clauseRead (q, r) ++ clauseCons (q, r) := by
  simp only [clause, clauseFixed, clauseRead, clauseCons, filter_eq_filterMap,
    zipIdx_map_eq _ ([], false), decide_eq_true_eq, idxOf_word]

set_option maxHeartbeats 1000000 in
theorem primrec_clauseFixed : Primrec clauseFixed :=
  list_map (list_range.comp primrec_fixedLen) (snd.pair (snd.comp ((list_getD ([], false)).comp
    (primrec_fixedLits.comp (fst.comp fst)) snd))).to₂

set_option maxHeartbeats 1000000 in
theorem primrec_clauseRead : Primrec clauseRead :=
  list_map (list_range.comp (list_length.comp (primrec_readVars.comp fst)))
    ((nat_add.comp (nat_add.comp (primrec_fixedLen.comp fst) (nat_mul.comp (const 2) snd))
      (Primrec.ite (Primrec.eq.comp ((list_getD false).comp (snd.comp fst) snd) (const true))
        (const 1) (const 0))).pair (const true)).to₂

set_option maxHeartbeats 1000000 in
theorem primrec_clauseCons : Primrec clauseCons :=
  list_map (listFilterMap (primrec_consAt.comp fst) (Primrec.ite (Primrec.eq.comp
    (fst.comp (snd.comp (snd.comp snd))) (snd.comp fst)) (option_some.comp snd)
      (const none)).to₂)
    ((nat_add.comp (nat_add.comp (primrec_fixedLen.comp fst) (primrec_readLen.comp fst))
      (list_idxOf.comp (primrec_consWord.comp (fst.comp fst) (snd.comp (snd.comp (snd.comp snd))))
        (primrec_consWords.comp (fst.comp fst)))).pair (const true)).to₂

theorem primrec_clause : Primrec₂ fun (q : Q) (r : List Bool) => clause q.1 q.2.1 q.2.2 r :=
  (list_append.comp (list_append.comp primrec_clauseFixed primrec_clauseRead)
    primrec_clauseCons).to₂.of_eq fun q r => (clause_eq q r).symm

theorem primrec_allBitsStep : Primrec allBitsStep :=
  (list_flatMap Primrec.id (list_cons.comp (list_cons.comp (const false) snd)
    (list_cons.comp (list_cons.comp (const true) snd) (const []))).to₂).of_eq fun _ => rfl

theorem primrec_allBits : Primrec allBits :=
  (nat_iterate Primrec.id (const [[]]) (primrec_allBitsStep.comp snd).to₂).of_eq
    fun n => (allBits_eq_iterate n).symm

theorem primrec_clauses : Primrec fun q : Q => clauses q.1 q.2.1 q.2.2 :=
  (list_map (primrec_allBits.comp (nat_add.comp (primrec_lenRAt.comp pg px)
    (primrec_lenRAt.comp pg py))) primrec_clause).of_eq fun _ => rfl

theorem primrec_challenge : Primrec fun p : ℕ × Q => challenge p.2.1 p.1 p.2.2.1 p.2.2.2 :=
  (fst.pair ((primrec_words.comp snd).pair (primrec_clauses.comp snd))).of_eq fun _ => rfl

theorem primrec_questionWeight : Primrec fun q : Q => (wts q.1).questionWeight q.2.1 q.2.2 := by
  have hf : Primrec fun q : Q => (q.1.w.filterMap fun t =>
      if t.1 = q.2.1 ∧ t.2.1 = q.2.2 then some t else none).map fun t => t.2.2 :=
    list_map (listFilterMap (primrec_w.comp pg) (Primrec.ite (PrimrecPred.and
      (Primrec.eq.comp (fst.comp snd) (px.comp fst))
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (py.comp fst))) (option_some.comp snd)
        (const none)).to₂) (snd.comp (snd.comp snd)).to₂
  refine (list_foldr hf (const 0) (nat_add.comp (fst.comp snd)
    (snd.comp snd)).to₂).of_eq fun q => ?_
  rw [← List.sum_eq_foldr]
  simp only [HaltingGameValue.GameData.questionWeight, wts, filter_eq_filterMap,
    decide_eq_true_eq]

/-- The total weight, as a sum over lists. -/
def totalWeightL (g : TailoredGameData) : ℕ :=
  ((List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
    (wts g).questionWeight x y).sum

theorem sum_fin_eq_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ∑ x : Fin (n + 1), f x = ((List.range (n + 1)).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range f, ← List.toFinset_range,
    List.sum_toFinset _ (List.nodup_range)]

theorem sum_flatMap_nat {α : Type*} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem totalWeight_eq (g : TailoredGameData) : (wts g).totalWeight = totalWeightL g := by
  rw [HaltingGameValue.GameData.totalWeight, totalWeightL, sum_flatMap_nat]
  have : (wts g).nX = g.nV := rfl
  rw [this, sum_fin_eq_sum_range g.nV (fun x => ∑ y : Fin (g.nV + 1),
    (wts g).questionWeight x y)]
  congr 1
  apply List.map_congr_left
  intro x _
  exact sum_fin_eq_sum_range g.nV _

theorem primrec_totalWeightL : Primrec totalWeightL := by
  have hl : Primrec fun g : TailoredGameData =>
      (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
        (wts g).questionWeight x y :=
    list_flatMap (list_range.comp (succ.comp primrec_nV))
      (list_map (list_range.comp (succ.comp (primrec_nV.comp fst)))
        (primrec_questionWeight.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂).to₂
  exact (list_foldr hl (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq
    fun g => (List.sum_eq_foldr).symm

theorem primrec_nGen : Primrec nGen :=
  (nat_add.comp (const 1) (nat_mul.comp (succ.comp primrec_nV) primrec_ansLen)).of_eq
    fun _ => rfl

set_option maxHeartbeats 1000000 in
/-- **The associated test is primitive recursive.** -/
theorem primrec_assocTest : Primrec assocTest := by
  have hgrid : Primrec fun g : TailoredGameData =>
      (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
        challenge g ((wts g).questionWeight x y) x y :=
    list_flatMap (list_range.comp (succ.comp primrec_nV))
      (list_map (list_range.comp (succ.comp (primrec_nV.comp fst)))
        (primrec_challenge.comp ((primrec_questionWeight.comp ((fst.comp fst).pair
          ((snd.comp fst).pair snd))).pair ((fst.comp fst).pair ((snd.comp fst).pair
            snd)))).to₂).to₂
  have hch : Primrec fun g : TailoredGameData =>
      if totalWeightL g = 0 then [challenge g 1 0 0] else
        (List.range (g.nV + 1)).flatMap fun x => (List.range (g.nV + 1)).map fun y =>
          challenge g ((wts g).questionWeight x y) x y :=
    Primrec.ite (Primrec.eq.comp primrec_totalWeightL (const 0))
      (list_cons.comp (primrec_challenge.comp ((const 1).pair (Primrec.id.pair
        ((const 0).pair (const 0))))) (const [])) hgrid
  refine ((Primrec.of_equiv_symm (e := SubgroupTestData.equivTuple)).comp
    (primrec_nGen.pair hch)).of_eq fun g => ?_
  simp only [assocTest, totalWeight_eq]
  rfl

end Primrec

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Hamming -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The normalized Hamming distance on permutations

Paper I (arXiv:2408.00110), I:1351–1370: the normalized Hamming distance
`d_H(a, b) = P_p[a p ≠ b p]` between two permutations of one finite set. We work with the
number `diffCard a b` of points where `a` and `b` differ, and `dH a b = diffCard a b / |α|`.

The facts used by the robustness claim and the stability claims: the triangle inequality, the
product bound `d(a b, a' b') ≤ d(a, a') + d(b, b')` (the paper's "iterated triangle inequality"),
inversion invariance `d(a⁻¹, b⁻¹) = d(a, b)`, and the count of the points a commutator moves.
-/

namespace MIPRE.Tailored.Sofic

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of points at which two permutations differ. -/
def diffCard (a b : Equiv.Perm α) : ℕ := (univ.filter fun p => a p ≠ b p).card

/-- The normalized Hamming distance (I:1356): the fraction of points at which two permutations
differ. -/
noncomputable def dH (a b : Equiv.Perm α) : ℝ := (diffCard a b : ℝ) / Fintype.card α

omit [Fintype α] [DecidableEq α] in
@[simp] theorem perm_inv_apply_self' (a : Equiv.Perm α) (x : α) : a⁻¹ (a x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

omit [Fintype α] [DecidableEq α] in
@[simp] theorem perm_apply_inv_self' (a : Equiv.Perm α) (x : α) : a (a⁻¹ x) = x :=
  (Equiv.eq_symm_apply a).mp rfl

omit [DecidableEq α] in
/-- Composing a predicate with a permutation does not change how many points satisfy it. -/
theorem card_filter_comp_perm (e : Equiv.Perm α) (P : α → Prop) [DecidablePred P] :
    (univ.filter fun p => P (e p)).card = (univ.filter P).card :=
  Finset.card_equiv e (by simp)

theorem diffCard_comm (a b : Equiv.Perm α) : diffCard a b = diffCard b a := by
  unfold diffCard; congr 1; ext p; simp [ne_comm]

@[simp] theorem diffCard_self (a : Equiv.Perm α) : diffCard a a = 0 := by
  simp [diffCard]

theorem diffCard_le_card (a b : Equiv.Perm α) : diffCard a b ≤ Fintype.card α :=
  (card_filter_le _ _).trans (by simp)

/-- The triangle inequality. -/
theorem diffCard_triangle (a b c : Equiv.Perm α) : diffCard a c ≤ diffCard a b + diffCard b c := by
  unfold diffCard
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p
  simp only [mem_filter, mem_univ, true_and, mem_union]
  intro h
  by_contra h'
  rw [not_or, not_not, not_not] at h'
  exact h (h'.1.trans h'.2)

/-- The product bound: `d(a b, a' b') ≤ d(a, a') + d(b, b')`. -/
theorem diffCard_mul (a a' b b' : Equiv.Perm α) :
    diffCard (a * b) (a' * b') ≤ diffCard a a' + diffCard b b' := by
  have h2 : (univ.filter fun p => a (b p) ≠ a' (b p)).card = diffCard a a' :=
    card_filter_comp_perm b (fun q => a q ≠ a' q)
  unfold diffCard at h2 ⊢
  rw [← h2]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p
  simp only [mem_filter, mem_univ, true_and, mem_union]
  intro h
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
  by_cases hb : b p = b' p
  · left; rwa [← hb] at h
  · right; exact hb

/-- Inversion does not change the distance. -/
theorem diffCard_inv (a b : Equiv.Perm α) : diffCard a⁻¹ b⁻¹ = diffCard a b := by
  unfold diffCard
  rw [← card_filter_comp_perm a]
  congr 1
  ext q
  simp only [mem_filter, mem_univ, true_and, perm_inv_apply_self']
  constructor
  · intro h h'; apply h; rw [h']; simp
  · intro h h'; apply h
    have := congrArg b h'
    simp only [perm_apply_inv_self'] at this
    exact this.symm

/-- The points a commutator `a b a⁻¹ b⁻¹` moves are as many as those at which `a` and `b` do not
commute. -/
theorem card_commutator_moves (a b : Equiv.Perm α) :
    (univ.filter fun q => (a * b * a⁻¹ * b⁻¹) q ≠ q).card =
      (univ.filter fun r => a (b r) ≠ b (a r)).card := by
  rw [← card_filter_comp_perm (b * a)]
  congr 1
  ext r
  simp [Equiv.Perm.mul_apply]

theorem dH_nonneg (a b : Equiv.Perm α) : 0 ≤ dH a b := by
  unfold dH; positivity

theorem dH_le_one (a b : Equiv.Perm α) : dH a b ≤ 1 := by
  unfold dH
  rcases (Nat.eq_zero_or_pos (Fintype.card α)) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast diffCard_le_card a b

theorem dH_comm (a b : Equiv.Perm α) : dH a b = dH b a := by
  unfold dH; rw [diffCard_comm]

theorem dH_triangle (a b c : Equiv.Perm α) : dH a c ≤ dH a b + dH b c := by
  unfold dH
  rw [← add_div]
  gcongr
  exact_mod_cast diffCard_triangle a b c

theorem dH_mul (a a' b b' : Equiv.Perm α) : dH (a * b) (a' * b') ≤ dH a a' + dH b b' := by
  unfold dH
  rw [← add_div]
  gcongr
  exact_mod_cast diffCard_mul a a' b b'

theorem dH_inv (a b : Equiv.Perm α) : dH a⁻¹ b⁻¹ = dH a b := by
  unfold dH; rw [diffCard_inv]

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Stability -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Stability of involutions, fixed-point-free involutions and commuting involutions

The group-stability facts of paper I's interlude (I:2558–2649), in the form the perturbation
argument (Proposition I:2267) uses them:

* `invFix` (Claim I:2561): a permutation `ζ` is within `#{x | ζ² x ≠ x}` points of an involution,
  the one that agrees with `ζ` where `ζ² x = x` and fixes the other points.
* `fpfFix` (Claim I:2582): an involution `τ` commuting with a fixed-point-free involution `s` is
  within `#{x | τ x = x}` points of a fixed-point-free involution: send the fixed points of `τ`
  along `s`. The paper instead pads an odd set by a point and matches the fixed points; here the
  perturbation first doubles the action, which supplies `s` (the swap of the two copies) and
  makes every set even.
* `commFix` (Claims I:2600 and I:2643, combined): involutions `X i`, `i < ℓ`, with a central
  involution `J`, and readable ones (`i < ℓR`) acting as `1` or `J`, all hold at every point of
  the set `U` of points `p` such that every ordered product `X_{i₁} ⋯ X_{iᵣ} p` (and the same
  at `J p`) is a point at which these relations hold. `U` is invariant under every `X i` and `J`,
  so restricting the `X i` to `U` and setting them to the identity off it gives commuting
  involutions, commuting with `J`, the readable ones aligned with `J`, and at most
  `2^{ℓ+1}` times the number of bad points are changed. This replaces the paper's
  Glebsky–Rivera step (Claim I:2643, applied to `F₂^ℓ` with a `4^ℓ` loss) and its separate
  repairs of the involution, commutation-with-`J` and readability conditions, with a `2^{ℓ+1}`
  loss.
-/

namespace MIPRE.Tailored.Sofic

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Almost involutions -/

/-- The involution near a permutation `ζ` (Claim I:2561): `ζ` where `ζ² x = x`, the identity
elsewhere. -/
def invFix (ζ : Equiv.Perm α) : Equiv.Perm α :=
  Function.Involutive.toPerm (fun x => if ζ (ζ x) = x then ζ x else x) (by
    intro x
    by_cases h : ζ (ζ x) = x
    · simp [h]
    · simp [h])

omit [Fintype α] in
theorem invFix_apply (ζ : Equiv.Perm α) (x : α) :
    invFix ζ x = if ζ (ζ x) = x then ζ x else x := rfl

omit [Fintype α] in
theorem invFix_invol (ζ : Equiv.Perm α) (x : α) : invFix ζ (invFix ζ x) = x :=
  Function.Involutive.toPerm_involutive _ x

theorem diffCard_invFix (ζ : Equiv.Perm α) :
    diffCard (invFix ζ) ζ ≤ (univ.filter fun x => ζ (ζ x) ≠ x).card := by
  unfold diffCard
  refine card_le_card ?_
  intro x
  simp only [mem_filter, mem_univ, true_and]
  intro h h'
  apply h
  rw [invFix_apply, if_pos h']

omit [Fintype α] in
theorem invFix_comm (ζ s : Equiv.Perm α) (h : ∀ x, ζ (s x) = s (ζ x)) (x : α) :
    invFix ζ (s x) = s (invFix ζ x) := by
  simp only [invFix_apply, h]
  by_cases hx : ζ (ζ x) = x
  · simp [hx]
  · rw [if_neg hx, if_neg (fun h' => hx (s.injective h'))]

/-! ## Almost fixed-point-free involutions -/

/-- The fixed-point-free involution near an involution `τ` that commutes with a fixed-point-free
involution `s` (Claim I:2582): `s` on the fixed points of `τ`, `τ` elsewhere. -/
def fpfFix (τ s : Equiv.Perm α) (hτ : ∀ x, τ (τ x) = x) (hs : ∀ x, s (s x) = x)
    (hc : ∀ x, τ (s x) = s (τ x)) : Equiv.Perm α :=
  Function.Involutive.toPerm (fun x => if τ x = x then s x else τ x) (by
    intro x
    by_cases h : τ x = x
    · have h' : τ (s x) = s x := by rw [hc, h]
      simp [h, h', hs]
    · have h' : τ (τ x) ≠ τ x := by rw [hτ]; exact fun e => h e.symm
      dsimp only
      rw [if_neg h, if_neg h', hτ])

variable {τ s : Equiv.Perm α} {hτ : ∀ x, τ (τ x) = x} {hs : ∀ x, s (s x) = x}
  {hc : ∀ x, τ (s x) = s (τ x)}

omit [Fintype α] in
theorem fpfFix_apply (x : α) :
    fpfFix τ s hτ hs hc x = if τ x = x then s x else τ x := rfl

omit [Fintype α] in
theorem fpfFix_invol (x : α) : fpfFix τ s hτ hs hc (fpfFix τ s hτ hs hc x) = x :=
  Function.Involutive.toPerm_involutive _ x

omit [Fintype α] in
theorem fpfFix_free (hfree : ∀ x, s x ≠ x) (x : α) : fpfFix τ s hτ hs hc x ≠ x := by
  rw [fpfFix_apply]
  split_ifs with h
  · exact hfree x
  · exact h

theorem diffCard_fpfFix :
    diffCard (fpfFix τ s hτ hs hc) τ ≤ (univ.filter fun x => τ x = x).card := by
  unfold diffCard
  refine card_le_card ?_
  intro x
  simp only [mem_filter, mem_univ, true_and]
  intro h
  by_contra h'
  apply h
  rw [fpfFix_apply, if_neg h']

/-! ## Ordered products -/

/-- The ordered product `X_j^{[j ∈ S]} X_{j+1}^{[j+1 ∈ S]} ⋯ X_{j+n-1}^{[j+n-1 ∈ S]}`. -/
def ordProd (X : ℕ → Equiv.Perm α) (S : Finset ℕ) : ℕ → ℕ → Equiv.Perm α
  | _, 0 => 1
  | j, n + 1 => (if j ∈ S then X j else 1) * ordProd X S (j + 1) n

variable (X : ℕ → Equiv.Perm α)

omit [Fintype α] [DecidableEq α] in
theorem ordProd_succ (S : Finset ℕ) (j n : ℕ) :
    ordProd X S j (n + 1) = (if j ∈ S then X j else 1) * ordProd X S (j + 1) n := rfl

omit [Fintype α] [DecidableEq α] in
theorem ordProd_congr (S S' : Finset ℕ) :
    ∀ n j, (∀ m, j ≤ m → m < j + n → (m ∈ S ↔ m ∈ S')) → ordProd X S j n = ordProd X S' j n
  | 0, _, _ => rfl
  | n + 1, j, h => by
    rw [ordProd_succ, ordProd_succ, ordProd_congr S S' n (j + 1)
      (fun m h1 h2 => h m (by omega) (by omega))]
    congr 1
    exact if_congr (h j le_rfl (by omega)) rfl rfl

omit [Fintype α] [DecidableEq α] in
theorem ordProd_skip (S : Finset ℕ) (n : ℕ) :
    ∀ k j, (∀ m, j ≤ m → m < j + k → m ∉ S) → ordProd X S j (k + n) = ordProd X S (j + k) n
  | 0, _, _ => by rw [Nat.zero_add, Nat.add_zero]
  | k + 1, j, h => by
    rw [show k + 1 + n = (k + n) + 1 by omega, ordProd_succ, if_neg (h j le_rfl (by omega)),
      one_mul, ordProd_skip S n k (j + 1) (fun m h1 h2 => h m (by omega) (by omega)),
      show j + 1 + k = j + (k + 1) by omega]

omit [Fintype α] [DecidableEq α] in
/-- A suffix of an ordered product is the full product over the tail of `S`. -/
theorem ordProd_suffix (S : Finset ℕ) (ℓ j : ℕ) (hj : j ≤ ℓ) :
    ordProd X S j (ℓ - j) = ordProd X (S.filter (j ≤ ·)) 0 ℓ := by
  have h1 := ordProd_skip X (S.filter (j ≤ ·)) (ℓ - j) j 0
    (fun m _ h2 => by simp only [mem_filter, not_and, not_le]; intro _; omega)
  rw [show j + (ℓ - j) = ℓ by omega, zero_add] at h1
  rw [h1]
  exact ordProd_congr X S _ (ℓ - j) j (fun m h1 _ => by simp [h1])

omit [Fintype α] [DecidableEq α] in
@[simp] theorem ordProd_empty : ∀ n j, ordProd X ∅ j n = 1
  | 0, _ => rfl
  | n + 1, j => by rw [ordProd_succ, ordProd_empty n (j + 1)]; simp

/-! ## Commuting involutions -/

variable (ℓ ℓR : ℕ) (J : Equiv.Perm α)

/-- The relations of Checks 1–3 at a point `q`: the `X i`, `i < ℓ`, commute and are involutions
at `q`, commute with `J` at `q`, and the readable ones act at `q` as `1` or `J`. -/
def LocGood (q : α) : Prop :=
  (∀ i < ℓ, ∀ j < ℓ, X i (X j q) = X j (X i q)) ∧ (∀ i < ℓ, X i (X i q) = q) ∧
    (∀ i < ℓ, J (X i q) = X i (J q)) ∧ (∀ i < ℓR, X i q = q ∨ X i q = J q)

/-- The good set: every ordered product of the `X i` takes `p`, and `J p`, to a point at which
the relations hold. -/
def InGood (p : α) : Prop :=
  ∀ S ∈ (range ℓ).powerset, LocGood X ℓ ℓR J (ordProd X S 0 ℓ p) ∧
    LocGood X ℓ ℓR J (ordProd X S 0 ℓ (J p))

variable {X ℓ ℓR J}

omit [Fintype α] [DecidableEq α] in
theorem locGood_of_inGood {p : α} (h : InGood X ℓ ℓR J p) : LocGood X ℓ ℓR J p := by
  simpa using (h ∅ (by simp)).1

omit [Fintype α] [DecidableEq α] in
/-- Every suffix of an ordered product takes a good point to a point where the relations hold. -/
private theorem locGood_suffix {p : α}
    (h : ∀ S ∈ (range ℓ).powerset, LocGood X ℓ ℓR J (ordProd X S 0 ℓ p))
    {S : Finset ℕ} (hS : S ⊆ range ℓ) {j : ℕ} (hj : j ≤ ℓ) :
    LocGood X ℓ ℓR J (ordProd X S j (ℓ - j) p) := by
  rw [ordProd_suffix X S ℓ j hj]
  exact h _ (mem_powerset.mpr ((filter_subset _ _).trans hS))

omit [Fintype α] [DecidableEq α] in
/-- A generator `X k` passes through an ordered product of later generators. -/
private theorem ordProd_pass {p : α}
    (h : ∀ S ∈ (range ℓ).powerset, LocGood X ℓ ℓR J (ordProd X S 0 ℓ p))
    {S : Finset ℕ} (hS : S ⊆ range ℓ) :
    ∀ n j k, j + n = ℓ → k < j → ordProd X S j n (X k p) = X k (ordProd X S j n p)
  | 0, _, _, _, _ => rfl
  | n + 1, j, k, hn, hk => by
    rw [ordProd_succ, Equiv.Perm.mul_apply, ordProd_pass h hS n (j + 1) k (by omega) (by omega),
      Equiv.Perm.mul_apply]
    split_ifs with hjS
    · have hg := locGood_suffix h hS (j := j + 1) (by omega)
      rw [show ℓ - (j + 1) = n by omega] at hg
      exact hg.1 j (by omega) k (by omega)
    · rfl

omit [Fintype α] in
/-- A generator `X k` merges into an ordered product: the bubble-sort identity. -/
private theorem ordProd_absorb {p : α}
    (h : ∀ S ∈ (range ℓ).powerset, LocGood X ℓ ℓR J (ordProd X S 0 ℓ p))
    {S : Finset ℕ} (hS : S ⊆ range ℓ) :
    ∀ n j k, j + n = ℓ → j ≤ k → k < ℓ →
      ordProd X S j n (X k p) = ordProd X (symmDiff S {k}) j n p
  | 0, _, _, hn, hk, hkl => by omega
  | n + 1, j, k, hn, hk, hkl => by
    rw [ordProd_succ, ordProd_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [ordProd_pass h hS n (j + 1) j (by omega) (by omega),
        ordProd_congr X (symmDiff S {j}) S n (j + 1)
          (fun m h1 _ => by
            have hne : m ≠ j := by omega
            simp [mem_symmDiff, hne])]
      have hg := locGood_suffix h hS (j := j + 1) (by omega)
      rw [show ℓ - (j + 1) = n by omega] at hg
      by_cases hjS : j ∈ S
      · rw [if_pos hjS, if_neg (by simp [mem_symmDiff, hjS])]
        exact hg.2.1 j (by omega)
      · rw [if_neg hjS, if_pos (by simp [mem_symmDiff, hjS])]
        simp
    · rw [ordProd_absorb h hS n (j + 1) k (by omega) (by omega) hkl]
      have hne : j ≠ k := by omega
      have : (j ∈ symmDiff S {k}) ↔ j ∈ S := by simp [mem_symmDiff, hne]
      rw [if_congr this rfl rfl]

omit [Fintype α] in
theorem inGood_X {p : α} (h : InGood X ℓ ℓR J p) {k : ℕ} (hk : k < ℓ) :
    InGood X ℓ ℓR J (X k p) := by
  have h1 : ∀ S ∈ (range ℓ).powerset, LocGood X ℓ ℓR J (ordProd X S 0 ℓ p) :=
    fun S hS => (h S hS).1
  have h2 : ∀ S ∈ (range ℓ).powerset, LocGood X ℓ ℓR J (ordProd X S 0 ℓ (J p)) :=
    fun S hS => (h S hS).2
  have hsd : ∀ S ∈ (range ℓ).powerset, symmDiff S {k} ∈ (range ℓ).powerset := by
    intro S hS
    rw [mem_powerset] at hS ⊢
    intro m hm
    rw [mem_symmDiff] at hm
    rcases hm with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact hS hm
    · rw [mem_singleton] at hm; rw [mem_range]; omega
  intro S hS
  have hS' := mem_powerset.mp hS
  refine ⟨?_, ?_⟩
  · rw [ordProd_absorb h1 hS' ℓ 0 k (by omega) (by omega) hk]
    exact h1 _ (hsd S hS)
  · rw [(locGood_of_inGood h).2.2.1 k hk, ordProd_absorb h2 hS' ℓ 0 k (by omega) (by omega) hk]
    exact h2 _ (hsd S hS)

omit [Fintype α] [DecidableEq α] in
theorem inGood_J (hJ : ∀ x, J (J x) = x) {p : α} (h : InGood X ℓ ℓR J p) :
    InGood X ℓ ℓR J (J p) := by
  intro S hS
  rw [hJ]
  exact ⟨(h S hS).2, (h S hS).1⟩

omit [Fintype α] [DecidableEq α] in
theorem inGood_of_J (hJ : ∀ x, J (J x) = x) {p : α} (h : InGood X ℓ ℓR J (J p)) :
    InGood X ℓ ℓR J p := by
  simpa [hJ] using inGood_J (X := X) (ℓ := ℓ) (ℓR := ℓR) hJ h

open Classical in
/-- The commuting repair of `X i` (Claims I:2600 and I:2643): `X i` on the good set, the
identity off it. -/
noncomputable def commFix (X : ℕ → Equiv.Perm α) (ℓ ℓR : ℕ) (J : Equiv.Perm α) (i : ℕ) :
    Equiv.Perm α :=
  Function.Involutive.toPerm (fun q => if i < ℓ ∧ InGood X ℓ ℓR J q then X i q else q) (by
    intro q
    by_cases h : i < ℓ ∧ InGood X ℓ ℓR J q
    · have h' : i < ℓ ∧ InGood X ℓ ℓR J (X i q) := ⟨h.1, inGood_X h.2 h.1⟩
      simp only [if_pos h, if_pos h']
      exact (locGood_of_inGood h.2).2.1 i h.1
    · simp only [if_neg h])

open Classical in
omit [Fintype α] in
theorem commFix_apply (i : ℕ) (q : α) :
    commFix X ℓ ℓR J i q = if i < ℓ ∧ InGood X ℓ ℓR J q then X i q else q := rfl

omit [Fintype α] in
theorem commFix_of_good {i : ℕ} (hi : i < ℓ) {q : α} (h : InGood X ℓ ℓR J q) :
    commFix X ℓ ℓR J i q = X i q := by
  rw [commFix_apply, if_pos ⟨hi, h⟩]

omit [Fintype α] in
theorem commFix_of_bad (i : ℕ) {q : α} (h : ¬InGood X ℓ ℓR J q) :
    commFix X ℓ ℓR J i q = q := by
  rw [commFix_apply, if_neg (fun h' => h h'.2)]

omit [Fintype α] in
theorem commFix_invol (i : ℕ) (q : α) : commFix X ℓ ℓR J i (commFix X ℓ ℓR J i q) = q :=
  Function.Involutive.toPerm_involutive _ q

omit [Fintype α] in
theorem commFix_comm {i i' : ℕ} (hi : i < ℓ) (hi' : i' < ℓ) :
    commFix X ℓ ℓR J i * commFix X ℓ ℓR J i' = commFix X ℓ ℓR J i' * commFix X ℓ ℓR J i := by
  ext q
  simp only [Equiv.Perm.mul_apply]
  by_cases h : InGood X ℓ ℓR J q
  · rw [commFix_of_good hi' h, commFix_of_good hi h, commFix_of_good hi (inGood_X h hi'),
      commFix_of_good hi' (inGood_X h hi)]
    exact (locGood_of_inGood h).1 i hi i' hi'
  · simp only [commFix_of_bad _ h]

omit [Fintype α] in
theorem commFix_J (hJ : ∀ x, J (J x) = x) {i : ℕ} (hi : i < ℓ) :
    J * commFix X ℓ ℓR J i = commFix X ℓ ℓR J i * J := by
  ext q
  simp only [Equiv.Perm.mul_apply]
  by_cases h : InGood X ℓ ℓR J q
  · rw [commFix_of_good hi h, commFix_of_good hi (inGood_J hJ h)]
    exact (locGood_of_inGood h).2.2.1 i hi
  · rw [commFix_of_bad i h, commFix_of_bad i (fun h' => h (inGood_of_J hJ h'))]

omit [Fintype α] in
theorem commFix_readable (hR : ℓR ≤ ℓ) {i : ℕ} (hi : i < ℓR) (q : α) :
    commFix X ℓ ℓR J i q = q ∨ commFix X ℓ ℓR J i q = J q := by
  by_cases h : InGood X ℓ ℓR J q
  · rw [commFix_of_good (by omega) h]
    exact (locGood_of_inGood h).2.2.2 i hi
  · left; exact commFix_of_bad i h

open Classical in
/-- The repair changes `X i` at most at `2^{ℓ+1}` times as many points as there are points where
the relations fail. -/
theorem diffCard_commFix {i : ℕ} (hi : i < ℓ) :
    diffCard (commFix X ℓ ℓR J i) (X i) ≤
      2 ^ (ℓ + 1) * (univ.filter fun q => ¬LocGood X ℓ ℓR J q).card := by
  have hsub : (univ.filter fun q => commFix X ℓ ℓR J i q ≠ X i q) ⊆
      (range ℓ).powerset.biUnion fun S =>
        (univ.filter fun q => ¬LocGood X ℓ ℓR J (ordProd X S 0 ℓ q)) ∪
          (univ.filter fun q => ¬LocGood X ℓ ℓR J ((ordProd X S 0 ℓ * J) q)) := by
    intro q
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_union]
    intro hq
    have hbad : ¬InGood X ℓ ℓR J q := fun hg => hq (commFix_of_good hi hg)
    unfold InGood at hbad
    simp only [not_forall, not_and_or] at hbad
    obtain ⟨S, hS, hS'⟩ := hbad
    exact ⟨S, hS, hS'⟩
  unfold diffCard
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  have hterm : ∀ S ∈ (range ℓ).powerset,
      ((univ.filter fun q => ¬LocGood X ℓ ℓR J (ordProd X S 0 ℓ q)) ∪
          (univ.filter fun q => ¬LocGood X ℓ ℓR J ((ordProd X S 0 ℓ * J) q))).card ≤
        2 * (univ.filter fun q => ¬LocGood X ℓ ℓR J q).card := by
    intro S _
    refine (card_union_le _ _).trans ?_
    rw [card_filter_comp_perm (ordProd X S 0 ℓ) (fun q => ¬LocGood X ℓ ℓR J q),
      card_filter_comp_perm (ordProd X S 0 ℓ * J) (fun q => ¬LocGood X ℓ ℓR J q)]
    omega
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, card_powerset, card_range, smul_eq_mul, pow_succ]
  ring_nf
  exact le_rfl

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Robust -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Robustness: close actions have close values

Paper I, Claim I:1480: the value of a subgroup test changes by at most the significance-weighted
Hamming distance between two actions on the same set. The *significance* of a generator `k`
(I:1474) is the expected number of occurrences of `k` or `k⁻¹` in the words of a challenge:

`sig T k = E_{challenge} Σ_{w ∈ K} #{letters of w with generator k}`.

The proof is the paper's. A word's permutation differs between the two actions at most at the
points where one of its letters does (`diffCard_mul`, applied letter by letter), an inverse
letter differing exactly as often as the direct one (`diffCard_inv`); the stabilizer decisions
on the words of a challenge, hence the decision itself, agree wherever the words' permutations
do; and a union bound over the words.

The paper states the claim for the edit distance, the minimum over relabellings; only the
Hamming distance on one set is needed here.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue Finset

/-- The number of letters of `w` whose generator is `k`, direct or inverse (`v_k(w)`, I:1470;
on an unreduced word, which can only increase the count). -/
def wordCount (k : ℕ) (w : Word) : ℕ := w.countP fun l => l.1 = k

/-- The significance of the generator `k` in the test `T` (I:1474): the expected number of
occurrences of `k` in the words of a challenge. -/
noncomputable def sig (T : SubgroupTestData) (k : ℕ) : ℝ :=
  (T.challenges.map fun c => (c.1 : ℝ) * (c.2.1.map fun w => (wordCount k w : ℝ)).sum).sum /
    T.totalWeight

theorem sig_nonneg (T : SubgroupTestData) (k : ℕ) : 0 ≤ sig T k := by
  unfold sig
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨c, _, rfl⟩ := hx
  apply mul_nonneg (Nat.cast_nonneg _)
  apply List.sum_nonneg
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨w, _, rfl⟩ := hy
  exact Nat.cast_nonneg _

/-! ## List sums -/

private theorem list_sum_finset_sum {β ι : Type*} (L : List β) (s : Finset ι) (F : β → ι → ℝ) :
    (L.map fun b => ∑ k ∈ s, F b k).sum = ∑ k ∈ s, (L.map fun b => F b k).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sum_add_distrib]

private theorem list_sum_le_sum {β : Type*} (L : List β) (f g : β → ℝ)
    (h : ∀ b ∈ L, f b ≤ g b) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem abs_list_sum_sub_le {β : Type*} (L : List β) (f g : β → ℝ) :
    |(L.map f).sum - (L.map g).sum| ≤ (L.map fun b => |f b - g b|).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc |f a + (L.map f).sum - (g a + (L.map g).sum)|
        = |(f a - g a) + ((L.map f).sum - (L.map g).sum)| := by ring_nf
      _ ≤ |f a - g a| + |(L.map f).sum - (L.map g).sum| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- A union bound over a list. -/
private theorem card_le_of_forall_exists {α β : Type*} [DecidableEq α] (L : List β)
    (P : β → α → Prop) [∀ b, DecidablePred (P b)] :
    ∀ D : Finset α, (∀ p ∈ D, ∃ b ∈ L, P b p) →
      D.card ≤ (L.map fun b => (D.filter (P b)).card).sum := by
  induction L with
  | nil =>
    intro D hD
    rcases D.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · obtain ⟨b, hb, _⟩ := hD p hp; simp at hb
  | cons a L ih =>
    intro D hD
    simp only [List.map_cons, List.sum_cons]
    have h1 : D ⊆ D.filter (P a) ∪ D.filter (fun p => ¬P a p) := by
      intro p hp; by_cases h : P a p <;> simp [hp, h]
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine (ih _ ?_).trans (List.sum_le_sum fun b _ =>
      card_le_card (filter_subset_filter _ (filter_subset _ _)))
    intro p hp
    simp only [mem_filter] at hp
    obtain ⟨b, hb, hP⟩ := hD p hp.1
    rcases List.mem_cons.mp hb with rfl | hb
    · exact absurd hP hp.2
    · exact ⟨b, hb, hP⟩

/-! ## Words -/

namespace FiniteActionLemmas

variable {n : ℕ}

theorem wordPerm_nil (σ : FiniteAction n) : σ.wordPerm [] = 1 := by
  simp [FiniteAction.wordPerm]

theorem wordPerm_cons (σ : FiniteAction n) (l : Letter) (w : Word) :
    σ.wordPerm (l :: w) = σ.letterPerm l * σ.wordPerm w := by
  simp [FiniteAction.wordPerm]

theorem wordPerm_append (σ : FiniteAction n) (u v : Word) :
    σ.wordPerm (u ++ v) = σ.wordPerm u * σ.wordPerm v := by
  simp [FiniteAction.wordPerm]

end FiniteActionLemmas

open FiniteActionLemmas

variable {n : ℕ} (σ : FiniteAction n) (ρ' : Fin n → Equiv.Perm (Fin σ.N))

/-- The action `ρ'` on the points of `σ`. -/
abbrev withPerms : FiniteAction n := ⟨σ.N, σ.N_pos, ρ'⟩

theorem diffCard_letterPerm (l : Letter) :
    diffCard (σ.letterPerm l) ((withPerms σ ρ').letterPerm l) =
      if h : l.1 < n then diffCard (σ.σ ⟨l.1, h⟩) (ρ' ⟨l.1, h⟩) else 0 := by
  unfold FiniteAction.letterPerm
  by_cases h : l.1 < n
  · rw [dif_pos h, dif_pos h, dif_pos h]
    split_ifs
    · exact diffCard_inv _ _
    · rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]
    exact diffCard_self _

theorem diffCard_wordPerm (w : Word) :
    diffCard (σ.wordPerm w) ((withPerms σ ρ').wordPerm w) ≤
      (w.map fun l => diffCard (σ.letterPerm l) ((withPerms σ ρ').letterPerm l)).sum := by
  induction w with
  | nil => simp only [wordPerm_nil, List.map_nil, List.sum_nil]; exact (diffCard_self _).le
  | cons l w ih =>
    rw [wordPerm_cons, wordPerm_cons, List.map_cons, List.sum_cons]
    exact (diffCard_mul _ _ _ _).trans (Nat.add_le_add_left ih _)

/-- The letters' distances, summed along a word, are the generators' distances weighted by their
numbers of occurrences. -/
theorem sum_letter_dist (w : Word) :
    (w.map fun l => (diffCard (σ.letterPerm l) ((withPerms σ ρ').letterPerm l) : ℝ) / σ.N).sum =
      ∑ k : Fin n, (wordCount k w : ℝ) * dH (σ.σ k) (ρ' k) := by
  induction w with
  | nil => simp [wordCount]
  | cons l w ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hc : ∀ k : Fin n, (wordCount k (l :: w) : ℝ) =
        (if l.1 = k then 1 else 0) + wordCount k w := by
      intro k
      simp only [wordCount, List.countP_cons]
      split_ifs <;> simp_all [add_comm]
    simp only [hc, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    rw [diffCard_letterPerm]
    by_cases h : l.1 < n
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨l.1, h⟩]
      · simp [dH]
      · intro k _ hk
        rw [if_neg]
        intro e; apply hk; ext; exact e.symm
      · simp
    · rw [dif_neg h]
      simp only [Nat.cast_zero, zero_div]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      intro e; apply h; rw [e]; exact k.2

/-- The stabilizer decisions, hence the decision of a challenge, agree where the words'
permutations do. -/
theorem passes_iff_of_agree (K : List Word) (C : List (List (ℕ × Bool))) (p : Fin σ.N)
    (h : ∀ w ∈ K, σ.wordPerm w p = (withPerms σ ρ').wordPerm w p) :
    σ.Passes K C p ↔ (withPerms σ ρ').Passes K C p := by
  have key : ∀ (i : ℕ) (hi : i < K.length),
      decide (σ.InStab p (K[i]'hi)) = decide ((withPerms σ ρ').InStab p (K[i]'hi)) := by
    intro i hi
    apply decide_eq_decide.mpr
    unfold FiniteAction.InStab
    rw [h _ (List.getElem_mem hi)]
  unfold FiniteAction.Passes FiniteAction.LitHolds
  constructor
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, fun lit hl => ?_⟩
    obtain ⟨hi, hd⟩ := hall lit hl
    exact ⟨hi, (key _ hi).symm.trans hd⟩
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, fun lit hl => ?_⟩
    obtain ⟨hi, hd⟩ := hall lit hl
    exact ⟨hi, (key _ hi).trans hd⟩

theorem abs_passProb_sub_le (K : List Word) (C : List (List (ℕ × Bool))) :
    |σ.passProb K C - (withPerms σ ρ').passProb K C| ≤
      (K.map fun w => ∑ k : Fin n, (wordCount k w : ℝ) * dH (σ.σ k) (ρ' k)).sum := by
  classical
  set D := univ.filter fun p : Fin σ.N => ∃ w ∈ K, σ.wordPerm w p ≠ (withPerms σ ρ').wordPerm w p
  set A := univ.filter fun p : Fin σ.N => σ.Passes K C p
  set B := univ.filter fun p : Fin σ.N => (withPerms σ ρ').Passes K C p
  have hAB : A.card ≤ B.card + D.card := by
    refine le_trans (card_le_card ?_) (card_union_le B D)
    intro p
    simp only [A, B, D, mem_filter, mem_univ, true_and, mem_union]
    intro hp
    by_cases hd : ∃ w ∈ K, σ.wordPerm w p ≠ (withPerms σ ρ').wordPerm w p
    · exact Or.inr hd
    · push Not at hd
      exact Or.inl ((passes_iff_of_agree σ ρ' K C p hd).mp hp)
  have hBA : B.card ≤ A.card + D.card := by
    refine le_trans (card_le_card ?_) (card_union_le A D)
    intro p
    simp only [A, B, D, mem_filter, mem_univ, true_and, mem_union]
    intro hp
    by_cases hd : ∃ w ∈ K, σ.wordPerm w p ≠ (withPerms σ ρ').wordPerm w p
    · exact Or.inr hd
    · push Not at hd
      exact Or.inl ((passes_iff_of_agree σ ρ' K C p hd).mpr hp)
  have hD : (D.card : ℝ) / σ.N ≤
      (K.map fun w => ∑ k : Fin n, (wordCount k w : ℝ) * dH (σ.σ k) (ρ' k)).sum := by
    have h1 := card_le_of_forall_exists K
      (fun w (p : Fin σ.N) => σ.wordPerm w p ≠ (withPerms σ ρ').wordPerm w p) D
      (fun p hp => by simpa [D] using hp)
    have h1' : D.card ≤ (K.map fun w =>
        (w.map fun l => diffCard (σ.letterPerm l) ((withPerms σ ρ').letterPerm l)).sum).sum :=
      h1.trans (List.sum_le_sum fun w _ =>
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans (diffCard_wordPerm σ ρ' w))
    have hN : (0 : ℝ) < σ.N := by exact_mod_cast σ.N_pos
    rw [div_le_iff₀ hN]
    refine (Nat.cast_le.mpr h1').trans (le_of_eq ?_)
    rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro w _
    rw [← sum_letter_dist σ ρ' w, ← List.sum_map_mul_right, Function.comp_apply, Nat.cast_list_sum,
      List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    rw [Function.comp_apply, div_mul_cancel₀ _ hN.ne']
  unfold FiniteAction.passProb
  have hN : (0 : ℝ) < σ.N := by exact_mod_cast σ.N_pos
  change |(A.card : ℝ) / σ.N - (B.card : ℝ) / σ.N| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hN]
  refine le_trans ?_ hD
  gcongr
  rw [abs_le]
  constructor
  · have : (B.card : ℝ) ≤ A.card + D.card := by exact_mod_cast hBA
    linarith
  · have : (A.card : ℝ) ≤ B.card + D.card := by exact_mod_cast hAB
    linarith

/-- **Robustness** (Claim I:1480): two actions of the free group on the same finite set have test
values within their significance-weighted Hamming distance. -/
theorem abs_value_sub_le (T : SubgroupTestData) (σ : FiniteAction T.nGen)
    (ρ' : Fin T.nGen → Equiv.Perm (Fin σ.N)) :
    |T.value σ - T.value (withPerms σ ρ')| ≤ ∑ k : Fin T.nGen, sig T k * dH (σ.σ k) (ρ' k) := by
  unfold SubgroupTestData.value sig
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T.totalWeight)]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  gcongr
  refine (abs_list_sum_sub_le _ _ _).trans ?_
  have : ∀ c ∈ T.challenges, |(c.1 : ℝ) * σ.passProb c.2.1 c.2.2 -
      (c.1 : ℝ) * (withPerms σ ρ').passProb c.2.1 c.2.2| ≤
      ∑ k : Fin T.nGen, (c.1 : ℝ) * (c.2.1.map fun w => (wordCount k w : ℝ)).sum *
        dH (σ.σ k) (ρ' k) := by
    intro c _
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (abs_passProb_sub_le σ ρ' c.2.1 c.2.2)
      (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [list_sum_finset_sum, Finset.mul_sum]
    congr 1
    ext k
    rw [List.sum_map_mul_right, mul_assoc]
  refine (list_sum_le_sum _ _ _ this).trans (le_of_eq ?_)
  rw [list_sum_finset_sum]
  congr 1
  ext k
  rw [List.sum_map_mul_right]

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Double -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The doubled action

The disjoint union `σ ⊕ σ` of a finite action with itself, on `Fin 2 × Fin N ≃ Fin (2N)`. Every
stabilizer occurs twice as often on twice as many points, so every challenge is passed with the
same probability and the value is unchanged (`value_double`). The swap of the two copies is a
fixed-point-free involution commuting with every letter (`dblSwap`).

This replaces the paper's padding of an odd set by one point (Claim I:2582 and the proof of
Proposition I:2267): on the doubled set, the fixed points of an involution commuting with the
swap can be sent along the swap, and every distance is measured on a single point set.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue Finset FiniteActionLemmas

variable {n : ℕ} (σ : FiniteAction n)

/-- The disjoint union of `σ` with itself. -/
def double : FiniteAction n where
  N := 2 * σ.N
  N_pos := by have := σ.N_pos; omega
  σ k := finProdFinEquiv.permCongr ((Equiv.refl (Fin 2)).prodCongr (σ.σ k))

theorem double_N : (double σ).N = 2 * σ.N := rfl

/-- The two copies of the points of `σ`, as the points of `double σ`. -/
def dblE : Fin 2 × Fin σ.N ≃ Fin (double σ).N := finProdFinEquiv

theorem double_σ_apply (k : Fin n) (i : Fin 2) (p : Fin σ.N) :
    (double σ).σ k (dblE σ (i, p)) = dblE σ (i, σ.σ k p) := by
  show finProdFinEquiv.permCongr ((Equiv.refl (Fin 2)).prodCongr (σ.σ k))
    (finProdFinEquiv (i, p)) = finProdFinEquiv (i, σ.σ k p)
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem double_σ_inv_apply (k : Fin n) (i : Fin 2) (p : Fin σ.N) :
    ((double σ).σ k)⁻¹ (dblE σ (i, p)) = dblE σ (i, (σ.σ k)⁻¹ p) := by
  rw [Equiv.Perm.inv_eq_iff_eq, double_σ_apply]
  simp

theorem double_letterPerm (l : Letter) (i : Fin 2) (p : Fin σ.N) :
    (double σ).letterPerm l (dblE σ (i, p)) = dblE σ (i, σ.letterPerm l p) := by
  unfold FiniteAction.letterPerm
  by_cases h : l.1 < n
  · rw [dif_pos h, dif_pos h]
    split_ifs
    · exact double_σ_inv_apply σ _ i p
    · exact double_σ_apply σ _ i p
  · rw [dif_neg h, dif_neg h]
    rfl

theorem double_wordPerm (w : Word) (i : Fin 2) (p : Fin σ.N) :
    (double σ).wordPerm w (dblE σ (i, p)) = dblE σ (i, σ.wordPerm w p) := by
  induction w with
  | nil => simp [wordPerm_nil]
  | cons l w ih =>
    rw [wordPerm_cons, wordPerm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
      double_letterPerm]

theorem double_inStab (w : Word) (i : Fin 2) (p : Fin σ.N) :
    (double σ).InStab (dblE σ (i, p)) w ↔ σ.InStab p w := by
  unfold FiniteAction.InStab
  rw [double_wordPerm, (dblE σ).apply_eq_iff_eq]
  simp

theorem double_passes (K : List Word) (C : List (List (ℕ × Bool))) (i : Fin 2) (p : Fin σ.N) :
    (double σ).Passes K C (dblE σ (i, p)) ↔ σ.Passes K C p := by
  unfold FiniteAction.Passes FiniteAction.LitHolds
  simp only [decide_eq_decide.mpr (double_inStab σ _ i p)]

theorem double_passProb (K : List Word) (C : List (List (ℕ × Bool))) :
    (double σ).passProb K C = σ.passProb K C := by
  unfold FiniteAction.passProb
  have hcard : (univ.filter fun q : Fin (double σ).N => (double σ).Passes K C q).card =
      2 * (univ.filter fun p : Fin σ.N => σ.Passes K C p).card := by
    have h1 : (univ.filter fun q : Fin (double σ).N => (double σ).Passes K C q).card =
        ((univ : Finset (Fin 2)) ×ˢ (univ.filter fun p : Fin σ.N => σ.Passes K C p)).card := by
      symm
      apply Finset.card_equiv (dblE σ)
      rintro ⟨i, p⟩
      simp only [mem_product, mem_univ, mem_filter, true_and]
      exact (double_passes σ K C i p).symm
    rw [h1, card_product, card_univ, Fintype.card_fin]
  rw [hcard, double_N]
  have hN : (σ.N : ℝ) ≠ 0 := by have := σ.N_pos; positivity
  push_cast
  field_simp

/-- **Doubling does not change the value.** -/
theorem value_double (T : SubgroupTestData) (σ : FiniteAction T.nGen) :
    T.value (double σ) = T.value σ := by
  simp only [SubgroupTestData.value, double_passProb]

/-- The swap of the two copies. -/
def dblSwap : Equiv.Perm (Fin (double σ).N) :=
  (dblE σ).permCongr ((Equiv.swap 0 1).prodCongr (Equiv.refl _))

theorem dblSwap_apply (i : Fin 2) (p : Fin σ.N) :
    dblSwap σ (dblE σ (i, p)) = dblE σ (Equiv.swap 0 1 i, p) := by
  simp [dblSwap, Equiv.permCongr_apply]

theorem dblSwap_invol (q : Fin (double σ).N) : dblSwap σ (dblSwap σ q) = q := by
  obtain ⟨⟨i, p⟩, rfl⟩ := (dblE σ).surjective q
  rw [dblSwap_apply, dblSwap_apply, Equiv.swap_apply_self]

theorem dblSwap_free (q : Fin (double σ).N) : dblSwap σ q ≠ q := by
  obtain ⟨⟨i, p⟩, rfl⟩ := (dblE σ).surjective q
  rw [dblSwap_apply, Ne, (dblE σ).apply_eq_iff_eq, Prod.mk.injEq]
  intro h
  fin_cases i <;> simp at h

theorem dblSwap_comm (l : Letter) (q : Fin (double σ).N) :
    (double σ).letterPerm l (dblSwap σ q) = dblSwap σ ((double σ).letterPerm l q) := by
  obtain ⟨⟨i, p⟩, rfl⟩ := (dblE σ).surjective q
  rw [dblSwap_apply, double_letterPerm, double_letterPerm, dblSwap_apply]

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.AssocValue -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The value of the associated test, challenge by challenge

For the associated test `assocTest g` of `MIPRE/Tailored/Sofic/Assoc.lean`:

* `qw g x y`, the weight of the challenge at the question pair `(x, y)` (the game's convention
  when every weight vanishes: weight `1` at `(0, 0)`), and `qwTot g > 0` their total; every sum
  over the challenges is the `qw`-weighted sum over the pairs `(x, y)`, `x, y ≤ nV`
  (`sum_challenges`), so the value and the significance are such sums (`value_eq`, `sig_eq`).
* The per-point consequences of passing the challenge at `(x, y)` (Checks 1–3, I:2086): `J` moves
  the point, `J²`, `[J, X]`, `X²`, `[X, X']` fix it for the variables `X, X'` at `x` and at `y`,
  and each readable variable `X` fixes it or `J X` does. Hence the number of points where one
  of these fails is at most the number of points failing the challenge (`card_J_fixed_le` and
  the following).
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue Finset FiniteActionLemmas

variable (g : TailoredGameData)

/-! ## Weights -/

/-- The weight of the challenge at `(x, y)`. -/
def qw (x y : ℕ) : ℕ :=
  if (wts g).totalWeight = 0 then (if x = 0 ∧ y = 0 then 1 else 0) else (wts g).questionWeight x y

/-- The total weight of the challenges. -/
def qwTot : ℕ := ∑ x ∈ range (g.nV + 1), ∑ y ∈ range (g.nV + 1), qw g x y

private theorem list_sum_range (n : ℕ) (h : ℕ → ℝ) :
    ((List.range n).map h).sum = ∑ i ∈ range n, h i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem list_sum_flatMap {α β : Type*} (L : List α) (f : α → List β) (F : β → ℝ) :
    ((L.flatMap f).map F).sum = (L.map fun a => ((f a).map F).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

theorem qwTot_eq_of_ne (h : (wts g).totalWeight ≠ 0) : qwTot g = (wts g).totalWeight := by
  unfold qwTot HaltingGameValue.GameData.totalWeight
  simp only [qw, h, ite_false]
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ y ∈ range (g.nV + 1),
    (wts g).questionWeight x y)]
  congr 1
  ext x
  rw [← Fin.sum_univ_eq_sum_range (fun y => (wts g).questionWeight x y)]
  rfl

theorem qwTot_pos : 0 < qwTot g := by
  by_cases h : (wts g).totalWeight = 0
  · unfold qwTot
    have : qw g 0 0 = 1 := by simp [qw, h]
    calc 0 < qw g 0 0 := by omega
      _ = ∑ y ∈ range (g.nV + 1), qw g 0 y := by
          rw [sum_eq_single 0 (fun y _ hy => by simp [qw, h, hy]) (by simp)]
      _ ≤ _ := single_le_sum (f := fun x => ∑ y ∈ range (g.nV + 1), qw g x y)
          (fun _ _ => Nat.zero_le _) (by simp)
  · rw [qwTot_eq_of_ne g h]; omega

/-- Every weighted sum over the challenges is the `qw`-weighted sum over the question pairs. -/
theorem sum_challenges (Ψ : List Word × List (List (ℕ × Bool)) → ℝ) :
    ((assocTest g).challenges.map fun c => (c.1 : ℝ) * Ψ c.2).sum =
      ∑ x ∈ range (g.nV + 1), ∑ y ∈ range (g.nV + 1),
        (qw g x y : ℝ) * Ψ (words g x y, clauses g x y) := by
  unfold assocTest
  by_cases h : (wts g).totalWeight = 0
  · simp only [h, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, challenge]
    rw [sum_eq_single 0, sum_eq_single 0]
    · simp [qw, h]
    · intro y _ hy; simp [qw, h, hy]
    · simp
    · intro x _ hx; apply sum_eq_zero; intro y _; simp [qw, h, hx]
    · simp
  · simp only [h, ite_false]
    rw [list_sum_flatMap, list_sum_range]
    congr 1
    ext x
    rw [List.map_map, list_sum_range]
    congr 1
    ext y
    simp [challenge, qw, h]

theorem assocTest_totalWeight_eq : ((assocTest g).totalWeight : ℝ) = qwTot g := by
  have h := sum_challenges g (fun _ => 1)
  simp only [mul_one] at h
  unfold SubgroupTestData.totalWeight
  rw [Nat.cast_list_sum, List.map_map]
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  · unfold qwTot; push_cast; rfl

/-- The value of the associated test as a sum over the question pairs. -/
theorem value_eq (σ : FiniteAction (nGen g)) :
    (assocTest g).value σ = (∑ x ∈ range (g.nV + 1), ∑ y ∈ range (g.nV + 1),
      (qw g x y : ℝ) * σ.passProb (words g x y) (clauses g x y)) / qwTot g := by
  unfold SubgroupTestData.value
  rw [assocTest_totalWeight_eq]
  congr 1
  exact sum_challenges g (fun c => σ.passProb c.1 c.2)

/-- The significance in the associated test as a sum over the question pairs. -/
theorem sig_eq (k : ℕ) :
    sig (assocTest g) k = (∑ x ∈ range (g.nV + 1), ∑ y ∈ range (g.nV + 1),
      (qw g x y : ℝ) * ((words g x y).map fun w => (wordCount k w : ℝ)).sum) / qwTot g := by
  unfold sig
  rw [assocTest_totalWeight_eq]
  congr 1
  exact sum_challenges g (fun c => (c.1.map fun w => (wordCount k w : ℝ)).sum)

/-! ## Words and their permutations -/

section Perms

variable {n : ℕ} (σ : FiniteAction n)

theorem letterPerm_flip (l : Letter) : σ.letterPerm (l.1, !l.2) = (σ.letterPerm l)⁻¹ := by
  unfold FiniteAction.letterPerm
  by_cases h : l.1 < n
  · rw [dif_pos h, dif_pos h]
    cases l.2 <;> simp
  · rw [dif_neg h, dif_neg h, inv_one]

theorem wordPerm_invW (u : Word) : σ.wordPerm (invW u) = (σ.wordPerm u)⁻¹ := by
  induction u with
  | nil => simp [invW, wordPerm_nil]
  | cons l u ih =>
    have : invW (l :: u) = invW u ++ [(l.1, !l.2)] := by simp [invW]
    rw [this, wordPerm_append, ih, wordPerm_cons, wordPerm_cons, wordPerm_nil, mul_one,
      letterPerm_flip, mul_inv_rev]

theorem wordPerm_commW (u v : Word) : σ.wordPerm (commW u v) =
    σ.wordPerm u * σ.wordPerm v * (σ.wordPerm u)⁻¹ * (σ.wordPerm v)⁻¹ := by
  simp only [commW, wordPerm_append, wordPerm_invW]

theorem wordPerm_genW (k : ℕ) : σ.wordPerm (genW k) = genPerm σ k := by
  simp [genW, genPerm, wordPerm_cons, wordPerm_nil]

end Perms

/-! ## Passing a challenge -/

section Passing

variable {g} {n : ℕ} (σ : FiniteAction n)

private theorem litHolds_of_getElem? {K : List Word} {q : Fin σ.N} {i : ℕ} {b : Bool} {w : Word}
    (h : σ.LitHolds K q (i, b)) (hw : K[i]? = some w) : decide (σ.InStab q w) = b := by
  obtain ⟨hi, hd⟩ := h
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw
  rw [← hw]
  exact hd

private theorem clause_of_passes {x y : ℕ} {q : Fin σ.N}
    (h : σ.Passes (words g x y) (clauses g x y) q) :
    ∃ r, ∀ lit ∈ clause g x y r, σ.LitHolds (words g x y) q lit := by
  obtain ⟨c, hc, hall⟩ := h
  unfold clauses at hc
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨r, hall⟩

/-- Passing a challenge gives every fixed literal (Checks 1 and 2). -/
theorem fixed_of_passes {x y : ℕ} {q : Fin σ.N}
    (h : σ.Passes (words g x y) (clauses g x y) q) {wb : Word × Bool}
    (hwb : wb ∈ fixedLits g x y) : decide (σ.InStab q wb.1) = wb.2 := by
  obtain ⟨r, hr⟩ := clause_of_passes σ h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hwb
  have hlit : (i, wb.2) ∈ clause g x y r := by
    unfold clause
    simp only [List.mem_append, List.mem_map]
    left; left
    exact ⟨(wb, i), List.mem_zipIdx_iff_getElem?.mpr hi, rfl⟩
  apply litHolds_of_getElem? σ (hr _ hlit)
  have hlt : i < (fixedLits g x y).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hi
    cases hi
  unfold words
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa using hlt),
    List.getElem?_map, hi]
  rfl

private theorem flatMap_pair_getElem? {α : Type*} (f : α → α) :
    ∀ (L : List α) (t : ℕ) (ht : t < L.length),
      (L.flatMap fun X => [X, f X])[2 * t]? = some L[t] ∧
        (L.flatMap fun X => [X, f X])[2 * t + 1]? = some (f L[t])
  | [], _, ht => by simp at ht
  | a :: L, 0, _ => by simp
  | a :: L, t + 1, ht => by
    have := flatMap_pair_getElem? f L t (by simp at ht; omega)
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 2 * (t + 1) = 2 * t + 2 by ring, show 2 * t + 2 + 1 = 2 * t + 1 + 2 by ring]
    simpa using this

/-- Passing a challenge gives every readable literal (Check 3). -/
theorem read_of_passes {x y : ℕ} {q : Fin σ.N}
    (h : σ.Passes (words g x y) (clauses g x y) q) {X : Word} (hX : X ∈ readVars g x y) :
    σ.InStab q X ∨ σ.InStab q (wJ ++ X) := by
  obtain ⟨r, hr⟩ := clause_of_passes σ h
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hX
  set F := (fixedLits g x y).length
  set b : ℕ := if r.getD t false then 1 else 0
  have hlit : (F + 2 * t + b, true) ∈ clause g x y r := by
    unfold clause
    simp only [List.mem_append, List.mem_map, List.mem_range]
    left; right
    exact ⟨t, ht, rfl⟩
  have hpair := flatMap_pair_getElem? (fun X => wJ ++ X) (readVars g x y) t ht
  have hK : ∀ j, (readWords g x y)[j]? ≠ none → (words g x y)[F + j]? = (readWords g x y)[j]? := by
    intro j hj
    have hj' : j < (readWords g x y).length := by
      by_contra hge; exact hj (List.getElem?_eq_none (by omega))
    unfold words
    rw [List.getElem?_append_left (by simp [F]; omega), List.getElem?_append_right (by simp [F])]
    simp [F]
  have hd := hr _ hlit
  by_cases hb : r.getD t false = true
  · have hb1 : b = 1 := if_pos hb
    right
    have hw : (words g x y)[F + 2 * t + b]? = some (wJ ++ (readVars g x y)[t]) := by
      rw [hb1, add_assoc, hK _ (by unfold readWords; rw [hpair.2]; simp)]
      unfold readWords; exact hpair.2
    have := litHolds_of_getElem? σ hd hw
    simpa using this
  · have hb0 : b = 0 := if_neg hb
    left
    have hw : (words g x y)[F + 2 * t + b]? = some (readVars g x y)[t] := by
      rw [hb0, add_zero, hK _ (by unfold readWords; rw [hpair.1]; simp)]
      unfold readWords; exact hpair.1
    have := litHolds_of_getElem? σ hd hw
    simpa using this

end Passing

end MIPRE.Tailored.Sofic

end

/- MIPRE.Tailored.Sofic.Local -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Checks 1–3 fail only where a challenge fails

For a finite action `σ` and a question pair `(x, y)`, `npass σ x y` is the number of points whose
stabilizer fails the challenge at `(x, y)`. Each relation of Checks 1–3 among `J` and the
variables at `x` and at `y` (I:2086) fails at no more points than that: `J` fixes a point, `J²`
moves it, `J` and `X` do not commute at it, `X²` moves it, two variables at one vertex do not
commute at it, or a readable variable `X` moves it while `J X` moves it too.
-/

namespace MIPRE.Tailored.Sofic

open SubgroupTestValue TailoredGameValue Finset FiniteActionLemmas

variable {g : TailoredGameData} {n : ℕ} (σ : FiniteAction n)

/-- The number of points failing the challenge at `(x, y)`. -/
def npass (g : TailoredGameData) (x y : ℕ) : ℕ :=
  (univ.filter fun q => ¬σ.Passes (words g x y) (clauses g x y) q).card

private theorem card_le_npass {x y : ℕ} (P : Fin σ.N → Prop) [DecidablePred P]
    (h : ∀ q, σ.Passes (words g x y) (clauses g x y) q → P q) :
    (univ.filter fun q => ¬P q).card ≤ npass σ g x y := by
  unfold npass
  refine card_le_card ?_
  intro q
  simp only [mem_filter, mem_univ, true_and]
  exact fun hP hq => hP (h q hq)

private theorem inStab_of_fixed {x y : ℕ} {q : Fin σ.N}
    (h : σ.Passes (words g x y) (clauses g x y) q) {w : Word} (hw : (w, true) ∈ fixedLits g x y) :
    σ.wordPerm w q = q := by
  exact of_decide_eq_true (fixed_of_passes σ h hw)

private theorem mem_vars {x y z i : ℕ} (hz : z = x ∨ z = y) (hi : i < g.lenAt z) :
    wX g z i ∈ varsAt g x ++ varsAt g y := by
  have : wX g z i ∈ varsAt g z := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  rcases hz with rfl | rfl
  · exact List.mem_append_left _ this
  · exact List.mem_append_right _ this

theorem card_J_fixed_le (g : TailoredGameData) (x y : ℕ) :
    (univ.filter fun q => genPerm σ genJ q = q).card ≤ npass σ g x y := by
  have := card_le_npass σ (g := g) (x := x) (y := y) (fun q => genPerm σ genJ q ≠ q) (by
    intro q hq
    have h := fixed_of_passes σ hq (wb := (wJ, false)) (by simp [fixedLits])
    simpa [FiniteAction.InStab, wJ, wordPerm_genW] using h)
  simpa using this

theorem card_J_sq_le (g : TailoredGameData) (x y : ℕ) :
    (univ.filter fun q => genPerm σ genJ (genPerm σ genJ q) ≠ q).card ≤ npass σ g x y :=
  card_le_npass σ (g := g) _ (by
    intro q hq
    have h := inStab_of_fixed σ hq (w := wJ ++ wJ) (by simp [fixedLits])
    simpa [wJ, wordPerm_append, wordPerm_genW] using h)

theorem card_JX_le {x y z i : ℕ} (hz : z = x ∨ z = y) (hi : i < g.lenAt z) :
    (univ.filter fun q => genPerm σ genJ (genPerm σ (genX g z i) q) ≠
      genPerm σ (genX g z i) (genPerm σ genJ q)).card ≤ npass σ g x y := by
  rw [← card_commutator_moves]
  refine card_le_npass σ _ (fun q hq => ?_)
  have hmem : (commW wJ (wX g z i), true) ∈ fixedLits g x y := by
    unfold fixedLits
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun X => (commW wJ X, true))
        (mem_vars hz hi)))))
  have h := inStab_of_fixed σ hq hmem
  rw [wordPerm_commW] at h
  simpa [wJ, wX, wordPerm_genW] using h

theorem card_X_sq_le {x y z i : ℕ} (hz : z = x ∨ z = y) (hi : i < g.lenAt z) :
    (univ.filter fun q => genPerm σ (genX g z i) (genPerm σ (genX g z i) q) ≠ q).card ≤
      npass σ g x y :=
  card_le_npass σ _ (by
    intro q hq
    have hmem : (wX g z i ++ wX g z i, true) ∈ fixedLits g x y := by
      unfold fixedLits
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map_of_mem (f := fun X => (X ++ X, true))
          (mem_vars hz hi))))
    have h := inStab_of_fixed σ hq hmem
    simpa [wX, wordPerm_append, wordPerm_genW] using h)

theorem card_XX_le {x y z i j : ℕ} (hz : z = x ∨ z = y) (hi : i < g.lenAt z)
    (hj : j < g.lenAt z) :
    (univ.filter fun q => genPerm σ (genX g z i) (genPerm σ (genX g z j) q) ≠
      genPerm σ (genX g z j) (genPerm σ (genX g z i) q)).card ≤ npass σ g x y := by
  rw [← card_commutator_moves]
  refine card_le_npass σ _ (fun q hq => ?_)
  have hi' : wX g z i ∈ varsAt g z := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hj' : wX g z j ∈ varsAt g z := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hmem : (commW (wX g z i) (wX g z j), true) ∈ fixedLits g x y := by
    have hz' : (commW (wX g z i) (wX g z j), true) ∈
        (varsAt g z).flatMap (fun X => (varsAt g z).map fun X' => (commW X X', true)) :=
      List.mem_flatMap.mpr ⟨_, hi', List.mem_map_of_mem (f := fun X' => (commW _ X', true)) hj'⟩
    unfold fixedLits
    rcases hz with rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_right _ hz')
    · exact List.mem_append_right _ hz'
  have h := inStab_of_fixed σ hq hmem
  rw [wordPerm_commW] at h
  simpa [wX, wordPerm_genW] using h

theorem card_read_le {x y z i : ℕ} (hz : z = x ∨ z = y) (hi : i < g.lenRAt z) :
    (univ.filter fun q => ¬(genPerm σ (genX g z i) q = q ∨
      genPerm σ genJ (genPerm σ (genX g z i) q) = q)).card ≤ npass σ g x y :=
  card_le_npass σ _ (by
    intro q hq
    have hmem : wX g z i ∈ readVars g x y := by
      have : wX g z i ∈ (List.range (g.lenRAt z)).map (wX g z) :=
        List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      unfold readVars
      rcases hz with rfl | rfl
      · exact List.mem_append_left _ this
      · exact List.mem_append_right _ this
    have h := read_of_passes σ hq hmem
    simpa [FiniteAction.InStab, wJ, wX, wordPerm_append, wordPerm_genW] using h)

end MIPRE.Tailored.Sofic

end


