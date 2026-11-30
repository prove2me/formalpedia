-- Prove2me | Definitions.hex_1b.hex_e5.Def_ALMC_031
-- name    : ALMC_031
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:38:34.684875+00:00
-- url     : https://prove2.me/theorems/1be521e9-c225-5a7d-96d7-524b6584f131
-- title:
--   Almost-linear modular composition library, part 031
-- statement:
--   Part `ALMC_031` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.AL.BasisChainBox`, `Solutions.AL.BasisChainConvolution`, `Solutions.AL.BasisCoordinateCircuit`, `Solutions.M.AL1Coord`, `Solutions.PF.PolyAL1Lift`, `Solutions.PF.PolyAL1Solve`, `Solutions.PF.PolyAL1Moment`, `Solutions.PF.PolyAL1Index`, `Solutions.PF.PolyAL1Basis`, `Solutions.AL.BasisCoordinateCost` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_025`, `Definitions.Def_ALMC_032`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_da.hex_a7.Def_ALMC_025
import Definitions.hex_e3.hex_f6.Def_ALMC_032

section
namespace AlmostLinear
def activeIndex : List ℕ → ℕ → ℕ
  | [], _ => 0
  | r :: es, h => if h < r then 0 else activeIndex es (h - r) + 1
theorem activeIndex_lt_length (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    activeIndex es h < es.length := by
  induction es generalizing h with
  | nil => simp at hh
  | cons r es ih =>
      by_cases hhr : h < r
      · simp [activeIndex, hhr]
      · have ht : h - r < es.sum := by simp only [List.sum_cons] at hh; omega
        simpa [activeIndex, hhr] using Nat.succ_lt_succ (ih _ ht)
def scaleRadix (k : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, d :: ds => k * d :: ds
  | j + 1, d :: ds => d :: scaleRadix k j ds
theorem scaleRadix_length (k j : ℕ) (ds : List ℕ) :
    (scaleRadix k j ds).length = ds.length := by
  induction ds generalizing j with
  | nil => cases j <;> rfl
  | cons d ds ih => cases j <;> simp [scaleRadix, ih]
theorem scaleRadix_append (k j : ℕ) (ds ts : List ℕ) (hj : j < ds.length) :
    scaleRadix k j (ds ++ ts) = scaleRadix k j ds ++ ts := by
  induction ds generalizing j with
  | nil => simp at hj
  | cons d ds ih =>
      cases j with
      | zero => rfl
      | succ j =>
          have ht : j < ds.length := by simpa using hj
          simp [scaleRadix, ih j ht]
theorem partialRadices_zero (es : List ℕ) :
    partialRadices es 0 = List.replicate es.length 1 := by
  cases es with
  | nil => rfl
  | cons r es => simp [partialRadices, List.replicate_succ]
theorem partialRadices_cons_of_le (r h : ℕ) (es : List ℕ) (hrh : r ≤ h) :
    partialRadices (r :: es) h = 2 ^ r :: partialRadices es (h - r) := by
  by_cases hhr : h ≤ r
  · have heq : h = r := by omega
    subst h
    simp [partialRadices, partialRadices_zero]
  · simp [partialRadices, hhr]
theorem partialRadices_succ (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    partialRadices es (h + 1) = scaleRadix 2 (activeIndex es h) (partialRadices es h) := by
  induction es generalizing h with
  | nil => simp at hh
  | cons r es ih =>
      by_cases hhr : h < r
      · have hle : h ≤ r := by omega
        have hsucc : h + 1 ≤ r := by omega
        simp [partialRadices, activeIndex, hhr, hle, hsucc, scaleRadix,
          pow_succ, Nat.mul_comm]
      · have hrh : r ≤ h := by omega
        have ht : h - r < es.sum := by simp only [List.sum_cons] at hh; omega
        rw [partialRadices_cons_of_le r (h + 1) es (by omega),
          partialRadices_cons_of_le r h es hrh]
        simp only [activeIndex, if_neg hhr, scaleRadix]
        rw [show h + 1 - r = (h - r) + 1 by omega, ih _ ht]
def chainRadices (es : List ℕ) (h : ℕ) : List ℕ :=
  partialRadices es h ++ [2 ^ (es.sum - h)]
theorem chainRadices_length (es : List ℕ) (h : ℕ) :
    (chainRadices es h).length = es.length + 1 := by
  simp [chainRadices, partialRadices_length]
theorem mixedRadix_capacity_append (ds ts : List ℕ) :
    MixedRadix.capacity (ds ++ ts) = MixedRadix.capacity ds * MixedRadix.capacity ts := by
  induction ds with
  | nil => simp [MixedRadix.capacity]
  | cons d ds ih => simp [MixedRadix.capacity, ih, Nat.mul_assoc]
theorem chainRadices_capacity (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    MixedRadix.capacity (chainRadices es h) = 2 ^ es.sum := by
  rw [chainRadices, mixedRadix_capacity_append, partialRadices_capacity es h hh]
  simp only [MixedRadix.capacity, Nat.mul_one]
  rw [← pow_add, Nat.add_sub_of_le hh]
theorem partialRadices_pos (es : List ℕ) (h : ℕ) :
    ∀ d ∈ partialRadices es h, 0 < d := by
  induction es generalizing h with
  | nil => simp [partialRadices]
  | cons r es ih =>
      simp only [partialRadices]
      split_ifs with hhr
      · intro d hd
        simp only [List.mem_cons, List.mem_replicate] at hd
        rcases hd with rfl | ⟨_, rfl⟩ <;> positivity
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · positivity
        · exact ih _ _ hd
theorem chainRadices_pos (es : List ℕ) (h : ℕ) :
    ∀ d ∈ chainRadices es h, 0 < d := by
  intro d hd
  simp only [chainRadices, List.mem_append, List.mem_singleton] at hd
  rcases hd with hd | rfl
  · exact partialRadices_pos es h d hd
  · positivity
theorem mixedRadix_valid_digits_of_pos (ds : List ℕ) (e : ℕ)
    (hd : ∀ d ∈ ds, 0 < d) : MixedRadix.Valid ds (MixedRadix.digits ds e) := by
  induction ds generalizing e with
  | nil => trivial
  | cons d ds ih =>
      exact ⟨Nat.mod_lt e (hd d (by simp)), ih _ (fun a ha => hd a (by simp [ha]))⟩
theorem mixedRadix_valid_append (ds ts a b : List ℕ)
    (ha : MixedRadix.Valid ds a) (hb : MixedRadix.Valid ts b) :
    MixedRadix.Valid (ds ++ ts) (a ++ b) := by
  induction ds generalizing a with
  | nil => cases a <;> simp_all [MixedRadix.Valid]
  | cons d ds ih =>
      cases a with
      | nil => cases ha
      | cons c cs => exact ⟨ha.1, ih cs ha.2⟩
theorem chainIndex_valid (es : List ℕ) (h e : ℕ) (hh : h ≤ es.sum)
    (he : e < 2 ^ es.sum) : MixedRadix.Valid (chainRadices es h) (chainIndex es h e) := by
  apply mixedRadix_valid_append
  · exact mixedRadix_valid_digits_of_pos _ _ (partialRadices_pos es h)
  · refine ⟨?_, trivial⟩
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ h)).2
    simpa [← pow_add, Nat.sub_add_cancel hh] using he
theorem chainIndex_mem_digitBox (es : List ℕ) (h e : ℕ) (hh : h ≤ es.sum)
    (he : e < 2 ^ es.sum) : chainIndex es h e ∈ digitBox (chainRadices es h) :=
  (mem_digitBox_iff _ _).2 (chainIndex_valid es h e hh he)
def momentBoxRadices : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, d :: ds => 3 * d :: ds.map (2 * ·)
  | j + 1, d :: ds => 2 * d :: momentBoxRadices j ds
def basisMomentRadices (es : List ℕ) (h : ℕ) : List ℕ :=
  momentBoxRadices (activeIndex es h) (chainRadices es h)
theorem momentBoxRadices_length (j : ℕ) (ds : List ℕ) :
    (momentBoxRadices j ds).length = ds.length := by
  induction ds generalizing j with
  | nil => cases j <;> rfl
  | cons d ds ih => cases j <;> simp [momentBoxRadices, ih]
theorem basisMomentRadices_length (es : List ℕ) (h : ℕ) :
    (basisMomentRadices es h).length = es.length + 1 := by
  simp [basisMomentRadices, momentBoxRadices_length, chainRadices_length]
theorem mixedRadix_capacity_map_mul (k : ℕ) (ds : List ℕ) :
    MixedRadix.capacity (ds.map (k * ·)) = k ^ ds.length * MixedRadix.capacity ds := by
  induction ds with
  | nil => simp [MixedRadix.capacity]
  | cons d ds ih =>
      simp only [List.map_cons, MixedRadix.capacity, ih, List.length_cons, pow_succ]
      ring
theorem momentBoxRadices_capacity (j : ℕ) (ds : List ℕ) (hj : j < ds.length) :
    MixedRadix.capacity (momentBoxRadices j ds) =
      3 * 2 ^ (ds.length - 1) * MixedRadix.capacity ds := by
  induction ds generalizing j with
  | nil => simp at hj
  | cons d ds ih =>
      cases j with
      | zero =>
          simp only [momentBoxRadices, MixedRadix.capacity, mixedRadix_capacity_map_mul,
            List.length_cons, Nat.add_sub_cancel]
          ring
      | succ j =>
          have ht : j < ds.length := by simpa using hj
          have hl : ds.length = (ds.length - 1) + 1 := by omega
          simp only [momentBoxRadices, MixedRadix.capacity, ih j ht,
            List.length_cons, Nat.add_sub_cancel]
          nth_rw 2 [hl]
          rw [pow_succ]
          ring
theorem basisMomentRadices_capacity (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    MixedRadix.capacity (basisMomentRadices es h) = 3 * 2 ^ es.length * 2 ^ es.sum := by
  rw [basisMomentRadices, momentBoxRadices_capacity]
  · rw [chainRadices_length, Nat.add_sub_cancel, chainRadices_capacity es h (by omega)]
  · rw [chainRadices_length]
    exact (activeIndex_lt_length es h hh).trans (Nat.lt_succ_self _)
theorem basisMomentBox_card (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (digitBox (basisMomentRadices es h)).card = 3 * 2 ^ es.length * 2 ^ es.sum := by
  rw [digitBox_card, basisMomentRadices_capacity es h hh]
theorem mixedRadix_valid_double (ds a : List ℕ) (ha : MixedRadix.Valid ds a) :
    MixedRadix.Valid (ds.map (2 * ·)) a := by
  induction ds generalizing a with
  | nil => cases a <;> simp_all [MixedRadix.Valid]
  | cons d ds ih =>
      cases a with
      | nil => cases ha
      | cons c cs =>
          exact ⟨by change c < 2 * d; have hc := ha.1; omega, ih cs ha.2⟩
theorem mixedRadix_valid_scaleRadix_two (j : ℕ) (ds a : List ℕ)
    (ha : MixedRadix.Valid ds a) : MixedRadix.Valid (scaleRadix 2 j ds) a := by
  induction ds generalizing j a with
  | nil => cases a <;> cases j <;> simp_all [MixedRadix.Valid, scaleRadix]
  | cons d ds ih =>
      cases a with
      | nil => cases ha
      | cons c cs =>
          cases j with
          | zero => exact ⟨by have hc := ha.1; omega, ha.2⟩
          | succ j => exact ⟨ha.1, ih j cs ha.2⟩
theorem mixedRadix_valid_digitAdd_double (ds a b : List ℕ)
    (ha : MixedRadix.Valid ds a) (hb : MixedRadix.Valid ds b) :
    MixedRadix.Valid (ds.map (2 * ·)) (digitAdd a b) := by
  induction ds generalizing a b with
  | nil => cases a <;> cases b <;> simp_all [MixedRadix.Valid, digitAdd]
  | cons d ds ih =>
      cases a with
      | nil => cases ha
      | cons c cs =>
          cases b with
          | nil => cases hb
          | cons e es =>
              exact ⟨by change c + e < 2 * d; have hc := ha.1; have he := hb.1; omega,
                ih cs es ha.2 hb.2⟩
theorem mixedRadix_valid_moment_digitAdd (j : ℕ) (ds a b : List ℕ)
    (ha : MixedRadix.Valid ds a) (hb : MixedRadix.Valid (scaleRadix 2 j ds) b) :
    MixedRadix.Valid (momentBoxRadices j ds) (digitAdd a b) := by
  induction ds generalizing j a b with
  | nil =>
      cases a <;> cases b <;> cases j <;>
        simp_all [MixedRadix.Valid, scaleRadix, momentBoxRadices, digitAdd]
  | cons d ds ih =>
      cases a with
      | nil => cases ha
      | cons c cs =>
          cases j with
          | zero =>
              cases b with
              | nil => cases hb
              | cons e es =>
                  exact ⟨by have hc := ha.1; have he := hb.1; omega,
                    mixedRadix_valid_digitAdd_double ds cs es ha.2 hb.2⟩
          | succ j =>
              cases b with
              | nil => cases hb
              | cons e es =>
                  exact ⟨by have hc := ha.1; have he := hb.1; omega,
                    ih j cs es ha.2 hb.2⟩
theorem mixedRadix_valid_momentRadices (j : ℕ) (ds a : List ℕ)
    (ha : MixedRadix.Valid ds a) : MixedRadix.Valid (momentBoxRadices j ds) a := by
  induction ds generalizing j a with
  | nil => cases a <;> cases j <;> simp_all [MixedRadix.Valid, momentBoxRadices]
  | cons d ds ih =>
      cases a with
      | nil => cases ha
      | cons c cs =>
          cases j with
          | zero =>
              exact ⟨by have hc := ha.1; omega, mixedRadix_valid_double ds cs ha.2⟩
          | succ j => exact ⟨by have hc := ha.1; omega, ih j cs ha.2⟩
theorem mixedRadix_valid_momentRadices_of_scaled (j : ℕ) (ds a : List ℕ)
    (ha : MixedRadix.Valid (scaleRadix 2 j ds) a) :
    MixedRadix.Valid (momentBoxRadices j ds) a := by
  induction ds generalizing j a with
  | nil => cases a <;> cases j <;> simp_all [MixedRadix.Valid, scaleRadix, momentBoxRadices]
  | cons d ds ih =>
      cases j with
      | zero =>
          cases a with
          | nil => cases ha
          | cons c cs =>
              exact ⟨by have hc := ha.1; omega, mixedRadix_valid_double ds cs ha.2⟩
      | succ j =>
          cases a with
          | nil => cases ha
          | cons c cs => exact ⟨by have hc := ha.1; omega, ih j cs ha.2⟩
theorem chainRadices_old_embedding (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    scaleRadix 2 (activeIndex es h) (chainRadices es h) =
      partialRadices es (h + 1) ++ [2 ^ (es.sum - h)] := by
  rw [chainRadices, scaleRadix_append]
  · rw [← partialRadices_succ es h hh]
  · rw [partialRadices_length]
    exact activeIndex_lt_length es h hh
theorem chainIndex_doubleLast_valid (es : List ℕ) (h e : ℕ) (hh : h < es.sum)
    (he : e < 2 ^ es.sum) :
    MixedRadix.Valid (scaleRadix 2 (activeIndex es h) (chainRadices es h))
      (doubleLast (chainIndex es (h + 1) e)) := by
  rw [chainRadices_old_embedding es h hh, chainIndex, doubleLast_append_singleton]
  apply mixedRadix_valid_append
  · exact mixedRadix_valid_digits_of_pos _ _ (partialRadices_pos es (h + 1))
  · refine ⟨?_, trivial⟩
    have hq : e / 2 ^ (h + 1) < 2 ^ (es.sum - (h + 1)) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (h + 1))).2
      simpa [← pow_add, Nat.sub_add_cancel (by omega : h + 1 ≤ es.sum)] using he
    have hp : 2 ^ (es.sum - h) = 2 * 2 ^ (es.sum - (h + 1)) := by
      rw [show es.sum - h = (es.sum - (h + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    rw [hp]
    exact Nat.mul_lt_mul_of_pos_left hq (by decide)
theorem chainIndex_doubleLast_length (es : List ℕ) (h e : ℕ) :
    (doubleLast (chainIndex es (h + 1) e)).length = es.length + 1 := by
  rw [doubleLast_length, chainIndex_length]
theorem chainIndex_valid_momentRadices (es : List ℕ) (h e : ℕ) (hh : h < es.sum)
    (he : e < 2 ^ es.sum) :
    MixedRadix.Valid (basisMomentRadices es h) (chainIndex es h e) :=
  mixedRadix_valid_momentRadices _ _ _ (chainIndex_valid es h e (by omega) he)
theorem chainIndex_doubleLast_valid_momentRadices (es : List ℕ) (h e : ℕ)
    (hh : h < es.sum) (he : e < 2 ^ es.sum) :
    MixedRadix.Valid (basisMomentRadices es h) (doubleLast (chainIndex es (h + 1) e)) :=
  mixedRadix_valid_momentRadices_of_scaled _ _ _ (chainIndex_doubleLast_valid es h e hh he)
theorem chainIndex_add_valid_momentRadices (es : List ℕ) (h e f : ℕ)
    (hh : h < es.sum) (he : e < 2 ^ es.sum) (hf : f < 2 ^ es.sum) :
    MixedRadix.Valid (basisMomentRadices es h)
      (digitAdd (chainIndex es h e) (chainIndex es h f)) :=
  mixedRadix_valid_moment_digitAdd _ _ _ _ (chainIndex_valid es h e (by omega) he)
    (mixedRadix_valid_scaleRadix_two _ _ _ (chainIndex_valid es h f (by omega) hf))
theorem chainIndex_merge_valid_momentRadices (es : List ℕ) (h e f : ℕ)
    (hh : h < es.sum) (he : e < 2 ^ es.sum) (hf : f < 2 ^ es.sum) :
    MixedRadix.Valid (basisMomentRadices es h)
      (digitAdd (chainIndex es h e) (doubleLast (chainIndex es (h + 1) f))) :=
  mixedRadix_valid_moment_digitAdd _ _ _ _ (chainIndex_valid es h e (by omega) he)
    (chainIndex_doubleLast_valid es h f hh hf)
theorem chainIndex_add_mem_momentBox (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (e f : Fin (2 ^ es.sum)) :
    digitAdd (chainIndex es h e.val) (chainIndex es h f.val) ∈
      digitBox (basisMomentRadices es h) :=
  (mem_digitBox_iff _ _).2 (chainIndex_add_valid_momentRadices es h e.val f.val hh e.isLt f.isLt)
theorem chainIndex_merge_mem_momentBox (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (e f : Fin (2 ^ es.sum)) :
    digitAdd (chainIndex es h e.val) (doubleLast (chainIndex es (h + 1) f.val)) ∈
      digitBox (basisMomentRadices es h) :=
  (mem_digitBox_iff _ _).2 (chainIndex_merge_valid_momentRadices es h e.val f.val hh e.isLt f.isLt)
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem mixedRadix_valid_digitSub_max (ds γ : List ℕ) (hγ : MixedRadix.Valid ds γ) :
    MixedRadix.Valid ds (digitSub (ds.map (· - 1)) γ) := by
  induction ds generalizing γ with
  | nil => cases γ <;> simp_all [MixedRadix.Valid, digitSub]
  | cons d ds ih =>
      cases γ with
      | nil => cases hγ
      | cons a as =>
          refine ⟨?_, ih as hγ.2⟩
          change d - 1 - a < d
          have ha := hγ.1
          omega
theorem mixedRadix_max_reverse_collision_iff (ds α γ η : List ℕ)
    (hα : MixedRadix.Valid ds α) (hγ : MixedRadix.Valid ds γ)
    (hη : MixedRadix.Valid ds η) (hsum : MixedRadix.Valid ds (digitAdd α η)) :
    (MixedRadix.encode ds (digitSub (ds.map (· - 1)) γ) + MixedRadix.encode ds η =
      MixedRadix.encode ds (digitSub (ds.map (· - 1)) α)) ↔ γ = digitAdd α η := by
  exact mixedRadix_reverse_collision_iff ds (ds.map (· - 1)) α γ η
    (List.length_map ..) (valid_length_eq ds α hα) (valid_length_eq ds γ hγ)
    (valid_length_eq ds η hη) (valid_le_radix_sub_one ds γ hγ)
    (valid_le_radix_sub_one ds α hα) (valid_le_radix_sub_one ds _ hsum) hγ hsum
abbrev BasisMomentIndex (es : List ℕ) (h : ℕ) := ↥(digitBox (basisMomentRadices es h))
def basisMomentWidth (es : List ℕ) (h : ℕ) : ℕ :=
  MixedRadix.capacity (basisMomentRadices es h)
def basisMomentMaximum (es : List ℕ) (h : ℕ) : List ℕ :=
  (basisMomentRadices es h).map (· - 1)
theorem basisMomentWidth_eq (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    basisMomentWidth es h = 3 * 2 ^ es.length * 2 ^ es.sum :=
  basisMomentRadices_capacity es h hh
theorem basisMomentIndex_card (es : List ℕ) (h : ℕ) :
    Fintype.card (BasisMomentIndex es h) = basisMomentWidth es h := by
  rw [Fintype.card_coe, digitBox_card]
  rfl
def basisMomentEncode (es : List ℕ) (h : ℕ) (γ : BasisMomentIndex es h) :
    Fin (basisMomentWidth es h) :=
  ⟨MixedRadix.encode (basisMomentRadices es h) (digitSub (basisMomentMaximum es h) γ.val),
    MixedRadix.encode_lt_capacity _ _ (mixedRadix_valid_digitSub_max _ _
      ((mem_digitBox_iff _ _).1 γ.property))⟩
def basisCurrentEncode (es : List ℕ) (h : ℕ) (hh : h < es.sum) (β : Fin (2 ^ es.sum)) :
    Fin (basisMomentWidth es h) :=
  ⟨MixedRadix.encode (basisMomentRadices es h) (chainIndex es h β.val),
    MixedRadix.encode_lt_capacity _ _ (chainIndex_valid_momentRadices es h β.val hh β.isLt)⟩
def basisOldEncode (es : List ℕ) (h : ℕ) (hh : h < es.sum) (β : Fin (2 ^ es.sum)) :
    Fin (basisMomentWidth es h) :=
  ⟨MixedRadix.encode (basisMomentRadices es h) (doubleLast (chainIndex es (h + 1) β.val)),
    MixedRadix.encode_lt_capacity _ _
      (chainIndex_doubleLast_valid_momentRadices es h β.val hh β.isLt)⟩
def basisMomentSelect (es : List ℕ) (h : ℕ) (hh : h < es.sum) (α : Fin (2 ^ es.sum)) :
    Fin (2 * basisMomentWidth es h) :=
  ⟨MixedRadix.encode (basisMomentRadices es h)
      (digitSub (basisMomentMaximum es h) (chainIndex es h α.val)), by
    have hlt := MixedRadix.encode_lt_capacity _ _ (mixedRadix_valid_digitSub_max _ _
      (chainIndex_valid_momentRadices es h α.val hh α.isLt))
    change MixedRadix.encode (basisMomentRadices es h)
      (digitSub ((basisMomentRadices es h).map (· - 1)) (chainIndex es h α.val)) <
        2 * MixedRadix.capacity (basisMomentRadices es h)
    omega⟩
def basisCurrentMomentIndex (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (α β : Fin (2 ^ es.sum)) : BasisMomentIndex es h :=
  ⟨digitAdd (chainIndex es h α.val) (chainIndex es h β.val),
    chainIndex_add_mem_momentBox es h hh α β⟩
def basisOldMomentIndex (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (α β : Fin (2 ^ es.sum)) : BasisMomentIndex es h :=
  ⟨digitAdd (chainIndex es h α.val) (doubleLast (chainIndex es (h + 1) β.val)),
    chainIndex_merge_mem_momentBox es h hh α β⟩
theorem basisCurrentEncode_collision_iff (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (α β : Fin (2 ^ es.sum)) (γ : BasisMomentIndex es h) :
    ((basisMomentEncode es h γ).val + (basisCurrentEncode es h hh β).val =
      (basisMomentSelect es h hh α).val) ↔ γ = basisCurrentMomentIndex es h hh α β := by
  change (MixedRadix.encode (basisMomentRadices es h)
      (digitSub ((basisMomentRadices es h).map (· - 1)) γ.val) +
      MixedRadix.encode (basisMomentRadices es h) (chainIndex es h β.val) =
      MixedRadix.encode (basisMomentRadices es h)
        (digitSub ((basisMomentRadices es h).map (· - 1)) (chainIndex es h α.val))) ↔ _
  rw [mixedRadix_max_reverse_collision_iff _ _ _ _
    (chainIndex_valid_momentRadices es h α.val hh α.isLt)
    ((mem_digitBox_iff _ _).1 γ.property)
    (chainIndex_valid_momentRadices es h β.val hh β.isLt)
    (chainIndex_add_valid_momentRadices es h α.val β.val hh α.isLt β.isLt)]
  constructor
  · intro heq
    exact Subtype.val_injective heq
  · intro heq
    exact congrArg Subtype.val heq
theorem basisOldEncode_collision_iff (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (α β : Fin (2 ^ es.sum)) (γ : BasisMomentIndex es h) :
    ((basisMomentEncode es h γ).val + (basisOldEncode es h hh β).val =
      (basisMomentSelect es h hh α).val) ↔ γ = basisOldMomentIndex es h hh α β := by
  change (MixedRadix.encode (basisMomentRadices es h)
      (digitSub ((basisMomentRadices es h).map (· - 1)) γ.val) +
      MixedRadix.encode (basisMomentRadices es h) (doubleLast (chainIndex es (h + 1) β.val)) =
      MixedRadix.encode (basisMomentRadices es h)
        (digitSub ((basisMomentRadices es h).map (· - 1)) (chainIndex es h α.val))) ↔ _
  rw [mixedRadix_max_reverse_collision_iff _ _ _ _
    (chainIndex_valid_momentRadices es h α.val hh α.isLt)
    ((mem_digitBox_iff _ _).1 γ.property)
    (chainIndex_doubleLast_valid_momentRadices es h β.val hh β.isLt)
    (chainIndex_merge_valid_momentRadices es h α.val β.val hh α.isLt β.isLt)]
  constructor
  · intro heq
    exact Subtype.val_injective heq
  · intro heq
    exact congrArg Subtype.val heq
theorem encodedMomentMatrix_basisCurrent (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (M : BasisMomentIndex es h → R) (α β : Fin (2 ^ es.sum)) :
    encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
      (basisCurrentEncode es h hh) (basisMomentSelect es h hh) M α β =
        M (basisCurrentMomentIndex es h hh α β) := by
  classical
  unfold encodedMomentMatrix
  simp only [basisCurrentEncode_collision_iff]
  simp
theorem encodedMomentMatrix_basisOld (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (M : BasisMomentIndex es h → R) (α β : Fin (2 ^ es.sum)) :
    encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
      (basisOldEncode es h hh) (basisMomentSelect es h hh) M α β =
        M (basisOldMomentIndex es h hh α β) := by
  classical
  unfold encodedMomentMatrix
  simp only [basisOldEncode_collision_iff]
  simp
noncomputable def basisMomentData (L : ℕ) (es : List ℕ) (h : ℕ)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X]) :
    BasisMomentIndex es h → Truncated R L :=
  fun γ => basisMomentArray (2 ^ es.sum) L a es b h γ.val
theorem encodedMomentMatrix_eq_basisMomentMatrix (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X]) :
    encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
      (basisCurrentEncode es h hh) (basisMomentSelect es h hh) (basisMomentData L es h a b) =
        basisMomentMatrix (2 ^ es.sum) L a es b h := by
  funext α β
  rw [encodedMomentMatrix_basisCurrent]
  exact (basisMomentMatrix_eq_array (2 ^ es.sum) L a es b h (Nat.le_of_lt hh) α β).symm
theorem encodedMomentMatrix_eq_basisMixedMomentMatrix (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X]) :
    encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
      (basisOldEncode es h hh) (basisMomentSelect es h hh) (basisMomentData L es h a b) =
        basisMixedMomentMatrix (2 ^ es.sum) L a es b h := by
  funext α β
  rw [encodedMomentMatrix_basisOld]
  exact (basisMixedMomentMatrix_eq_array (2 ^ es.sum) L a es b h hh α β).symm
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
variable {R : Type u} [CommRing R]
abbrev BasisCoordinateFixed (L : ℕ) (es : List ℕ) (h : ℕ) :=
  Fin (2 ^ es.sum) ⊕ (BasisMomentIndex es h × Fin L)
noncomputable def basisCurrentAction (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) (q : ℕ) :
    Circuit (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) q) (Block (2 ^ es.sum) q) :=
  momentActionCircuit R (2 ^ es.sum) L q (basisMomentWidth es h) Sum.inr
    (basisMomentEncode es h) (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
noncomputable def basisMixedAction (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) (q : ℕ) :
    Circuit (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) q) (Block (2 ^ es.sum) q) :=
  momentActionCircuit R (2 ^ es.sum) L q (basisMomentWidth es h) Sum.inr
    (basisMomentEncode es h) (basisOldEncode es h hh) (basisMomentSelect es h hh)
noncomputable def basisCoordinateCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L) (Block (2 ^ es.sum) L) :=
  coordinateSolveCircuit.{u} (2 ^ es.sum) Sum.inl (basisCurrentAction R L es h hh) L
    (basisMixedAction R L es h hh L)
noncomputable def basisCurrentPolynomialMatrix (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (M : BasisMomentIndex es h × Fin L → R) :
    Matrix (Fin (2 ^ es.sum)) (Fin (2 ^ es.sum)) R[X] :=
  momentActionMatrix (2 ^ es.sum) L (basisMomentWidth es h) Sum.inr
    (basisMomentEncode es h) (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
    (Sum.elim a M)
noncomputable def basisMixedPolynomialMatrix (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (M : BasisMomentIndex es h × Fin L → R) :
    Matrix (Fin (2 ^ es.sum)) (Fin (2 ^ es.sum)) R[X] :=
  momentActionMatrix (2 ^ es.sum) L (basisMomentWidth es h) Sum.inr
    (basisMomentEncode es h) (basisOldEncode es h hh) (basisMomentSelect es h hh)
    (Sum.elim a M)
theorem basisCurrentAction_correct (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (M : BasisMomentIndex es h × Fin L → R)
    (q : ℕ) (x : Block (2 ^ es.sum) q → R) (i : Fin (2 ^ es.sum)) (j : Fin q) :
    (basisCurrentAction R L es h hh q).eval (Sum.elim (Sum.elim a M) x) (i, j) =
      ((basisCurrentPolynomialMatrix L es h hh a M *ᵥ polynomialBlock x) i).coeff j.val :=
  momentActionCircuit_correct _ _ _ _ _ _ _ _ _ _ _ _
theorem basisCurrentPolynomialMatrix_quotient (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ) :
    quotientSystemMatrix (q := L) (basisCurrentPolynomialMatrix L es h hh a M) =
      basisMomentMatrix (2 ^ es.sum) L a es b h := by
  ext i j
  change AdjoinRoot.mk ((X : R[X]) ^ L)
    (encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
      (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
      (fixedMomentPolynomial L Sum.inr (Sum.elim a M)) i j) = _
  rw [map_encodedMomentMatrix]
  change encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
    (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
    (fun γ => toTruncated (fun k => M (γ, k))) i j = _
  rw [show (fun γ => toTruncated (fun k => M (γ, k))) = basisMomentData L es h a b from
    funext hM, encodedMomentMatrix_eq_basisMomentMatrix]
theorem basisMixedPolynomialMatrix_quotient (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ) :
    quotientSystemMatrix (q := L) (basisMixedPolynomialMatrix L es h hh a M) =
      basisMixedMomentMatrix (2 ^ es.sum) L a es b h := by
  ext i j
  change AdjoinRoot.mk ((X : R[X]) ^ L)
    (encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
      (basisOldEncode es h hh) (basisMomentSelect es h hh)
      (fixedMomentPolynomial L Sum.inr (Sum.elim a M)) i j) = _
  rw [map_encodedMomentMatrix]
  change encodedMomentMatrix (basisMomentWidth es h) (basisMomentEncode es h)
    (basisOldEncode es h hh) (basisMomentSelect es h hh)
    (fun γ => toTruncated (fun k => M (γ, k))) i j = _
  rw [show (fun γ => toTruncated (fun k => M (γ, k))) = basisMomentData L es h a b from
    funext hM, encodedMomentMatrix_eq_basisMixedMomentMatrix]
theorem basisCurrentPolynomialMatrix_constantTerm (L : ℕ) (hL : 0 < L)
    (es : List ℕ) (h : ℕ) (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R)
    (b : Fin es.length → R[X]) (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ) :
    (basisCurrentPolynomialMatrix L es h hh a M).map Polynomial.constantCoeff =
      hankel (monicPolynomial (2 ^ es.sum) a) (2 ^ es.sum) := by
  calc
    _ = (quotientSystemMatrix (q := L)
        (basisCurrentPolynomialMatrix L es h hh a M)).map (Truncated.constantTerm R L hL) := by
          ext i j
          exact (Truncated.constantTerm_mk R L hL
            (basisCurrentPolynomialMatrix L es h hh a M i j)).symm
    _ = _ := by
      rw [basisCurrentPolynomialMatrix_quotient L es h hh a b M hM,
        basisMomentMatrix_constantTerm (2 ^ es.sum) L hL a es b h]
theorem basisMixedAction_quotient (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (p : Block (2 ^ es.sum) L → R) :
    quotientBlock ((basisMixedAction R L es h hh L).eval (Sum.elim (Sum.elim a M) p)) =
      basisMixedMomentMatrix (2 ^ es.sum) L a es b h *ᵥ quotientBlock p := by
  rw [← basisMixedPolynomialMatrix_quotient L es h hh a b M hM,
    quotientSystemMatrix_mulVec]
  funext i
  exact momentActionCircuit_quotient _ _ _ _ _ _ _ _ _ _ _
theorem basisCoordinateCircuit_correct (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (p : Block (2 ^ es.sum) L → R) :
    quotientBlock ((basisCoordinateCircuit R L es h hh).eval (Sum.elim (Sum.elim a M) p)) =
      basisChange (2 ^ es.sum) L a es b h *ᵥ quotientBlock p := by
  refine coordinateSolveCircuit_eq_coordinateChange (2 ^ es.sum) L Sum.inl
    (basisCurrentAction R L es h hh) (basisMixedAction R L es h hh L) (Sum.elim a M)
    (basisCurrentPolynomialMatrix L es h hh a M)
    (basisChainMatrix (2 ^ es.sum) L a es b h)
    (basisChainMatrix (2 ^ es.sum) L a es b (h + 1))
    (hankel (monicPolynomial (2 ^ es.sum)
      (fun i => algebraMap R (Truncated R L) (a i))) (2 ^ es.sum))
    (basisChainMatrix_isUnit (2 ^ es.sum) L hL a es b h)
    (hankel_monicPolynomial_isUnit (2 ^ es.sum) _) ?_ ?_ ?_ ?_ p
  · simpa only [Function.comp_def, Sum.elim_inl] using
      basisCurrentPolynomialMatrix_constantTerm L hL es h hh a b M hM
  · exact fun q x i j => basisCurrentAction_correct L es h hh a M q x i j
  · rw [basisCurrentPolynomialMatrix_quotient L es h hh a b M hM, basisMomentMatrix_eq_gram]
  · intro x
    simpa only [basisMixedMomentMatrix_eq, Matrix.mulVec_mulVec] using
      basisMixedAction_quotient L es h hh a b M hM x
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree DivisionFree.PolynomialArithmetic
open AlmostLinear AlmostLinear.Hensel
def mCoordinateSolveCircuit (cP n : ℕ) (selectModulus : ℕ → ℕ) (action : ℕ → List Instr) (q : ℕ)
    (rhs : List Instr) : List Instr :=
  pcomp (ppair [.wire (List.range cP)] rhs)
    (mSolve cP n (mHenselBase cP n selectModulus) action q)
theorem mCoordinateSolveCircuit_rep {P : Type} [Fintype P] [HasEnum P] (n : ℕ)
    (selectModulus : Fin n → P) (sm : ℕ → ℕ)
    (hsm : ∀ i : Fin n, sm i.val = (en P (selectModulus i)).val)
    {action : ℕ → List Instr} {actionC : ∀ q, DivisionFree.Circuit (P ⊕ Block n q) (Block n q)}
    (ha : ∀ q, PRep (action q) (actionC q) (en _) (en _)) (q : ℕ) {rhs : List Instr}
    {rhsC : DivisionFree.Circuit (P ⊕ Block n q) (Block n q)} (hr : PRep rhs rhsC (en _) (en _)) :
    PRep (mCoordinateSolveCircuit (HasEnum.card P) n sm action q rhs)
      (coordinateSolveCircuit.{0} n selectModulus actionC q rhsC)
      (en (P ⊕ Block n q)) (en (Block n q)) := by
  unfold mCoordinateSolveCircuit coordinateSolveCircuit
  exact rep_comp (rep_pair (rep_wire_range _ _ _ _ rfl (fun p => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega))))) hr)
    (mSolve_rep n (mHenselBase_rep n selectModulus sm (fun i => hsm i)) ha q)
def fMomentEncode (es : List ℕ) (h : ℕ) (e : ℕ) : ℕ :=
  MixedRadix.encode (basisMomentRadices es h)
    (digitSub (basisMomentMaximum es h) (MixedRadix.digits (basisMomentRadices es h) e))
def gCurrentEncode (es : List ℕ) (h : ℕ) (i : ℕ) : ℕ :=
  MixedRadix.encode (basisMomentRadices es h) (chainIndex es h i)
def gOldEncode (es : List ℕ) (h : ℕ) (i : ℕ) : ℕ :=
  MixedRadix.encode (basisMomentRadices es h) (doubleLast (chainIndex es (h + 1) i))
def sMomentSelect (es : List ℕ) (h : ℕ) (i : ℕ) : ℕ :=
  MixedRadix.encode (basisMomentRadices es h)
    (digitSub (basisMomentMaximum es h) (chainIndex es h i))
theorem fMomentEncode_spec (es : List ℕ) (h : ℕ) (γ : BasisMomentIndex es h) :
    fMomentEncode es h (en (BasisMomentIndex es h) γ).val = (basisMomentEncode es h γ).val := by
  unfold fMomentEncode basisMomentEncode
  show MixedRadix.encode _ (digitSub _ (MixedRadix.digits _
    (MixedRadix.encode (basisMomentRadices es h) γ.1))) = _
  rw [MixedRadix.digits_encode _ _ ((mem_digitBox_iff _ _).1 γ.2)]
def cFixed (L : ℕ) (es : List ℕ) (h : ℕ) : ℕ :=
  2 ^ es.sum + MixedRadix.capacity (basisMomentRadices es h) * L
def mBasisCurrentAction (L : ℕ) (es : List ℕ) (h q : ℕ) : List Instr :=
  mMomentActionCircuit (cFixed L es h) (MixedRadix.capacity (basisMomentRadices es h))
    (2 ^ es.sum) L q (basisMomentWidth es h) (fun k => 2 ^ es.sum + k) (fMomentEncode es h)
    (gCurrentEncode es h) (sMomentSelect es h)
def mBasisMixedAction (L : ℕ) (es : List ℕ) (h q : ℕ) : List Instr :=
  mMomentActionCircuit (cFixed L es h) (MixedRadix.capacity (basisMomentRadices es h))
    (2 ^ es.sum) L q (basisMomentWidth es h) (fun k => 2 ^ es.sum + k) (fMomentEncode es h)
    (gOldEncode es h) (sMomentSelect es h)
theorem mBasisCurrentAction_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (q : ℕ) :
    PRep (mBasisCurrentAction L es h q) (basisCurrentAction R L es h hh q)
      (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) q)) (en (Block (2 ^ es.sum) q)) := by
  unfold mBasisCurrentAction basisCurrentAction
  exact mMomentActionCircuit_rep R (P := BasisCoordinateFixed L es h)
    (Γ := BasisMomentIndex es h) (2 ^ es.sum) L q (basisMomentWidth es h) Sum.inr
    (basisMomentEncode es h) (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
    _ _ _ _ (fun x => rfl) (fMomentEncode_spec es h) (fun i => rfl) (fun i => rfl)
theorem mBasisMixedAction_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (q : ℕ) :
    PRep (mBasisMixedAction L es h q) (basisMixedAction R L es h hh q)
      (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) q)) (en (Block (2 ^ es.sum) q)) := by
  unfold mBasisMixedAction basisMixedAction
  exact mMomentActionCircuit_rep R (P := BasisCoordinateFixed L es h)
    (Γ := BasisMomentIndex es h) (2 ^ es.sum) L q (basisMomentWidth es h) Sum.inr
    (basisMomentEncode es h) (basisOldEncode es h hh) (basisMomentSelect es h hh)
    _ _ _ _ (fun x => rfl) (fMomentEncode_spec es h) (fun i => rfl) (fun i => rfl)
def mBasisCoordinateCircuit (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  mCoordinateSolveCircuit (cFixed L es h) (2 ^ es.sum) (fun i => i) (mBasisCurrentAction L es h) L
    (mBasisMixedAction L es h L)
theorem mBasisCoordinateCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    PRep (mBasisCoordinateCircuit L es h) (basisCoordinateCircuit R L es h hh)
      (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)) (en (Block (2 ^ es.sum) L)) := by
  unfold mBasisCoordinateCircuit basisCoordinateCircuit
  exact mCoordinateSolveCircuit_rep (P := BasisCoordinateFixed L es h) (2 ^ es.sum) Sum.inl _
    (fun i => rfl) (fun q => mBasisCurrentAction_rep R L es h hh q) L
    (mBasisMixedAction_rep R L es h hh L)
def mFlattenBlockCircuit (cP n q : ℕ) (C : List Instr) : List Instr :=
  pcomp [.wire (List.range (cP + n * q))] (pcomp C [.wire (List.range (n * q))])
theorem mFlattenBlockCircuit_rep {P : Type} [Fintype P] [HasEnum P] (n q : ℕ) {C : List Instr}
    {CC : DivisionFree.Circuit (P ⊕ (Fin n × Fin q)) (Fin n × Fin q)}
    (hC : PRep C CC (en _) (en _)) :
    PRep (mFlattenBlockCircuit (HasEnum.card P) n q C) (flattenBlockCircuit (P := P) n q CC)
      (en (P ⊕ Fin (n * q))) (en (Fin (n * q))) := by
  unfold mFlattenBlockCircuit flattenBlockCircuit
  refine rep_comp (rep_wire_range _ _ _ _ rfl (fun x => ?_))
    (rep_comp hC (rep_wire_range _ _ _ _ rfl (fun t => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair',
      div_pair, mod_pair, Nat.mod_eq_of_lt, Nat.mod_add_div]) <;> (try ring_nf) <;> (try omega))))))
  rcases x with p | ⟨i, j⟩
  · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
  · (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try simp [div_pair', mod_pair', div_pair,
      mod_pair, Nat.mod_eq_of_lt]) <;> (try ring_nf) <;> (try omega)))
end AlmostLinearModComp.Composition.M
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
def liftWE (q : ℕ) (tab : List (List Wire)) (w : Wire) : List Wire :=
  w.elim (fun i => (List.range q).map fun j => Wire.input (i * q + j))
    (fun z => (List.range q).map fun j => Wire.integer (if decide (j = 0) then z else 0))
    (fun k => if decide (k < tab.length) then tab.getD k [] else zeroW q)
theorem liftWE_eq (q : ℕ) (tab : List (List Wire)) (w : Wire) : liftWE q tab w = liftW q tab w := by
  cases w with
  | gate k =>
    simp only [liftWE, liftW, Wire.elim]
    by_cases h : k < tab.length
    · simp [h]
    · simp [h]
  | _ => simp [liftWE, liftW, Wire.elim]
abbrev LSt := List RingGate × List (List Wire)
abbrev encLSt : LSt ↪ List Bool := encPair (encList encGate) (encList (encList encWire))
abbrev encQM : ℕ × Circuit ↪ List Bool := encPair encUnary encCirc
def liftGP (P : ℕ × Circuit) (s : LSt) (g : RingGate) : LSt :=
  g.elim
    (fun a b => (s.1 ++ linGates P.1 RingGate.add (liftWE P.1 s.2 a) (liftWE P.1 s.2 b),
      s.2 ++ [newWires P.1 s.1.length]))
    (fun a b => (s.1 ++ linGates P.1 RingGate.sub (liftWE P.1 s.2 a) (liftWE P.1 s.2 b),
      s.2 ++ [newWires P.1 s.1.length]))
    (fun a b => (s.1 ++ P.2.gates.map (gsubO (liftWE P.1 s.2 a ++ liftWE P.1 s.2 b, s.1.length)),
      s.2 ++ [P.2.outputs.map (wsubO (liftWE P.1 s.2 a ++ liftWE P.1 s.2 b, s.1.length))]))
theorem wsubO_liftSub (q : ℕ) (tab : List (List Wire)) (a b : Wire) (off : ℕ) (w : Wire) :
    Wire.subst (liftSub q tab a b) off w = wsubO (liftWE q tab a ++ liftWE q tab b, off) w := by
  cases w <;> simp [Wire.subst, wsubO, Wire.elim, liftSub, liftWE_eq]
theorem gsubO_liftSub (q : ℕ) (tab : List (List Wire)) (a b : Wire) (off : ℕ) (g : RingGate) :
    RingGate.subst (liftSub q tab a b) off g = gsubO (liftWE q tab a ++ liftWE q tab b, off) g := by
  cases g <;> simp [RingGate.subst, gsubO, RingGate.elim, wsubO_liftSub]
theorem liftG_eq (q : ℕ) (M : Circuit) (st : LS) (g : RingGate) :
    liftG q M st g = ⟨(liftGP (q, M) (st.gates, st.tab) g).1, (liftGP (q, M) (st.gates, st.tab) g).2⟩ := by
  cases g with
  | add a b => simp [liftG, liftGP, RingGate.elim, liftWE_eq]
  | sub a b => simp [liftG, liftGP, RingGate.elim, liftWE_eq]
  | mul a b =>
    simp only [liftG, liftGP, RingGate.elim]
    congr 1
    · congr 1; exact List.map_congr_left (fun g _ => gsubO_liftSub q st.tab a b _ g)
    · congr 2; exact List.map_congr_left (fun w _ => wsubO_liftSub q st.tab a b _ w)
theorem foldl_liftG_eq (q : ℕ) (M : Circuit) (gs : List RingGate) (st : LS) :
    gs.foldl (liftG q M) st =
      ⟨(gs.foldl (liftGP (q, M)) (st.gates, st.tab)).1, (gs.foldl (liftGP (q, M)) (st.gates, st.tab)).2⟩ := by
  induction gs generalizing st with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons]; rw [ih, liftG_eq]
theorem flatLift_eq (q : ℕ) (M F : Circuit) : flatLift q M F =
    ⟨(F.gates.foldl (liftGP (q, M)) ([], [])).1,
      F.outputs.flatMap (liftWE q (F.gates.foldl (liftGP (q, M)) ([], [])).2)⟩ := by
  simp only [flatLift, liftState, foldl_liftG_eq]
  congr 1
  exact List.flatMap_congr (fun w _ => (liftWE_eq _ _ w).symm)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem sing' {α : Type} {encA : α ↪ List Bool} {a : γ → α} (ha : ComputableTidilyInPolyTime a encIn encA) :
    ComputableTidilyInPolyTime (fun x => [a x]) encIn (encList encA) :=
  ComputableTidilyInPolyTime.cons' ha (ComputableTidilyInPolyTime.const [])
theorem liftWE_pt' {q : γ → ℕ} {tab : γ → List (List Wire)} {w : γ → Wire}
    (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (ht : ComputableTidilyInPolyTime tab encIn (encList (encList encWire)))
    (hw : ComputableTidilyInPolyTime w encIn encWire) :
    ComputableTidilyInPolyTime (fun x => liftWE (q x) (tab x) (w x)) encIn (encList encWire) := by
  unfold liftWE
  refine Wire.elim_pt hw ?_ ?_ ?_
  · have hq1 : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
      fun_prop
    refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hq1) ?_
    have hq2 : ComputableTidilyInPolyTime (fun r : (γ × ℕ) × ℕ => q r.1.1)
        (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
    fun_prop
  · have hq1 : ComputableTidilyInPolyTime (fun p : γ × ℤ => q p.1) (encPair encIn encIntBin) encUnary := by
      fun_prop
    refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hq1) ?_
    refine Wire.integer_pt' (ComputableTidilyInPolyTime.cond ?_ ?_ ?_)
    · exact decEq_pt (by fun_prop) (ComputableTidilyInPolyTime.const 0)
    · fun_prop
    · exact ComputableTidilyInPolyTime.const _
  · have h1 : ComputableTidilyInPolyTime (fun p : γ × ℕ => zeroW (q p.1)) (encPair encIn encUnary)
        (encList encWire) := by
      unfold zeroW
      exact ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp (by fun_prop))
        (ComputableTidilyInPolyTime.const _)
    have h2 : ComputableTidilyInPolyTime (fun p : γ × ℕ => tab p.1) (encPair encIn encUnary)
        (encList (encList encWire)) := by fun_prop
    have h3 := (ComputableTidilyInPolyTime.listGetD (encA := encList encWire)
      (encL := encList (encList encWire)) []).comp (h2.prod (ComputableTidilyInPolyTime.snd _ _))
    exact ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.unary_lt'
      (ComputableTidilyInPolyTime.snd _ _) (length_pt' h2)) h3 h1
theorem linGates_add_pt' {q : γ → ℕ} {la lb : γ → List Wire}
    (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (ha : ComputableTidilyInPolyTime la encIn (encList encWire))
    (hb : ComputableTidilyInPolyTime lb encIn (encList encWire)) :
    ComputableTidilyInPolyTime (fun x => linGates (q x) RingGate.add (la x) (lb x)) encIn (encList encGate) := by
  unfold linGates
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hq) ?_
  have ha' : ComputableTidilyInPolyTime (fun p : γ × ℕ => la p.1) (encPair encIn encUnary)
    (encList encWire) := by fun_prop
  have hb' : ComputableTidilyInPolyTime (fun p : γ × ℕ => lb p.1) (encPair encIn encUnary)
    (encList encWire) := by fun_prop
  fun_prop
theorem linGates_sub_pt' {q : γ → ℕ} {la lb : γ → List Wire}
    (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (ha : ComputableTidilyInPolyTime la encIn (encList encWire))
    (hb : ComputableTidilyInPolyTime lb encIn (encList encWire)) :
    ComputableTidilyInPolyTime (fun x => linGates (q x) RingGate.sub (la x) (lb x)) encIn (encList encGate) := by
  unfold linGates
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hq) ?_
  have ha' : ComputableTidilyInPolyTime (fun p : γ × ℕ => la p.1) (encPair encIn encUnary)
    (encList encWire) := by fun_prop
  have hb' : ComputableTidilyInPolyTime (fun p : γ × ℕ => lb p.1) (encPair encIn encUnary)
    (encList encWire) := by fun_prop
  fun_prop
theorem newWires_pt' {q o : γ → ℕ} (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (ho : ComputableTidilyInPolyTime o encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => newWires (q x) (o x)) encIn (encList encWire) := by
  unfold newWires
  refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hq) ?_
  have ho' : ComputableTidilyInPolyTime (fun p : γ × ℕ => o p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  fun_prop
theorem mapGsubO_pt' {l : γ → List RingGate} {P : γ → List Wire × ℕ}
    (hl : ComputableTidilyInPolyTime l encIn (encList encGate)) (hP : ComputableTidilyInPolyTime P encIn encSP) :
    ComputableTidilyInPolyTime (fun x => (l x).map (gsubO (P x))) encIn (encList encGate) := by
  refine ComputableTidilyInPolyTime.mapWithInput hl ?_
  have h := gsubO_pt.comp ((hP.comp (ComputableTidilyInPolyTime.fst encIn encGate)).prod
    (ComputableTidilyInPolyTime.snd encIn encGate))
  exact h
theorem mapWsubO_pt' {l : γ → List Wire} {P : γ → List Wire × ℕ}
    (hl : ComputableTidilyInPolyTime l encIn (encList encWire)) (hP : ComputableTidilyInPolyTime P encIn encSP) :
    ComputableTidilyInPolyTime (fun x => (l x).map (wsubO (P x))) encIn (encList encWire) := by
  refine ComputableTidilyInPolyTime.mapWithInput hl ?_
  have h := wsubO_pt.comp ((hP.comp (ComputableTidilyInPolyTime.fst encIn encWire)).prod
    (ComputableTidilyInPolyTime.snd encIn encWire))
  exact h
end
abbrev encLIn : ((ℕ × Circuit) × LSt) × RingGate ↪ List Bool := encPair (encPair encQM encLSt) encGate
theorem liftGP_pt : ComputableTidilyInPolyTime (fun p : ((ℕ × Circuit) × LSt) × RingGate => liftGP p.1.1 p.1.2 p.2)
    encLIn encLSt := by
  unfold liftGP
  refine RingGate.elim_pt (ComputableTidilyInPolyTime.snd _ _) ?_ ?_ ?_
  all_goals
    have hq : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) => r.1.1.1.1)
      (encPair encLIn (encPair encWire encWire)) encUnary := by fun_prop
    have hM : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) => r.1.1.1.2)
      (encPair encLIn (encPair encWire encWire)) encCirc := by fun_prop
    have hg : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) => r.1.1.2.1)
      (encPair encLIn (encPair encWire encWire)) (encList encGate) := by fun_prop
    have ht : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) => r.1.1.2.2)
      (encPair encLIn (encPair encWire encWire)) (encList (encList encWire)) := by fun_prop
    have ha : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) => r.2.1)
      (encPair encLIn (encPair encWire encWire)) encWire := by fun_prop
    have hb : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) => r.2.2)
      (encPair encLIn (encPair encWire encWire)) encWire := by fun_prop
    have hla := liftWE_pt' hq ht ha
    have hlb := liftWE_pt' hq ht hb
    have hlen := length_pt' hg
  · exact (ComputableTidilyInPolyTime.listAppend' hg (linGates_add_pt' hq hla hlb)).prod
      (ComputableTidilyInPolyTime.listAppend' ht (sing' (newWires_pt' hq hlen)))
  · exact (ComputableTidilyInPolyTime.listAppend' hg (linGates_sub_pt' hq hla hlb)).prod
      (ComputableTidilyInPolyTime.listAppend' ht (sing' (newWires_pt' hq hlen)))
  · have hP : ComputableTidilyInPolyTime (fun r : (((ℕ × Circuit) × LSt) × RingGate) × (Wire × Wire) =>
        (liftWE r.1.1.1.1 r.1.1.2.2 r.2.1 ++ liftWE r.1.1.1.1 r.1.1.2.2 r.2.2, r.1.1.2.1.length))
        (encPair encLIn (encPair encWire encWire)) encSP :=
      (ComputableTidilyInPolyTime.listAppend' hla hlb).prod hlen
    exact (ComputableTidilyInPolyTime.listAppend' hg (mapGsubO_pt' (Circuit.gates_pt' hM) hP)).prod
      (ComputableTidilyInPolyTime.listAppend' ht (sing' (mapWsubO_pt' (Circuit.outputs_pt' hM) hP)))
def GW (E : ℕ) (w : Wire) : Prop := WB (E * E + E) (2 * E * E) w
theorem GW_int0 (E : ℕ) : GW E (.integer 0) := by simp [GW, WB]
theorem GW_getD (E : ℕ) {l : List Wire} (h : ∀ v ∈ l, GW E v) (j : ℕ) : GW E (l.getD j (.integer 0)) := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; exact GW_int0 E
theorem wire_bounds {w : Wire} {E : ℕ} (h : (encWire w).length ≤ E) :
    2 * (wcode w).2.1 ≤ E ∧ (encIntBin (wcode w).2.2).length ≤ E := by
  rw [len_encWire] at h; omega
theorem liftWE_good {E q : ℕ} {tab : List (List Wire)} {w : Wire} (hq : q ≤ E)
    (hw : (encWire w).length ≤ E) (ht : ∀ l ∈ tab, l.length ≤ 2 * E ∧ ∀ v ∈ l, GW E v) :
    (liftWE q tab w).length ≤ 2 * E ∧ ∀ v ∈ liftWE q tab w, GW E v := by
  have hb := wire_bounds hw
  cases w with
  | input i =>
    simp only [wcode] at hb
    refine ⟨by simp [liftWE, Wire.elim]; omega, ?_⟩
    intro v hv
    simp only [liftWE, Wire.elim, List.mem_map, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    simp only [GW, WB]
    have : i * q ≤ E * E := Nat.mul_le_mul (by omega) hq
    have : i * q + j < i * q + q := by omega
    omega
  | integer z =>
    simp only [wcode] at hb
    refine ⟨by simp [liftWE, Wire.elim]; omega, ?_⟩
    intro v hv
    simp only [liftWE, Wire.elim, List.mem_map, List.mem_range] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    simp only [GW, WB]
    split
    · have : 0 ≤ E * E := Nat.zero_le _
      omega
    · simp
  | gate k =>
    simp only [liftWE, Wire.elim]
    split
    · rename_i hk
      have hk' : k < tab.length := by simpa using hk
      rw [List.getD_eq_getElem _ _ hk']
      exact ht _ (List.getElem_mem hk')
    · refine ⟨by simp [zeroW]; omega, ?_⟩
      intro v hv
      simp only [zeroW, List.mem_map] at hv
      obtain ⟨_, _, rfl⟩ := hv
      exact GW_int0 E
def LInv (E c : ℕ) (s : LSt) : Prop :=
  s.1.length ≤ c * (2 * E) ∧ (∀ g ∈ s.1, ∀ w ∈ gW g, GW E w) ∧ s.2.length ≤ c ∧
    ∀ l ∈ s.2, l.length ≤ 2 * E ∧ ∀ w ∈ l, GW E w
theorem gW_mem_allW {c : Circuit} {g : RingGate} (hg : g ∈ c.gates) {w : Wire} (hw : w ∈ gW g) :
    w ∈ allW c := by
  simp only [allW, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨g, hg, hw⟩
theorem LInv_step {E c : ℕ} {q : ℕ} {M : Circuit} {s : LSt} {g : RingGate}
    (hq : q ≤ E) (hMg : M.gates.length ≤ E) (hMo : M.outputs.length ≤ E)
    (hMw : ∀ w ∈ allW M, (encWire w).length ≤ E) (hgw : ∀ w ∈ gW g, (encWire w).length ≤ E)
    (hc : c + 1 ≤ E) (hs : LInv E c s) : LInv E (c + 1) (liftGP (q, M) s g) := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hlin : ∀ (op : Wire → Wire → RingGate) (a b : Wire),
      (∀ x y, gW (op x y) = [x, y]) → a ∈ gW g → b ∈ gW g →
      LInv E (c + 1) (s.1 ++ linGates q op (liftWE q s.2 a) (liftWE q s.2 b),
        s.2 ++ [newWires q s.1.length]) := by
    intro op a b hop ha hb
    have la := liftWE_good hq (hgw a ha) h4
    have lb := liftWE_good hq (hgw b hb) h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [linGates]; rw [Nat.add_mul]; omega
    · intro g' hg' w hw
      simp only [List.mem_append, linGates, List.mem_map, List.mem_range] at hg'
      rcases hg' with hg' | ⟨j, _, rfl⟩
      · exact h2 g' hg' w hw
      · rw [hop] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact GW_getD E la.2 j
        · exact GW_getD E lb.2 j
    · simp; omega
    · intro l hl
      simp only [List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact h4 l hl
      · refine ⟨by simp [newWires]; omega, ?_⟩
        intro w hw
        simp only [newWires, List.mem_map, List.mem_range] at hw
        obtain ⟨j, hj, rfl⟩ := hw
        simp only [GW, WB]
        have : c * (2 * E) + E ≤ 2 * E * E := by nlinarith
        omega
  cases g with
  | add a b => exact hlin RingGate.add a b (fun _ _ => rfl) (by simp [gW, RingGate.elim]) (by simp [gW, RingGate.elim])
  | sub a b => exact hlin RingGate.sub a b (fun _ _ => rfl) (by simp [gW, RingGate.elim]) (by simp [gW, RingGate.elim])
  | mul a b =>
    have la := liftWE_good hq (hgw a (by simp [gW, RingGate.elim])) h4
    have lb := liftWE_good hq (hgw b (by simp [gW, RingGate.elim])) h4
    have hP : ∀ v ∈ liftWE q s.2 a ++ liftWE q s.2 b, GW E v := by
      intro v hv; rcases List.mem_append.mp hv with hv | hv
      · exact la.2 v hv
      · exact lb.2 v hv
    have hsub : ∀ w ∈ allW M, GW E (wsubO (liftWE q s.2 a ++ liftWE q s.2 b, s.1.length) w) := by
      intro w hw
      have hb := wire_bounds (hMw w hw)
      cases w with
      | input i => exact GW_getD E hP i
      | integer z =>
        simp only [wcode] at hb
        simp only [wsubO, Wire.elim, GW, WB]
        have : 0 ≤ E * E := Nat.zero_le _
        omega
      | gate k =>
        simp only [wcode] at hb
        simp only [wsubO, Wire.elim, GW, WB]
        have : c * (2 * E) ≤ 2 * E * E := by nlinarith
        have : E ≤ E * E + E := by omega
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [liftGP, RingGate.elim, List.length_append, List.length_map]; rw [Nat.add_mul]; omega
    · intro g' hg' w hw
      simp only [liftGP, RingGate.elim, List.mem_append, List.mem_map] at hg'
      rcases hg' with hg' | ⟨g0, hg0, rfl⟩
      · exact h2 g' hg' w hw
      · cases g0 with
        | add x y =>
          simp only [gsubO, RingGate.elim, gW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hsub x (gW_mem_allW hg0 (by simp [gW, RingGate.elim]))
          · exact hsub y (gW_mem_allW hg0 (by simp [gW, RingGate.elim]))
        | sub x y =>
          simp only [gsubO, RingGate.elim, gW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hsub x (gW_mem_allW hg0 (by simp [gW, RingGate.elim]))
          · exact hsub y (gW_mem_allW hg0 (by simp [gW, RingGate.elim]))
        | mul x y =>
          simp only [gsubO, RingGate.elim, gW, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hsub x (gW_mem_allW hg0 (by simp [gW, RingGate.elim]))
          · exact hsub y (gW_mem_allW hg0 (by simp [gW, RingGate.elim]))
    · simp only [liftGP, RingGate.elim, List.length_append, List.length_singleton]; omega
    · intro l hl
      simp only [liftGP, RingGate.elim, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact h4 l hl
      · refine ⟨by simp; omega, ?_⟩
        intro w hw
        simp only [List.mem_map] at hw
        obtain ⟨w0, hw0, rfl⟩ := hw
        exact hsub w0 (by simp [allW, hw0])
theorem len_LSt_le {E : ℕ} {s : LSt} (hs : LInv E E s) : (encLSt s).length ≤ 635 * (E + 1) ^ 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hw : ∀ w, GW E w → (encWire w).length ≤ 17 * (E + 1) ^ 2 := by
    intro w h
    have := len_wire_WB h
    nlinarith
  have hG : ∀ g ∈ s.1, (encGate g).length ≤ 61 * (E + 1) ^ 2 := by
    intro g hg
    rw [len_encGate]
    have hm := h2 g hg
    cases g with
    | add a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp only [gcode]; nlinarith
    | sub a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp only [gcode]; nlinarith
    | mul a b =>
      have := hw a (hm a (by simp [gW, RingGate.elim])); have := hw b (hm b (by simp [gW, RingGate.elim]))
      simp only [gcode]; nlinarith
  have hL : ∀ l ∈ s.2, (encList encWire l).length ≤ 70 * (E + 1) ^ 3 := by
    intro l hl
    have := len_encList_le_mul encWire l _ (fun w hw' => hw w ((h4 l hl).2 w hw'))
    have hl2 := (h4 l hl).1
    have : l.length * (2 * (17 * (E + 1) ^ 2) + 1) ≤ (2 * (E + 1)) * (35 * (E + 1) ^ 2) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    nlinarith
  have hA := len_encList_le_mul encGate s.1 _ hG
  have hB := len_encList_le_mul (encList encWire) s.2 _ hL
  have e : (encLSt s).length = 2 * (encList encGate s.1).length + 1 + (encList (encList encWire) s.2).length := by
    simp only [encPair_apply, List.length_append, length_frame]
  rw [e]
  have hA' : s.1.length * (2 * (61 * (E + 1) ^ 2) + 1) ≤ (2 * (E + 1) ^ 2) * (123 * (E + 1) ^ 2) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have hB' : s.2.length * (2 * (70 * (E + 1) ^ 3) + 1) ≤ (E + 1) * (141 * (E + 1) ^ 3) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  nlinarith
abbrev encLX : ℕ × Circuit × Circuit ↪ List Bool := encPair encUnary (encPair encCirc encCirc)
theorem lx_bounds (x : ℕ × Circuit × Circuit) :
    x.1 ≤ (encLX x).length ∧ (encCirc x.2.1).length ≤ (encLX x).length ∧
      (encCirc x.2.2).length ≤ (encLX x).length := by
  have e : (encLX x).length = 2 * x.1 + 1 + (2 * (encCirc x.2.1).length + 1 + (encCirc x.2.2).length) := by
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega
theorem liftFold_pt : ComputableTidilyInPolyTime
    (fun x : ℕ × Circuit × Circuit => x.2.2.gates.foldl (liftGP (x.1, x.2.1)) ([], [])) encLX encLSt := by
  refine (ComputableTidilyInPolyTime.foldlWith_spec (par := fun x : ℕ × Circuit × Circuit => (x.1, x.2.1))
    (list := fun x => x.2.2.gates) (init := fun _ => (([], []) : LSt)) (step := liftGP)
    (encP := encQM) (encL := encList encGate) (encA := encGate) (encB := encLSt)
    (by fun_prop) (by fun_prop) (ComputableTidilyInPolyTime.const _) liftGP_pt
    (fun x consumed s => LInv (encLX x).length consumed.length s)
    (fun _ => by simp [LInv]) ?_
    (size := fun x => 635 * ((encLX x).length + 1) ^ 4)
    (PolyBounded.of_forall_le 635 4 (fun _ => le_refl _)) ?_).1
  · intro x consumed s value hpre hs
    obtain ⟨hq, hM, hF⟩ := lx_bounds x
    have hmem : value ∈ x.2.2.gates := hpre.subset (by simp)
    have hc : consumed.length + 1 ≤ (encLX x).length := by
      have := hpre.length_le
      have := gates_length_le x.2.2
      simp at *; omega
    simpa using LInv_step hq ((gates_length_le _).trans hM) ((outputs_length_le _).trans hM)
      (fun w hw => (len_wire_le_circ hw).trans hM)
      (fun w hw => (len_wire_le_circ (gW_mem_allW hmem hw)).trans hF) hc hs
  · intro x consumed s hpre hs
    have hc : consumed.length ≤ (encLX x).length := by
      have := hpre.length_le
      have := gates_length_le x.2.2
      have := (lx_bounds x).2.2
      omega
    obtain ⟨h1, h2, h3, h4⟩ := hs
    exact len_LSt_le ⟨h1.trans (Nat.mul_le_mul_right _ hc), h2, h3.trans hc, h4⟩
theorem flatLift_pt : ComputableTidilyInPolyTime (fun x : ℕ × Circuit × Circuit => flatLift x.1 x.2.1 x.2.2)
    encLX encCirc := by
  have e : (fun x : ℕ × Circuit × Circuit => flatLift x.1 x.2.1 x.2.2) = fun x =>
      Circuit.mk (x.2.2.gates.foldl (liftGP (x.1, x.2.1)) ([], [])).1
        (x.2.2.outputs.flatMap (liftWE x.1 (x.2.2.gates.foldl (liftGP (x.1, x.2.1)) ([], [])).2)) := by
    funext x; exact flatLift_eq _ _ _
  rw [e]
  have h := liftFold_pt
  refine Circuit.mk_pt' (by fun_prop) ?_
  refine ComputableTidilyInPolyTime.flatMapWithInput (by fun_prop) ?_
  have hq : ComputableTidilyInPolyTime (fun p : (ℕ × Circuit × Circuit) × Wire => p.1.1)
    (encPair encLX encWire) encUnary := by fun_prop
  have ht : ComputableTidilyInPolyTime
    (fun p : (ℕ × Circuit × Circuit) × Wire => (p.1.2.2.gates.foldl (liftGP (p.1.1, p.1.2.1)) ([], [])).2)
    (encPair encLX encWire) (encList (encList encWire)) :=
    ComputableTidilyInPolyTime.snd' (h.comp (ComputableTidilyInPolyTime.fst _ _))
  exact liftWE_pt' hq ht (ComputableTidilyInPolyTime.snd _ _)
theorem flatLift_pt' {γ : Type} {encIn : γ ↪ List Bool} {q : γ → ℕ} {M F : γ → Circuit}
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hM : ComputableTidilyInPolyTime M encIn encCirc)
    (hF : ComputableTidilyInPolyTime F encIn encCirc) :
    ComputableTidilyInPolyTime (fun x => flatLift (q x) (M x) (F x)) encIn encCirc := by
  have h := flatLift_pt.comp (hq.prod (hM.prod hF))
  exact h
theorem mTruncatedLift_pt' {γ : Type} {encIn : γ ↪ List Bool} {q : γ → ℕ} {p : γ → List Instr}
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hp : ComputableTidilyInPolyTime p encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mTruncatedLift (q x) (p x)) encIn encProg := by
  have e : (fun x => mTruncatedLift (q x) (p x)) = fun x =>
      [Instr.flat (flatLift (q x) (flatten (mFastMultiplier (q x))) (flatten (p x)))] := rfl
  rw [e]
  exact sing (Instr.flat_pt' (flatLift_pt' hq (flatten_pt' (mFastMultiplier_pt' hq)) (flatten_pt' hp)))
theorem mTruncatedLift_pt : ComputableTidilyInPolyTime (fun x : ℕ × List Instr => mTruncatedLift x.1 x.2)
    (encPair encUnary encProg) encProg :=
  mTruncatedLift_pt' (ComputableTidilyInPolyTime.fst _ _) (ComputableTidilyInPolyTime.snd _ _)
theorem mFlattenBlockCircuit_pt :
    ComputableTidilyInPolyTime
      (fun x : (ℕ × ℕ × ℕ) × List Instr => mFlattenBlockCircuit x.1.1 x.1.2.1 x.1.2.2 x.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encProg) encProg := by
  have e : (fun x : (ℕ × ℕ × ℕ) × List Instr => mFlattenBlockCircuit x.1.1 x.1.2.1 x.1.2.2 x.2) = fun x =>
      pcomp [Instr.wire (List.range (x.1.1 + x.1.2.1 * x.1.2.2))]
        (pcomp x.2 [Instr.wire (List.range (x.1.2.1 * x.1.2.2))]) := rfl
  rw [e]
  have h1 := mdWireRange_pt (encIn := encPair (encPair encUnary (encPair encUnary encUnary)) encProg)
    (n := fun x => x.1.1 + x.1.2.1 * x.1.2.2) (by fun_prop)
  have h2 := mdWireRange_pt (encIn := encPair (encPair encUnary (encPair encUnary encUnary)) encProg)
    (n := fun x => x.1.2.1 * x.1.2.2) (by fun_prop)
  exact pcomp_pt' h1 (pcomp_pt' (ComputableTidilyInPolyTime.snd _ _) h2)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem natIte_pt {c : γ → Bool} {a b : γ → ℕ} (hc : ComputableTidilyInPolyTime c encIn encBool)
    (ha : ComputableTidilyInPolyTime a encIn encUnary) (hb : ComputableTidilyInPolyTime b encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => if c x then a x else b x) encIn encUnary :=
  ComputableTidilyInPolyTime.cond hc ha hb
theorem mPreparedHankelProduct_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPreparedHankelProduct (n x)) encIn encProg := by
  have e : (fun x => mPreparedHankelProduct (n x)) = fun x =>
      pcomp [Instr.wire ((List.range (2 * n x)).map fun k =>
        if decide (k < n x) then k else n x + (n x - 1 - (k - n x)))] (mFastMultiplier (n x)) := by
    funext x; simp [mPreparedHankelProduct]
  rw [e]
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  refine pcomp_pt' (wireTab_pt (by fun_prop) ?_) (mFastMultiplier_pt' hn)
  exact natIte_pt (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) hn')
    (ComputableTidilyInPolyTime.snd _ _) (by fun_prop)
theorem mHankelProductCircuit_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mHankelProductCircuit (n x)) encIn encProg := by
  have e : (fun x => mHankelProductCircuit (n x)) = fun x =>
      pcomp (ppair (pcomp [Instr.wire (List.range (n x))] (pcomp (mMonicPrepare (n x))
          [Instr.wire ((List.range (n x)).map fun i => n x + i)]))
        [Instr.wire ((List.range (n x)).map fun i => n x + i)]) (mPreparedHankelProduct (n x)) := rfl
  rw [e]
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1 + p.2) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hw := wireTab_pt (f := fun x i => n x + i) hn hn'
  exact pcomp_pt' (ppair_pt' (pcomp_pt' (mdWireRange_pt hn) (pcomp_pt' (mMonicPrepare_pt' hn) hw)) hw)
    (mPreparedHankelProduct_pt' hn)
end
def thiF (n L k : ℕ) : ℕ :=
  if decide (k / L < n) then (if decide (k % L = 0) then k / L else n + n * L)
  else n + ((k / L - n) * L + k % L)
theorem mTruncatedHankelCircuit_pt :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ => mTruncatedHankelCircuit x.1 x.2)
      (encPair encUnary encUnary) encProg := by
  have e : (fun x : ℕ × ℕ => mTruncatedHankelCircuit x.1 x.2) = fun x =>
      pcomp (mPartialWire (x.1 + x.1 * x.2) ((List.range ((x.1 + x.1) * x.2)).map (thiF x.1 x.2)))
        (mTruncatedLift x.2 (mHankelProductCircuit x.1)) := by
    funext x
    simp only [mTruncatedHankelCircuit, mTruncatedHankelInput, thiTable]
    congr 3
    funext k; simp [thiF]
  rw [e]
  have hn : ComputableTidilyInPolyTime (fun x : ℕ × ℕ => x.1) (encPair encUnary encUnary) encUnary :=
    ComputableTidilyInPolyTime.fst _ _
  have hL : ComputableTidilyInPolyTime (fun x : ℕ × ℕ => x.2) (encPair encUnary encUnary) encUnary :=
    ComputableTidilyInPolyTime.snd _ _
  refine pcomp_pt' (mPartialWire_pt' (by fun_prop) (tab_pt (by fun_prop) ?_))
    (mTruncatedLift_pt' hL (mHankelProductCircuit_pt' hn))
  unfold thiF
  have hk : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) (encPair (encPair encUnary encUnary) encUnary)
    encUnary := ComputableTidilyInPolyTime.snd _ _
  have hn1 : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
    (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  have hL1 : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
    (encPair (encPair encUnary encUnary) encUnary) encUnary := by fun_prop
  refine natIte_pt (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) hn1)
    (natIte_pt (decEq_pt (by fun_prop) (ComputableTidilyInPolyTime.const 0)) (by fun_prop) (by fun_prop))
    (by fun_prop)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem mRestrict_pt' {cP n q h : γ → ℕ} (hcP : ComputableTidilyInPolyTime cP encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mRestrict (cP x) (n x) (q x) (h x)) encIn encProg := by
  unfold mRestrict
  have hcP' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cP p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hh' : ComputableTidilyInPolyTime (fun p : γ × ℕ => h p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  refine wireTab_pt (f := fun x k => if k < cP x then k else cP x + (k - cP x) / h x * q x + (k - cP x) % h x)
    (by fun_prop) ?_
  exact ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) hcP')
    (ComputableTidilyInPolyTime.snd _ _) (by fun_prop)
theorem mPad_pt' {cP n h q : γ → ℕ} (hcP : ComputableTidilyInPolyTime cP encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hh : ComputableTidilyInPolyTime h encIn encUnary)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPad (cP x) (n x) (h x) (q x)) encIn encProg := by
  have hcP' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cP p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hh' : ComputableTidilyInPolyTime (fun p : γ × ℕ => h p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hf : ComputableTidilyInPolyTime (fun p : (γ × ℕ) × ℕ => cP p.1.1 + (p.1.2 * h p.1.1 + p.2))
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hw := wireTab_pt (f := fun p j => cP p.1 + (p.2 * h p.1 + j)) hh' hf
  have hi : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      pcomp [Instr.wire ((List.range (h p.1)).map fun j => cP p.1 + (p.2 * h p.1 + j))]
        (mResize (h p.1) (q p.1))) (encPair encIn encUnary) encProg :=
    pcomp_pt' hw (mResize_pt' hh' hq')
  have hb := pbundleR_pt (f := fun x i =>
      pcomp [Instr.wire ((List.range (h x)).map fun j => cP x + (i * h x + j))] (mResize (h x) (q x))) hn hi
  have hr := mdWireRange_pt (n := fun x => n x * q x) (by fun_prop)
  have e : (fun x => mPad (cP x) (n x) (h x) (q x)) = fun x =>
      ppair [Instr.wire (List.range (cP x))]
        (pcomp (pbundle ((List.range (n x)).map fun i =>
          pcomp [Instr.wire ((List.range (h x)).map fun j => cP x + (i * h x + j))] (mResize (h x) (q x))))
          [Instr.wire (List.range (n x * q x))]) := rfl
  rw [e]
  exact ppair_pt' (mdWireRange_pt hcP) (pcomp_pt' hb hr)
theorem mJoin_pt' {n q h : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mJoin (n x) (q x) (h x)) encIn encProg := by
  unfold mJoin
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hh' : ComputableTidilyInPolyTime (fun p : γ × ℕ => h p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  refine wireTab_pt (f := fun x k => if k % q x < h x then k / q x * h x + k % q x
    else n x * h x + (k / q x * (q x - h x) + (k % q x - h x))) (by fun_prop) ?_
  exact ComputableTidilyInPolyTime.ite_decide
    (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) hh') (by fun_prop) (by fun_prop)
theorem mResidualHigh_pt' {n q h : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hh : ComputableTidilyInPolyTime h encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mResidualHigh (n x) (q x) (h x)) encIn encProg := by
  unfold mResidualHigh
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hh' : ComputableTidilyInPolyTime (fun p : γ × ℕ => h p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have ha : ComputableTidilyInPolyTime (fun p : γ × ℕ => p.2 / (q p.1 - h p.1) * q p.1 +
      (h p.1 + p.2 % (q p.1 - h p.1))) (encPair encIn encUnary) encUnary := by fun_prop
  have hb' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1 * q p.1 + (p.2 / (q p.1 - h p.1) * q p.1 +
      (h p.1 + p.2 % (q p.1 - h p.1)))) (encPair encIn encUnary) encUnary := by fun_prop
  have hb := pbundleR_pt (f := fun x k =>
      mSum [Instr.wire [k / (q x - h x) * q x + (h x + k % (q x - h x))]]
        (mNegative [Instr.wire [n x * q x + (k / (q x - h x) * q x + (h x + k % (q x - h x)))]]))
    (n := fun x => n x * (q x - h x)) (by fun_prop) (mSum_pt' (mdWire1_pt ha) (mNegative_pt' (mdWire1_pt hb')))
  have hr := mdWireRange_pt (n := fun x => n x * (q x - h x)) (by fun_prop)
  exact pcomp_pt' hb hr
theorem mStep_pt' {cP n q h : γ → ℕ} {low high act : γ → List Instr}
    (hcP : ComputableTidilyInPolyTime cP encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (hh : ComputableTidilyInPolyTime h encIn encUnary)
    (hlow : ComputableTidilyInPolyTime low encIn encProg)
    (hhigh : ComputableTidilyInPolyTime high encIn encProg)
    (hact : ComputableTidilyInPolyTime act encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mStep (cP x) (n x) (q x) (h x) (low x) (high x) (act x))
      encIn encProg := by
  unfold mStep
  have hcP' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cP p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hh' : ComputableTidilyInPolyTime (fun p : γ × ℕ => h p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have t1 := wireTab_pt (f := fun x k => if k < cP x then k else k + n x * q x)
    (n := fun x => cP x + n x * h x) (by fun_prop)
    (ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) hcP')
      (ComputableTidilyInPolyTime.snd _ _) (by fun_prop))
  have t2 := wireTab_pt (f := fun x k => cP x + n x * q x + k) (n := fun x => n x * h x) (by fun_prop)
    (by fun_prop)
  have t3 := wireTab_pt (f := fun x k => if k < n x * q x then cP x + k
      else cP x + n x * q x + n x * h x + (k - n x * q x))
    (n := fun x => n x * q x + n x * q x) (by fun_prop)
    (ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) (by fun_prop))
      (by fun_prop) (by fun_prop))
  have r1 := mdWireRange_pt (n := fun x => cP x + n x * q x) (by fun_prop)
  have r2 := mdWireRange_pt (n := fun x => cP x + n x * q x + n x * h x) (by fun_prop)
  have r3 := mdWireRange_pt hcP
  exact pcomp_pt' (ppair_pt' r1 (pcomp_pt' (mRestrict_pt' hcP hn hq hh) hlow))
    (pcomp_pt' (ppair_pt' r2 (pcomp_pt' t1 (pcomp_pt' (mPad_pt' hcP hn hh hq) hact)))
      (pcomp_pt' (ppair_pt' t2 (pcomp_pt' (ppair_pt' r3 (pcomp_pt' t3 (mResidualHigh_pt' hn hq hh)))
        hhigh)) (mJoin_pt' hn hq hh)))
end
section
variable (cP n : ℕ) (base : List Instr) (action : ℕ → List Instr)
theorem mSolve_zero : mSolve cP n base action 0 = [Instr.const 0 0] := by rw [mSolve]; simp
theorem mSolve_one : mSolve cP n base action 1 = base := by rw [mSolve]; simp
theorem mSolve_ge2 {v : ℕ} (hv : 2 ≤ v) : mSolve cP n base action v =
    mStep cP n v (v / 2) (mSolve cP n base action (v / 2)) (mSolve cP n base action (v - v / 2))
      (action v) := by
  rw [mSolve, if_neg (by omega), if_neg (by omega)]
end
def upPick (m u : ℕ) (A B : List Instr) : List Instr := if u = m / 2 then A else B
def upS (cP n : ℕ) (base act : List Instr) (m v : ℕ) (A B : List Instr) : List Instr :=
  if v = 0 then [Instr.const 0 0] else if v = 1 then base
  else mStep cP n v (v / 2) (upPick m (v / 2) A B) (upPick m (v - v / 2) A B) act
theorem upS_eq (cP n : ℕ) (base : List Instr) (action : ℕ → List Instr) (m v : ℕ)
    (hv : v = m ∨ v = m + 1) (A B : List Instr) (hA : A = mSolve cP n base action (m / 2))
    (hB : B = mSolve cP n base action (m / 2 + 1)) :
    upS cP n base (action v) m v A B = mSolve cP n base action v := by
  have hp : ∀ u, (u = m / 2 ∨ u = m / 2 + 1) → upPick m u A B = mSolve cP n base action u := by
    intro u hu
    unfold upPick
    split
    · rename_i h; rw [hA, h]
    · rename_i h; rw [hB]; congr 1; omega
  unfold upS
  split
  · rename_i h; subst h; rw [mSolve_zero]
  · split
    · rename_i _ h; subst h; rw [mSolve_one]
    · rename_i h0 h1
      rw [mSolve_ge2 _ _ _ _ (by omega), hp (v / 2) (by omega), hp (v - v / 2) (by omega)]
theorem mStep_sz (cP n q h : ℕ) (low high act : List Instr) :
    sz (mStep cP n q h low high act) = sz (mStep cP n q h [] [] []) + sz low + sz high + sz act := by
  simp only [mStep, pcomp, ppair, sz_append, List.append_nil]
  omega
theorem mSolve_sz (cP n : ℕ) (base : List Instr) (action : ℕ → List Instr) (G V : ℕ)
    (h0 : sz [Instr.const 0 0] ≤ G) (h1 : sz base ≤ G)
    (hs : ∀ v, v ≤ V → sz (mStep cP n v (v / 2) [] [] []) + sz (action v) ≤ G) :
    ∀ v, v ≤ V → sz (mSolve cP n base action v) ≤ (2 * v + 1) * G := by
  have key : ∀ v, v ≤ V → (v = 0 → sz (mSolve cP n base action v) ≤ G) ∧
      (1 ≤ v → sz (mSolve cP n base action v) + G ≤ 2 * v * G) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      constructor
      · intro h; subst h; rw [mSolve_zero]; exact h0
      · intro h1v
        rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
        · rw [mSolve_one]; omega
        · rw [mSolve_ge2 _ _ _ _ h2, mStep_sz]
          have ha := (ih (v / 2) (by omega) (by omega)).2 (by omega)
          have hb := (ih (v - v / 2) (by omega) (by omega)).2 (by omega)
          have hsv := hs v hv
          have e : 2 * (v / 2) * G + 2 * (v - v / 2) * G = 2 * v * G := by
            rw [← Nat.add_mul, ← Nat.mul_add, Nat.add_sub_cancel' (Nat.div_le_self _ _)]
          have : sz (mStep cP n v (v / 2) [] [] []) ≤ G := by omega
          linarith
  intro v hv
  rcases Nat.eq_zero_or_pos v with h | h
  · have := (key v hv).1 h; subst h; simpa using this
  · have := (key v hv).2 h
    have e : (2 * v + 1) * G = 2 * v * G + G := by ring
    rw [e]; omega
def lvl (q i : ℕ) : ℕ := q / cpowN 2 (q - 1 - i) (q + 1)
theorem div_cpowN (q d : ℕ) : q / cpowN 2 d (q + 1) = q / 2 ^ d := by
  unfold cpowN
  rcases le_total (2 ^ d) (q + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
theorem prefix_last {α : Type} {l c : List α} {a : α} (d : α) (h : c ++ [a] <+: l) :
    l.getD c.length d = a ∧ c.length < l.length := by
  obtain ⟨t, rfl⟩ := h
  constructor
  · simp
  · simp
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem upPick_pt' {m u : γ → ℕ} {A B : γ → List Instr}
    (hm : ComputableTidilyInPolyTime m encIn encUnary) (hu : ComputableTidilyInPolyTime u encIn encUnary)
    (hA : ComputableTidilyInPolyTime A encIn encProg) (hB : ComputableTidilyInPolyTime B encIn encProg) :
    ComputableTidilyInPolyTime (fun x => upPick (m x) (u x) (A x) (B x)) encIn encProg := by
  unfold upPick
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt hu (by fun_prop)) hA hB
theorem upS_pt' {cP n m v : γ → ℕ} {base act A B : γ → List Instr}
    (hcP : ComputableTidilyInPolyTime cP encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary) (hv : ComputableTidilyInPolyTime v encIn encUnary)
    (hbase : ComputableTidilyInPolyTime base encIn encProg) (hact : ComputableTidilyInPolyTime act encIn encProg)
    (hA : ComputableTidilyInPolyTime A encIn encProg) (hB : ComputableTidilyInPolyTime B encIn encProg) :
    ComputableTidilyInPolyTime (fun x => upS (cP x) (n x) (base x) (act x) (m x) (v x) (A x) (B x))
      encIn encProg := by
  unfold upS
  have hv2 : ComputableTidilyInPolyTime (fun x => v x / 2) encIn encUnary := by fun_prop
  have hv3 : ComputableTidilyInPolyTime (fun x => v x - v x / 2) encIn encUnary := by fun_prop
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt hv (ComputableTidilyInPolyTime.const 0))
    (ComputableTidilyInPolyTime.const _)
    (ComputableTidilyInPolyTime.ite_decide (decEq_pt hv (ComputableTidilyInPolyTime.const 1)) hbase
      (mStep_pt' hcP hn hv hv2 (upPick_pt' hm hv2 hA hB) (upPick_pt' hm hv3 hA hB) hact))
theorem mSolve_pt' {cP n q : γ → ℕ} {base : γ → List Instr} {action : γ → ℕ → List Instr}
    (hcP : ComputableTidilyInPolyTime cP encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hbase : ComputableTidilyInPolyTime base encIn encProg)
    (haction : ComputableTidilyInPolyTime (fun p : γ × ℕ => action p.1 p.2) (encPair encIn encUnary) encProg)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mSolve (cP x) (n x) (base x) (action x) (q x)) encIn encProg := by
  have hF : ComputableTidilyInPolyTime (fun p : γ × ℕ => mStep (cP p.1) (n p.1) p.2 (p.2 / 2)
      [Instr.const 0 0] (base p.1) (action p.1 p.2)) (encPair encIn encUnary) encProg :=
    mStep_pt' (by fun_prop) (by fun_prop) (ComputableTidilyInPolyTime.snd _ _) (by fun_prop)
      (ComputableTidilyInPolyTime.const _) (hbase.comp (ComputableTidilyInPolyTime.fst _ _)) haction
  obtain ⟨c, d, hcd⟩ := hF.polyBounded_length.exists_le
  set G : γ → ℕ := fun x => c * (2 * (encIn x).length + q x + 3) ^ d with hGdef
  have hqpb : PolyBounded (fun x => (encIn x).length) q :=
    hq.polyBounded_length.mono (fun x => by simp [encUnary_apply])
  have hGpb : PolyBounded (fun x => (encIn x).length) G :=
    (PolyBounded.const c).mul (((((PolyBounded.const 2).mul PolyBounded.self).add hqpb).add
      (PolyBounded.const 3)).pow d)
  have hGx : ∀ x v, v ≤ q x + 1 → sz (mStep (cP x) (n x) v (v / 2) [Instr.const 0 0] (base x) (action x v))
      ≤ G x := by
    intro x v hv
    refine (hcd (x, v)).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ d))
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
    omega
  have hsz : ∀ x v, v ≤ q x + 1 → sz (mSolve (cP x) (n x) (base x) (action x) v) ≤ (2 * v + 1) * G x := by
    intro x
    refine mSolve_sz _ _ _ _ _ _ ?_ ?_ ?_
    · have := hGx x 0 (by omega); rw [mStep_sz] at this; omega
    · have := hGx x 0 (by omega); rw [mStep_sz] at this; omega
    · intro v hv; have := hGx x v hv; rw [mStep_sz] at this; omega
  let step : γ → List Instr × List Instr → ℕ → List Instr × List Instr := fun x s m =>
    (upS (cP x) (n x) (base x) (action x m) m m s.1 s.2,
      upS (cP x) (n x) (base x) (action x (m + 1)) m (m + 1) s.1 s.2)
  have hstep : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => step p.1.1 p.1.2 p.2)
      (encPair (encPair encIn (encPair encProg encProg)) encUnary) (encPair encProg encProg) := by
    have hx : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => p.1.1)
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encIn := by fun_prop
    have hm : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => p.2)
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encUnary :=
      ComputableTidilyInPolyTime.snd _ _
    have hA : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => p.1.2.1)
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encProg := by fun_prop
    have hB : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => p.1.2.2)
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encProg := by fun_prop
    have hm1 : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => p.2 + 1)
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encUnary := by fun_prop
    have ha0 : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => action p.1.1 p.2)
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encProg := by
      have h := haction.comp (hx.prod hm); exact h
    have ha1 : ComputableTidilyInPolyTime (fun p : (γ × (List Instr × List Instr)) × ℕ => action p.1.1 (p.2 + 1))
        (encPair (encPair encIn (encPair encProg encProg)) encUnary) encProg := by
      have h := haction.comp (hx.prod hm1); exact h
    exact (upS_pt' (hcP.comp hx) (hn.comp hx) hm hm (hbase.comp hx) ha0 hA hB).prod
      (upS_pt' (hcP.comp hx) (hn.comp hx) hm hm1 (hbase.comp hx) ha1 hA hB)
  have hlist : ComputableTidilyInPolyTime (fun x => (List.range (q x)).map (lvl (q x))) encIn
      (encList encUnary) := by
    refine ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hq) ?_
    have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
      fun_prop
    unfold lvl
    fun_prop
  have hf := ComputableTidilyInPolyTime.foldlWith_spec (par := fun x => x)
    (list := fun x => (List.range (q x)).map (lvl (q x)))
    (init := fun x => ([Instr.const 0 0], base x)) (step := step) (encP := encIn)
    (encB := encPair encProg encProg) ComputableTidilyInPolyTime.id' hlist
    ((ComputableTidilyInPolyTime.const _).prod hbase) hstep
    (fun x consumed s => consumed.length ≤ q x ∧
      s = (mSolve (cP x) (n x) (base x) (action x) (q x / 2 ^ (q x - consumed.length)),
        mSolve (cP x) (n x) (base x) (action x) (q x / 2 ^ (q x - consumed.length) + 1)))
    (fun x => by
      refine ⟨by simp, ?_⟩
      simp only [List.length_nil, Nat.sub_zero, Nat.div_eq_of_lt (Nat.lt_two_pow_self), zero_add]
      rw [mSolve_zero, mSolve_one])
    ?_ (size := fun x => (6 * q x + 5) * G x + 1)
    ((((PolyBounded.const 6).mul hqpb).add (PolyBounded.const 5)).mul hGpb |>.add (PolyBounded.const 1)) ?_
  · have e : (fun x => mSolve (cP x) (n x) (base x) (action x) (q x)) = fun x =>
        ((List.range (q x)).map (lvl (q x))).foldl (step x) ([Instr.const 0 0], base x) |>.1 := by
      funext x
      obtain ⟨_, h2⟩ := hf.2 x
      rw [h2]
      simp
    rw [e]
    exact ComputableTidilyInPolyTime.fst' hf.1
  · intro x consumed s value hpre ⟨hc, hs⟩
    obtain ⟨hv, hlt⟩ := prefix_last 0 hpre
    simp only [List.length_map, List.length_range] at hlt
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range] at hv
    have hv' : value = q x / 2 ^ (q x - 1 - consumed.length) := by rw [← hv, lvl, div_cpowN]
    have hhalf : value / 2 = q x / 2 ^ (q x - consumed.length) := by
      rw [hv', Nat.div_div_eq_div_mul, ← pow_succ]
      congr 2; omega
    refine ⟨by simp; omega, ?_⟩
    have hlen : q x - (consumed ++ [value]).length = q x - 1 - consumed.length := by simp; omega
    rw [hlen, ← hv']
    rw [hs]
    show (upS _ _ _ _ value value _ _, upS _ _ _ _ value (value + 1) _ _) = _
    rw [upS_eq _ _ _ _ value value (Or.inl rfl) _ _ (by rw [hhalf]) (by rw [hhalf]),
      upS_eq _ _ _ _ value (value + 1) (Or.inr rfl) _ _ (by rw [hhalf]) (by rw [hhalf])]
  · intro x consumed s hpre ⟨hc, hs⟩
    rw [hs]
    set v := q x / 2 ^ (q x - consumed.length)
    have hvq : v ≤ q x := Nat.div_le_self _ _
    have h1 := hsz x v (by omega)
    have h2 := hsz x (v + 1) (by omega)
    simp only [encPair_apply, List.length_append, length_frame]
    have e1 : (2 * v + 1) * G x ≤ (2 * q x + 1) * G x := Nat.mul_le_mul_right _ (by omega)
    have e2 : (2 * (v + 1) + 1) * G x ≤ (2 * q x + 3) * G x := Nat.mul_le_mul_right _ (by omega)
    have e3 : (6 * q x + 5) * G x = 2 * ((2 * q x + 1) * G x) + (2 * q x + 3) * G x := by ring
    show 2 * sz _ + 1 + sz _ ≤ (6 * q x + 5) * G x + 1
    omega
end
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
section
variable {γ : Type} {encIn : γ ↪ List Bool}
abbrev PtF (f : γ → ℕ → ℕ) (encIn : γ ↪ List Bool) : Prop :=
  ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair encIn encUnary) encUnary
theorem ptF_app {f : γ → ℕ → ℕ} (hf : PtF f encIn) {δ : Type} {encD : δ ↪ List Bool} {x : δ → γ} {k : δ → ℕ}
    (hx : ComputableTidilyInPolyTime x encD encIn) (hk : ComputableTidilyInPolyTime k encD encUnary) :
    ComputableTidilyInPolyTime (fun y => f (x y) (k y)) encD encUnary := by
  have h := hf.comp (hx.prod hk); exact h
theorem mScatter_pt' {cI cO : γ → ℕ} {f : γ → ℕ → ℕ}
    (hI : ComputableTidilyInPolyTime cI encIn encUnary) (hO : ComputableTidilyInPolyTime cO encIn encUnary)
    (hf : PtF f encIn) :
    ComputableTidilyInPolyTime (fun x => mScatter (cI x) (cO x) (f x)) encIn encProg := by
  have e : (fun x => mScatter (cI x) (cO x) (f x)) = fun x =>
      [Instr.flat (flatten (pcomp (pbundle ((List.range (cO x)).map fun o =>
        mSumList (((List.range (cI x)).filter fun k => decide (f x k = o)).map fun k => [Instr.wire [k]])))
        [Instr.wire ((List.range (cO x)).map fun o => o)]))] := rfl
  rw [e]
  have hI' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cI p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hfil : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      (List.range (cI p.1)).filter fun k => decide (f p.1 k = p.2)) (encPair encIn encUnary)
      (encList encUnary) := by
    refine ComputableTidilyInPolyTime.filterWithInput (ComputableTidilyInPolyTime.range.comp hI') ?_
    have hx : ComputableTidilyInPolyTime (fun r : (γ × ℕ) × ℕ => r.1.1)
      (encPair (encPair encIn encUnary) encUnary) encIn := by fun_prop
    exact decEq_pt (ptF_app hf hx (ComputableTidilyInPolyTime.snd _ _)) (by fun_prop)
  have hmap : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      ((List.range (cI p.1)).filter fun k => decide (f p.1 k = p.2)).map fun k => [Instr.wire [k]])
      (encPair encIn encUnary) (encList encProg) :=
    ComputableTidilyInPolyTime.mapWithInput hfil (mdWire1_pt (ComputableTidilyInPolyTime.snd _ _))
  have hb := pbundleR_pt (f := fun x o =>
      mSumList (((List.range (cI x)).filter fun k => decide (f x k = o)).map fun k => [Instr.wire [k]]))
    hO (mSumList_pt' hmap)
  have hw := wireTab_pt (f := fun _ o => o) hO (ComputableTidilyInPolyTime.snd _ _)
  exact sing (Instr.flat_pt' (flatten_pt' (pcomp_pt' hb hw)))
theorem mScatteredPairCircuit_pt' {cΓ cB W : γ → ℕ} {f g : γ → ℕ → ℕ}
    (hΓ : ComputableTidilyInPolyTime cΓ encIn encUnary) (hB : ComputableTidilyInPolyTime cB encIn encUnary)
    (hW : ComputableTidilyInPolyTime W encIn encUnary) (hf : PtF f encIn) (hg : PtF g encIn) :
    ComputableTidilyInPolyTime (fun x => mScatteredPairCircuit (cΓ x) (cB x) (W x) (f x) (g x))
      encIn encProg := by
  have e : (fun x => mScatteredPairCircuit (cΓ x) (cB x) (W x) (f x) (g x)) = fun x =>
      pcomp (ppair (pcomp [Instr.wire (List.range (cΓ x))] (mScatter (cΓ x) (W x) (f x)))
        (pcomp [Instr.wire ((List.range (cB x)).map fun i => cΓ x + i)] (mScatter (cB x) (W x) (g x))))
        (pcomp (pbundle ((List.range (2 * W x)).map fun k => [Instr.wire [k]]))
          [Instr.wire (List.range (2 * W x))]) := rfl
  rw [e]
  have hΓ' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cΓ p.1 + p.2) (encPair encIn encUnary) encUnary := by
    fun_prop
  have h2W : ComputableTidilyInPolyTime (fun x => 2 * W x) encIn encUnary := by fun_prop
  have hb := pbundleR_pt (f := fun _ k => [Instr.wire [k]]) h2W (mdWire1_pt (ComputableTidilyInPolyTime.snd _ _))
  exact pcomp_pt' (ppair_pt' (pcomp_pt' (mdWireRange_pt hΓ) (mScatter_pt' hΓ hW hf))
    (pcomp_pt' (wireTab_pt (f := fun x i => cΓ x + i) hB hΓ') (mScatter_pt' hB hW hg)))
    (pcomp_pt' hb (mdWireRange_pt h2W))
theorem mMomentProductCircuit_pt' {cΓ cB W : γ → ℕ} {f g : γ → ℕ → ℕ}
    (hΓ : ComputableTidilyInPolyTime cΓ encIn encUnary) (hB : ComputableTidilyInPolyTime cB encIn encUnary)
    (hW : ComputableTidilyInPolyTime W encIn encUnary) (hf : PtF f encIn) (hg : PtF g encIn) :
    ComputableTidilyInPolyTime (fun x => mMomentProductCircuit (cΓ x) (cB x) (W x) (f x) (g x))
      encIn encProg :=
  pcomp_pt' (mScatteredPairCircuit_pt' hΓ hB hW hf hg) (mFastFullMultiplier_pt' hW)
theorem mMomentLiftCircuit_pt' {cΓ cB cA q W : γ → ℕ} {f g s : γ → ℕ → ℕ}
    (hΓ : ComputableTidilyInPolyTime cΓ encIn encUnary) (hB : ComputableTidilyInPolyTime cB encIn encUnary)
    (hA : ComputableTidilyInPolyTime cA encIn encUnary) (hq : ComputableTidilyInPolyTime q encIn encUnary)
    (hW : ComputableTidilyInPolyTime W encIn encUnary) (hf : PtF f encIn) (hg : PtF g encIn)
    (hs : PtF s encIn) :
    ComputableTidilyInPolyTime (fun x => mMomentLiftCircuit (cΓ x) (cB x) (cA x) (q x) (W x) (f x) (g x) (s x))
      encIn encProg := by
  have e : (fun x => mMomentLiftCircuit (cΓ x) (cB x) (cA x) (q x) (W x) (f x) (g x) (s x)) = fun x =>
      pcomp (mTruncatedLift (q x) (mMomentProductCircuit (cΓ x) (cB x) (W x) (f x) (g x)))
        [Instr.wire ((List.range (cA x * q x)).map fun k => s x (k / q x) * q x + k % q x)] := rfl
  rw [e]
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hsk : ComputableTidilyInPolyTime (fun p : γ × ℕ => s p.1 (p.2 / q p.1))
      (encPair encIn encUnary) encUnary :=
    ptF_app hs (ComputableTidilyInPolyTime.fst _ _) (by fun_prop)
  have ht : ComputableTidilyInPolyTime (fun p : γ × ℕ => s p.1 (p.2 / q p.1) * q p.1 + p.2 % q p.1)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact pcomp_pt' (mTruncatedLift_pt' hq (mMomentProductCircuit_pt' hΓ hB hW hf hg))
    (wireTab_pt (f := fun x k => s x (k / q x) * q x + k % q x) (by fun_prop) ht)
theorem mMomentInputs_pt' {cP cΓ cB L q : γ → ℕ} {sd : γ → ℕ → ℕ}
    (hP : ComputableTidilyInPolyTime cP encIn encUnary) (hΓ : ComputableTidilyInPolyTime cΓ encIn encUnary)
    (hB : ComputableTidilyInPolyTime cB encIn encUnary) (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hsd : PtF sd encIn) :
    ComputableTidilyInPolyTime (fun x => mMomentInputs (cP x) (cΓ x) (cB x) (L x) (q x) (sd x)) encIn encProg := by
  have e : (fun x => mMomentInputs (cP x) (cΓ x) (cB x) (L x) (q x) (sd x)) = fun x =>
      mPartialWire (cP x + cB x * q x) ((List.range ((cΓ x + cB x) * q x)).map fun k =>
        if k / q x < cΓ x then (if k % q x < L x then sd x (k / q x * L x + k % q x) else cP x + cB x * q x)
        else cP x + ((k / q x - cΓ x) * q x + k % q x)) := rfl
  rw [e]
  have hP' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cP p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hΓ' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cΓ p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hB' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cB p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hL' : ComputableTidilyInPolyTime (fun p : γ × ℕ => L p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hq' : ComputableTidilyInPolyTime (fun p : γ × ℕ => q p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hsd' : ComputableTidilyInPolyTime (fun p : γ × ℕ => sd p.1 (p.2 / q p.1 * L p.1 + p.2 % q p.1))
      (encPair encIn encUnary) encUnary :=
    ptF_app hsd (ComputableTidilyInPolyTime.fst _ _) (by fun_prop)
  refine mPartialWire_pt' (by fun_prop) (tab_pt (by fun_prop) ?_)
  exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) hΓ')
    (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) hL') hsd'
      (by fun_prop)) (by fun_prop)
theorem mMomentActionCircuit_pt' {cP cΓ n L q W : γ → ℕ} {sd f g s : γ → ℕ → ℕ}
    (hP : ComputableTidilyInPolyTime cP encIn encUnary) (hΓ : ComputableTidilyInPolyTime cΓ encIn encUnary)
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hL : ComputableTidilyInPolyTime L encIn encUnary)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hW : ComputableTidilyInPolyTime W encIn encUnary)
    (hsd : PtF sd encIn) (hf : PtF f encIn) (hg : PtF g encIn) (hs : PtF s encIn) :
    ComputableTidilyInPolyTime
      (fun x => mMomentActionCircuit (cP x) (cΓ x) (n x) (L x) (q x) (W x) (sd x) (f x) (g x) (s x))
      encIn encProg :=
  pcomp_pt' (mMomentInputs_pt' hP hΓ hn hL hq hsd) (mMomentLiftCircuit_pt' hΓ hn hn hq hW hf hg hs)
theorem mHankelSolveCircuit_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mHankelSolveCircuit (n x)) encIn encProg := by
  have e : (fun x => mHankelSolveCircuit (n x)) = fun x =>
      pcomp (ppair (pcomp [Instr.wire (List.range (n x))] (mReverseMonicPrefix (n x)))
        [Instr.wire ((List.range (n x)).map fun i => n x + i)])
        (pcomp [Instr.wire (List.range (2 * n x))] (pcomp (mFastMultiplier (n x)) (mReverseVector (n x)))) := rfl
  rw [e]
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1 + p.2) (encPair encIn encUnary) encUnary := by
    fun_prop
  exact pcomp_pt' (ppair_pt' (pcomp_pt' (mdWireRange_pt hn) (mReverseMonicPrefix_pt' hn))
    (wireTab_pt (f := fun x i => n x + i) hn hn'))
    (pcomp_pt' (mdWireRange_pt (by fun_prop)) (pcomp_pt' (mFastMultiplier_pt' hn) (mReverseVector_pt' hn)))
theorem mHenselBase_pt' {cP n : γ → ℕ} {sm : γ → ℕ → ℕ}
    (hP : ComputableTidilyInPolyTime cP encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hsm : PtF sm encIn) :
    ComputableTidilyInPolyTime (fun x => mHenselBase (cP x) (n x) (sm x)) encIn encProg := by
  have e : (fun x => mHenselBase (cP x) (n x) (sm x)) = fun x =>
      pcomp [Instr.wire ((List.range (2 * n x)).map fun k => if k < n x then sm x k else cP x + (k - n x))]
        (pcomp (mHankelSolveCircuit (n x)) [Instr.wire (List.range (n x * 1))]) := rfl
  rw [e]
  have hP' : ComputableTidilyInPolyTime (fun p : γ × ℕ => cP p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have hn' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1) (encPair encIn encUnary) encUnary := by
    fun_prop
  have ht := wireTab_pt (f := fun x k => if k < n x then sm x k else cP x + (k - n x))
    (n := fun x => 2 * n x) (by fun_prop)
    (ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.snd _ _) hn') hsm (by fun_prop))
  exact pcomp_pt' ht (pcomp_pt' (mHankelSolveCircuit_pt' hn) (mdWireRange_pt (by fun_prop)))
theorem mCoordinateSolveCircuit_pt' {cP n q : γ → ℕ} {sm : γ → ℕ → ℕ} {action : γ → ℕ → List Instr}
    {rhs : γ → List Instr}
    (hP : ComputableTidilyInPolyTime cP encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hsm : PtF sm encIn)
    (haction : ComputableTidilyInPolyTime (fun p : γ × ℕ => action p.1 p.2) (encPair encIn encUnary) encProg)
    (hq : ComputableTidilyInPolyTime q encIn encUnary) (hrhs : ComputableTidilyInPolyTime rhs encIn encProg) :
    ComputableTidilyInPolyTime
      (fun x => mCoordinateSolveCircuit (cP x) (n x) (sm x) (action x) (q x) (rhs x)) encIn encProg := by
  have e : (fun x => mCoordinateSolveCircuit (cP x) (n x) (sm x) (action x) (q x) (rhs x)) = fun x =>
      pcomp (ppair [Instr.wire (List.range (cP x))] (rhs x))
        (mSolve (cP x) (n x) (mHenselBase (cP x) (n x) (sm x)) (action x) (q x)) := rfl
  rw [e]
  exact pcomp_pt' (ppair_pt' (mdWireRange_pt hP) hrhs)
    (mSolve_pt' hP hn (mHenselBase_pt' hP hn hsm) haction hq)
end
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
open AlmostLinear
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
theorem map_eq_range (l : List ℕ) (f : ℕ → ℕ) :
    l.map f = (List.range l.length).map fun i => f (l.getD i 0) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]
theorem partialRadices_eq (es : List ℕ) (h : ℕ) : partialRadices es h =
    (List.range es.length).map fun i => 2 ^ (min (es.getD i 0) (h - (es.take i).sum)) := by
  induction es generalizing h with
  | nil => simp [partialRadices]
  | cons r es ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [partialRadices]
    split
    · rename_i hr
      simp only [List.getD_cons_zero, List.take_zero, List.sum_nil, Nat.sub_zero, List.cons.injEq]
      refine ⟨by rw [min_eq_right hr], ?_⟩
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_replicate, List.getElem_map, List.getElem_range, Function.comp,
        List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
      have : h - (r + (es.take i).sum) = 0 := by omega
      rw [this]; simp
    · rename_i hr
      simp only [List.getD_cons_zero, List.take_zero, List.sum_nil, Nat.sub_zero, List.cons.injEq]
      refine ⟨by rw [min_eq_left (by omega)], ?_⟩
      rw [ih]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, List.getD_cons_succ, List.take_succ_cons, List.sum_cons, Nat.sub_sub]
theorem activeIndex_eq (es : List ℕ) (h : ℕ) : activeIndex es h =
    (List.range es.length).countP fun i => decide ((es.take (i + 1)).sum ≤ h) := by
  induction es generalizing h with
  | nil => simp [activeIndex]
  | cons r es ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [activeIndex]
    split
    · rename_i hr
      have h0 : ¬ ((r :: es).take (0 + 1)).sum ≤ h := by simp; omega
      simp only [h0, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
      symm
      rw [List.countP_eq_zero]
      intro i _
      simp only [Function.comp_apply]
      clear h0
      simp only [List.take_succ_cons, List.sum_cons]
      intro hc; have := of_decide_eq_true hc; omega
    · rename_i hr
      have h0 : ((r :: es).take (0 + 1)).sum ≤ h := by simp; omega
      simp only [h0, decide_true, if_true]
      rw [ih]
      congr 1
      apply List.countP_congr
      intro i _
      simp only [Function.comp_apply]
      clear h0
      simp only [List.take_succ_cons, List.sum_cons]
      constructor
      · intro hc; exact decide_eq_true (by have := of_decide_eq_true hc; omega)
      · intro hc; exact decide_eq_true (by have := of_decide_eq_true hc; omega)
theorem momentBoxRadices_eq (j : ℕ) (ds : List ℕ) : momentBoxRadices j ds =
    (List.range ds.length).map fun i => (if i = j then 3 else 2) * ds.getD i 0 := by
  induction ds generalizing j with
  | nil => cases j <;> simp [momentBoxRadices]
  | cons d ds ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    cases j with
    | zero =>
      simp only [momentBoxRadices, if_true, List.getD_cons_zero, List.cons.injEq, true_and]
      rw [map_eq_range ds (2 * ·)]
      apply List.map_congr_left
      intro i _
      simp [Function.comp]
    | succ j =>
      simp only [momentBoxRadices, List.getD_cons_zero, List.cons.injEq]
      refine ⟨by simp, ?_⟩
      rw [ih j]
      apply List.map_congr_left
      intro i _
      simp [Function.comp]
theorem digitSub_eq (as bs : List ℕ) : digitSub as bs = (as.zip bs).map fun p => p.1 - p.2 := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih => cases bs with
    | nil => rfl
    | cons b bs => simp [digitSub, ih]
theorem doubleLast_eq (xs : List ℕ) : doubleLast xs =
    (List.range xs.length).map fun i => if i + 1 = xs.length then 2 * xs.getD i 0 else xs.getD i 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => simp [doubleLast]
    | cons b ds =>
      rw [show doubleLast (a :: b :: ds) = a :: doubleLast (b :: ds) from rfl, ih]
      rw [List.length_cons (a := a), List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.length_cons, List.getD_cons_zero, List.cons.injEq]
      refine ⟨by simp, ?_⟩
      apply List.map_congr_left
      intro i _
      simp [Function.comp]
def dstep (s : List ℕ × ℕ) (d : ℕ) : List ℕ × ℕ := (s.1 ++ [s.2 % d], s.2 / d)
def digitsF (R : List ℕ) (e : ℕ) : List ℕ := (R.foldl dstep ([], e)).1
theorem digits_foldl (R : List ℕ) : ∀ (acc : List ℕ) (e : ℕ),
    (R.foldl dstep (acc, e)).1 = acc ++ MixedRadix.digits R e := by
  induction R with
  | nil => intro acc e; simp [MixedRadix.digits]
  | cons d R ih => intro acc e; simp [List.foldl_cons, dstep, ih, MixedRadix.digits]
theorem digitsF_eq (R : List ℕ) (e : ℕ) : digitsF R e = MixedRadix.digits R e := by
  simp [digitsF, digits_foldl]
theorem encode_foldr (R as : List ℕ) :
    MixedRadix.encode R as = (R.zip as).foldr (fun p acc => p.2 + p.1 * acc) 0 := by
  induction R generalizing as with
  | nil => cases as <;> rfl
  | cons d R ih => cases as with
    | nil => rfl
    | cons a as => simp [MixedRadix.encode, ih]
def encC (C : ℕ) (R as : List ℕ) : ℕ :=
  (R.zip as).reverse.foldl (fun acc p => C - (C - (p.2 + p.1 * acc))) 0
theorem encC_eq (C : ℕ) (R as : List ℕ) : encC C R as = min (MixedRadix.encode R as) C := by
  rw [encC, List.foldl_reverse, encode_foldr]
  induction (R.zip as) with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldr_cons]
    rw [ih]
    set F := l.foldr (fun p acc => p.2 + p.1 * acc) 0
    rcases le_total F C with hF | hF
    · rw [min_eq_left hF]; omega
    · rw [min_eq_right hF]
      rcases Nat.eq_zero_or_pos p.1 with h0 | h0
      · rw [h0]; simp; omega
      · have h1 : C ≤ p.2 + p.1 * C := by nlinarith
        have h2 : C ≤ p.2 + p.1 * F := by nlinarith
        omega
theorem encC_of_lt {C : ℕ} {R as : List ℕ} (h : MixedRadix.encode R as < C) :
    encC C R as = MixedRadix.encode R as := by
  rw [encC_eq, min_eq_left h.le]
theorem digitsF_pt : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => digitsF p.1 p.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  have hstep : ComputableTidilyInPolyTime (fun q : (List ℕ × ℕ) × ℕ => dstep q.1 q.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encPair (encList encUnary) encUnary) := by
    unfold dstep
    have h1 : ComputableTidilyInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.1)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) := by fun_prop
    have h2 : ComputableTidilyInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2 % q.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by fun_prop
    have h3 : ComputableTidilyInPolyTime (fun q : (List ℕ × ℕ) × ℕ => q.1.2 / q.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by fun_prop
    exact (ComputableTidilyInPolyTime.listAppend' h1 (sing' h2)).prod h3
  have hE : ∀ p : List ℕ × ℕ, p.1.length + p.2 ≤ (encPair (encList encUnary) encUnary p).length := by
    intro p
    have := length_le_len_encList encUnary p.1
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
    omega
  refine ComputableTidilyInPolyTime.fst' (ComputableTidilyInPolyTime.foldl_spec
    (list := fun p : List ℕ × ℕ => p.1) (init := fun p => (([] : List ℕ), p.2)) (step := dstep)
    (encA := encUnary) (encB := encPair (encList encUnary) encUnary) (encL := encList encUnary)
    (ComputableTidilyInPolyTime.fst _ _)
    ((ComputableTidilyInPolyTime.const _).prod (ComputableTidilyInPolyTime.snd _ _)) hstep
    (fun p consumed s => s.2 ≤ p.2 ∧ (∀ a ∈ s.1, a ≤ p.2) ∧ s.1.length ≤ consumed.length)
    (fun p => by simp) ?_
    (size := fun p => 2 * ((encPair (encList encUnary) encUnary p).length *
      (2 * (encPair (encList encUnary) encUnary p).length + 1)) + 1 +
      (encPair (encList encUnary) encUnary p).length)
    ((((PolyBounded.const 2).mul (PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add
      (PolyBounded.const 1)))).add (PolyBounded.const 1)).add PolyBounded.self) ?_).1
  · intro p consumed s value _ ⟨h1, h2, h3⟩
    refine ⟨(Nat.div_le_self _ _).trans h1, ?_, by simp [dstep]; omega⟩
    intro a ha
    simp only [dstep, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact h2 a ha
    · exact (Nat.mod_le _ _).trans h1
  · intro p consumed s hpre ⟨h1, h2, h3⟩
    have hl := len_encList_le_mul encUnary s.1 p.2 (fun a ha => by simpa [encUnary_apply] using h2 a ha)
    have hc : consumed.length ≤ p.1.length := hpre.length_le
    have := hE p
    set E := (encPair (encList encUnary) encUnary p).length
    have hs : (encPair (encList encUnary) encUnary s).length = 2 * (encList encUnary s.1).length + 1 + s.2 := by
      simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
    rw [hs]
    have : s.1.length * (2 * p.2 + 1) ≤ E * (2 * E + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
theorem digitsF_pt' {γ : Type} {encIn : γ ↪ List Bool} {R : γ → List ℕ} {e : γ → ℕ}
    (hR : ComputableTidilyInPolyTime R encIn (encList encUnary)) (he : ComputableTidilyInPolyTime e encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => digitsF (R x) (e x)) encIn (encList encUnary) := by
  have h := digitsF_pt.comp (hR.prod he); exact h
theorem encC_pt : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ × List ℕ => encC p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) encUnary := by
  unfold encC
  have hz : ComputableTidilyInPolyTime (fun p : ℕ × List ℕ × List ℕ => (p.2.1.zip p.2.2).reverse)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList (encPair encUnary encUnary)) :=
    ComputableTidilyInPolyTime.listReverseWithInput
      ((ComputableTidilyInPolyTime.zip encUnary encUnary).comp (ComputableTidilyInPolyTime.snd _ _))
  have hstep : ComputableTidilyInPolyTime (fun r : (ℕ × ℕ) × (ℕ × ℕ) => r.1.1 - (r.1.1 - (r.2.2 + r.2.1 * r.1.2)))
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary := by fun_prop
  exact ComputableTidilyInPolyTime.foldlWith_of_bounded_growth (par := fun p : ℕ × List ℕ × List ℕ => p.1)
    (step := fun C acc (q : ℕ × ℕ) => C - (C - (q.2 + q.1 * acc)))
    (encP := encUnary) (encB := encUnary) (ComputableTidilyInPolyTime.fst _ _) hz
    (ComputableTidilyInPolyTime.const 0) hstep (growth := fun p => p.1)
    (PolyBounded.self.mono (fun p => by
      simp only [encPair_apply, List.length_append, length_frame, encUnary_apply, List.length_replicate]
      omega))
    (fun p acc q _ => by simp only [encUnary_apply, List.length_replicate]; omega)
theorem encC_pt' {γ : Type} {encIn : γ ↪ List Bool} {C : γ → ℕ} {R as : γ → List ℕ}
    (hC : ComputableTidilyInPolyTime C encIn encUnary) (hR : ComputableTidilyInPolyTime R encIn (encList encUnary))
    (has : ComputableTidilyInPolyTime as encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => encC (C x) (R x) (as x)) encIn encUnary := by
  have h := encC_pt.comp (hC.prod (hR.prod has)); exact h
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
open AlmostLinear
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M
def al1PR (N : ℕ) (es : List ℕ) (h : ℕ) : List ℕ :=
  (List.range es.length).map fun i =>
    cpowN 2 (es.getD i 0 - (es.getD i 0 - (h - (es.take i).sum))) (N + 1)
def al1AI (es : List ℕ) (h : ℕ) : ℕ :=
  (List.range es.length).countP fun i => decide ((es.take (i + 1)).sum ≤ h)
def al1MB (j : ℕ) (ds : List ℕ) : List ℕ :=
  (List.range ds.length).map fun i => (if i = j then 3 else 2) * ds.getD i 0
def al1R (N : ℕ) (es : List ℕ) (h : ℕ) : List ℕ :=
  al1MB (al1AI es h) (al1PR N es h ++ [cpowN 2 (es.sum - h) (N + 1)])
def al1W (N : ℕ) (es : List ℕ) : ℕ := 3 * cpowN 2 (es.length + es.sum) (N + 1)
def al1N (N : ℕ) (es : List ℕ) : ℕ := cpowN 2 es.sum (N + 1)
def al1DS (as bs : List ℕ) : List ℕ := (as.zip bs).map fun p => p.1 - p.2
def al1DL (xs : List ℕ) : List ℕ :=
  (List.range xs.length).map fun i => if i + 1 = xs.length then 2 * xs.getD i 0 else xs.getD i 0
def al1CI (N : ℕ) (es : List ℕ) (h e : ℕ) : List ℕ := digitsF (al1PR N es h) e ++ [e / cpowN 2 h (N + 1)]
def al1Max (R : List ℕ) : List ℕ := R.map fun d => d - 1
def al1F (N : ℕ) (es : List ℕ) (h k : ℕ) : ℕ :=
  encC (2 * al1W N es) (al1R N es h) (al1DS (al1Max (al1R N es h)) (digitsF (al1R N es h) k))
def al1GC (N : ℕ) (es : List ℕ) (h k : ℕ) : ℕ := encC (2 * al1W N es) (al1R N es h) (al1CI N es h k)
def al1GO (N : ℕ) (es : List ℕ) (h k : ℕ) : ℕ :=
  encC (2 * al1W N es) (al1R N es h) (al1DL (al1CI N es (h + 1) k))
def al1S (N : ℕ) (es : List ℕ) (h k : ℕ) : ℕ :=
  encC (2 * al1W N es) (al1R N es h) (al1DS (al1Max (al1R N es h)) (al1CI N es h k))
abbrev XB := ℕ × ℕ × List ℕ × ℕ
abbrev encXB : XB ↪ List Bool := encPair encUnary (encPair encUnary (encPair (encList encUnary) encUnary))
def al1CF (x : XB) : ℕ := al1N x.1 x.2.2.1 + al1W x.1 x.2.2.1 * x.2.1
def al1Act (x : XB) (q : ℕ) : List Instr :=
  mMomentActionCircuit (al1CF x) (al1W x.1 x.2.2.1) (al1N x.1 x.2.2.1) x.2.1 q (al1W x.1 x.2.2.1)
    (fun k => al1N x.1 x.2.2.1 + k) (al1F x.1 x.2.2.1 x.2.2.2) (al1GC x.1 x.2.2.1 x.2.2.2)
    (al1S x.1 x.2.2.1 x.2.2.2)
def al1Mix (x : XB) : List Instr :=
  mMomentActionCircuit (al1CF x) (al1W x.1 x.2.2.1) (al1N x.1 x.2.2.1) x.2.1 x.2.1 (al1W x.1 x.2.2.1)
    (fun k => al1N x.1 x.2.2.1 + k) (al1F x.1 x.2.2.1 x.2.2.2) (al1GO x.1 x.2.2.1 x.2.2.2)
    (al1S x.1 x.2.2.1 x.2.2.2)
def al1BT (x : XB) : List Instr :=
  mCoordinateSolveCircuit (al1CF x) (al1N x.1 x.2.2.1) (fun i => i) (al1Act x) x.2.1 (al1Mix x)
section
variable {N : ℕ} {es : List ℕ} (hg : esOK N es = true)
include hg
theorem al1_pow_le {t : ℕ} (ht : t ≤ es.sum) : 2 ^ t ≤ N + 1 := by
  rw [esOK_iff] at hg
  exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hg.trans (by omega))
theorem al1_cp {t : ℕ} (ht : t ≤ es.sum) : cpowN 2 t (N + 1) = 2 ^ t := cpowN_eq (al1_pow_le hg ht)
omit hg in
theorem al1_getD_le (i : ℕ) : es.getD i 0 ≤ es.sum := by
  by_cases hi : i < es.length
  · rw [List.getD_eq_getElem _ _ hi]; exact List.le_sum_of_mem (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.zero_le _
theorem al1PR_eq (h : ℕ) : al1PR N es h = partialRadices es h := by
  rw [partialRadices_eq, al1PR]
  apply List.map_congr_left
  intro i _
  have e : es.getD i 0 - (es.getD i 0 - (h - (es.take i).sum)) = min (es.getD i 0) (h - (es.take i).sum) := by
    omega
  rw [e, al1_cp hg ((min_le_left _ _).trans (al1_getD_le i))]
theorem al1R_eq (h : ℕ) : al1R N es h = basisMomentRadices es h := by
  rw [basisMomentRadices, chainRadices, momentBoxRadices_eq, activeIndex_eq, ← al1PR_eq hg,
    ← al1_cp hg (Nat.sub_le _ _)]
  rfl
theorem al1N_eq : al1N N es = 2 ^ es.sum := two_pow_sum_eq hg
theorem al1W_eq {h : ℕ} (hh : h < es.sum) : al1W N es = basisMomentWidth es h := by
  have h2 := hg
  rw [esOK_iff] at h2
  rw [basisMomentWidth_eq _ _ hh, al1W, cpowN_eq (by omega), pow_add]
  ring
theorem al1CI_eq {h : ℕ} (hh : h ≤ es.sum) (e : ℕ) : al1CI N es h e = chainIndex es h e := by
  rw [al1CI, chainIndex, digitsF_eq, al1PR_eq hg, al1_cp hg hh]
theorem al1F_eq {h : ℕ} (hh : h < es.sum) {k : ℕ} (hk : k < al1W N es) :
    al1F N es h k = fMomentEncode es h k := by
  rw [al1W_eq hg hh] at hk
  unfold al1F fMomentEncode
  rw [al1R_eq hg, al1W_eq hg hh, digitsF_eq, al1DS, al1Max, ← digitSub_eq]
  apply encC_of_lt
  have := MixedRadix.encode_lt_capacity _ _ (mixedRadix_valid_digitSub_max _ _
    (MixedRadix.valid_digits _ _ hk))
  exact lt_of_lt_of_le this (by unfold basisMomentWidth; omega)
theorem al1GC_eq {h : ℕ} (hh : h < es.sum) {k : ℕ} (hk : k < al1N N es) :
    al1GC N es h k = gCurrentEncode es h k := by
  rw [al1N_eq hg] at hk
  unfold al1GC gCurrentEncode
  rw [al1R_eq hg, al1W_eq hg hh, al1CI_eq hg hh.le]
  apply encC_of_lt
  have := (basisCurrentEncode es h hh ⟨k, hk⟩).isLt
  exact lt_of_lt_of_le this (by omega)
theorem al1GO_eq {h : ℕ} (hh : h < es.sum) {k : ℕ} (hk : k < al1N N es) :
    al1GO N es h k = gOldEncode es h k := by
  rw [al1N_eq hg] at hk
  unfold al1GO gOldEncode
  rw [al1R_eq hg, al1W_eq hg hh, al1CI_eq hg (by omega : h + 1 ≤ es.sum), al1DL, ← doubleLast_eq]
  apply encC_of_lt
  have := (basisOldEncode es h hh ⟨k, hk⟩).isLt
  exact lt_of_lt_of_le this (by omega)
theorem al1S_eq {h : ℕ} (hh : h < es.sum) {k : ℕ} (hk : k < al1N N es) :
    al1S N es h k = sMomentSelect es h k := by
  rw [al1N_eq hg] at hk
  unfold al1S sMomentSelect
  rw [al1R_eq hg, al1W_eq hg hh, al1CI_eq hg hh.le, al1DS, al1Max, ← digitSub_eq]
  apply encC_of_lt
  exact (basisMomentSelect es h hh ⟨k, hk⟩).isLt
end
theorem mScatter_congr {cI cO : ℕ} {f f' : ℕ → ℕ} (h : ∀ k < cI, f k = f' k) :
    mScatter cI cO f = mScatter cI cO f' := by
  have e : ∀ o, (List.range cI).filter (fun k => decide (f k = o)) =
      (List.range cI).filter (fun k => decide (f' k = o)) := by
    intro o
    apply List.filter_congr
    intro k hk
    rw [h k (List.mem_range.mp hk)]
  simp only [mScatter, mScatterProg, e]
theorem mMomentActionCircuit_congr {cP cΓ n L q W : ℕ} {sd f g s f' g' s' : ℕ → ℕ}
    (hf : ∀ k < cΓ, f k = f' k) (hg : ∀ k < n, g k = g' k) (hs : ∀ k < n, s k = s' k) :
    mMomentActionCircuit cP cΓ n L q W sd f g s = mMomentActionCircuit cP cΓ n L q W sd f' g' s' := by
  unfold mMomentActionCircuit mMomentLiftCircuit mMomentProductCircuit mScatteredPairCircuit
  rw [mScatter_congr hf, mScatter_congr hg]
  have e : (List.range (n * q)).map (fun k => s (k / q) * q + k % q) =
      (List.range (n * q)).map (fun k => s' (k / q) * q + k % q) := by
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    rw [hs (k / q) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk'))]
  rw [e]
theorem al1BT_eq {x : XB} (hg : esOK x.1 x.2.2.1 = true) (hh : x.2.2.2 < x.2.2.1.sum) :
    mBasisCoordinateCircuit x.2.1 x.2.2.1 x.2.2.2 = al1BT x := by
  obtain ⟨N, L, es, h⟩ := x
  simp only at hg hh ⊢
  have hW := al1W_eq hg hh
  have hn := al1N_eq hg
  have hcap : MixedRadix.capacity (basisMomentRadices es h) = al1W N es := hW.symm
  have hcF : cFixed L es h = al1CF (N, L, es, h) := by
    rw [cFixed, al1CF, hcap, hn]
  have hA : ∀ q, mBasisCurrentAction L es h q = al1Act (N, L, es, h) q := by
    intro q
    unfold mBasisCurrentAction al1Act
    rw [hcF, hcap, ← hW, ← hn]
    exact mMomentActionCircuit_congr (fun k hk => (al1F_eq hg hh hk).symm)
      (fun k hk => (al1GC_eq hg hh hk).symm)
      (fun k hk => (al1S_eq hg hh hk).symm)
  have hM : mBasisMixedAction L es h L = al1Mix (N, L, es, h) := by
    unfold mBasisMixedAction al1Mix
    rw [hcF, hcap, ← hW, ← hn]
    exact mMomentActionCircuit_congr (fun k hk => (al1F_eq hg hh hk).symm)
      (fun k hk => (al1GO_eq hg hh hk).symm)
      (fun k hk => (al1S_eq hg hh hk).symm)
  unfold mBasisCoordinateCircuit al1BT
  rw [show mBasisCurrentAction L es h = al1Act (N, L, es, h) from funext hA, hM, hcF, ← hn]
end AlmostLinearModComp.Composition.PF
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
noncomputable def basisActionSlope (L : ℕ) (es : List ℕ) (h : ℕ) : ℕ :=
  momentActionCostFactor L * (basisMomentWidth es h + 2 ^ es.sum +
    (fastFullMultiplier.{u} (basisMomentWidth es h)).cost)
theorem basisCurrentAction_cost_scaled (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) (q : ℕ) (hq : q ≤ L) :
    (basisCurrentAction R L es h hh q).cost ≤ basisActionSlope.{u} L es h * q := by
  simpa only [basisCurrentAction, basisActionSlope, basisMomentIndex_card] using
    momentActionCircuit_cost_scaled R (2 ^ es.sum) L q (basisMomentWidth es h) hq
      (P := BasisCoordinateFixed L es h) Sum.inr
      (basisMomentEncode es h) (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
theorem basisMixedAction_cost_scaled (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) (q : ℕ) (hq : q ≤ L) :
    (basisMixedAction R L es h hh q).cost ≤ basisActionSlope.{u} L es h * q := by
  simpa only [basisMixedAction, basisActionSlope, basisMomentIndex_card] using
    momentActionCircuit_cost_scaled R (2 ^ es.sum) L q (basisMomentWidth es h) hq
      (P := BasisCoordinateFixed L es h) Sum.inr
      (basisMomentEncode es h) (basisOldEncode es h hh) (basisMomentSelect es h hh)
theorem basisCoordinateCircuit_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateCircuit R L es h hh).cost ≤
      L * ((fastMultiplier.{u} (2 ^ es.sum)).cost + basisActionSlope.{u} L es h +
        (basisActionSlope.{u} L es h + 2 * 2 ^ es.sum) * Nat.clog 2 L) := by
  have hb := coordinateSolveCircuit_cost_le (2 ^ es.sum) L
    (basisActionSlope.{u} L es h) Sum.inl
    (basisCurrentAction R L es h hh) (basisMixedAction R L es h hh L)
    (fun j hj => basisCurrentAction_cost_scaled R L es h hh j hj)
  change (basisCoordinateCircuit R L es h hh).cost ≤ _ at hb
  have hr := basisMixedAction_cost_scaled R L es h hh L le_rfl
  calc
    (basisCoordinateCircuit R L es h hh).cost ≤
        (basisMixedAction R L es h hh L).cost +
          L * ((fastMultiplier.{u} (2 ^ es.sum)).cost +
            (basisActionSlope.{u} L es h + 2 * 2 ^ es.sum) * Nat.clog 2 L) := hb
    _ ≤ basisActionSlope.{u} L es h * L +
          L * ((fastMultiplier.{u} (2 ^ es.sum)).cost +
            (basisActionSlope.{u} L es h + 2 * 2 ^ es.sum) * Nat.clog 2 L) :=
        Nat.add_le_add_right hr _
    _ = _ := by ring
theorem basisCoordinateCircuit_constantBits_le (R : Type u) [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateCircuit R L es h hh).constantBits ≤
      L * ((hankelSolveCircuit.{u} (2 ^ es.sum)).constantBits +
        momentActionBitsSlope.{u} L (basisMomentWidth es h) * (Nat.clog 2 L + 1)) := by
  have hr := momentActionCircuit_constantBits_scaled R (2 ^ es.sum) L L
    (basisMomentWidth es h) le_rfl hL
    (P := BasisCoordinateFixed L es h) Sum.inr
    (basisMomentEncode es h) (basisOldEncode es h hh) (basisMomentSelect es h hh)
  have hs := momentActionSolve_constantBits_le R (2 ^ es.sum) L (basisMomentWidth es h)
    (P := BasisCoordinateFixed L es h) Sum.inr
    (basisMomentEncode es h) (basisCurrentEncode es h hh) (basisMomentSelect es h hh)
    (henselBase.{u} (2 ^ es.sum) Sum.inl)
  rw [henselBase_constantBits] at hs
  simp only [basisCoordinateCircuit, coordinateSolveCircuit_constantBits]
  change (basisMixedAction R L es h hh L).constantBits +
    (solve (2 ^ es.sum) (henselBase.{u} (2 ^ es.sum) Sum.inl)
      (basisCurrentAction R L es h hh) L).constantBits ≤ _
  calc
    _ ≤ momentActionBitsSlope.{u} L (basisMomentWidth es h) * L +
        L * ((hankelSolveCircuit.{u} (2 ^ es.sum)).constantBits +
          momentActionBitsSlope.{u} L (basisMomentWidth es h) * Nat.clog 2 L) :=
      Nat.add_le_add hr hs
    _ = _ := by ring
end AlmostLinear
end


