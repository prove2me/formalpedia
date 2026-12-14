-- Prove2me | Definitions.hex_be.hex_74.Def_DSubmissionCubePlanStageChargedMath
-- name    : DSubmissionCubePlanStageChargedMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T17:15:51.822904+00:00
-- url     : https://prove2.me/theorems/be7481de-520d-504a-b5f5-80872699a962
-- title:
--   D module Submission.Cube.PlanStageChargedMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_56.hex_e5.Def_DSubmissionCubePlanStageCodesKit
import Definitions.hex_8a.hex_21.Def_DSubmissionMultiscalePlanStageSpectraBits
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Stage C3 (charged tables), the numeric normal forms

Every object of `PlannerSpec.charged` as a function of the width `k` and of words only:

* position sets are low-bit-first masks `n < 2^L` (`setL`, `maskCode_setL`, `sum_setL`);
* the charged coefficient (`coeff_setL`): `coeff J = 2^{-(L-1)} · 2^{|J|} · (pos - neg)`, where
  `pos`/`neg` count the chosen supersets `U ⊇ J` with `|U| - |J|` even/odd (`posN`, `negN`;
  the chosen test `chN` is the weight comparison of `ChargedMask.Chosen`);
* `chargedSets = CSi.map setOf` (`chargedSets_eq`), `chargedGroups = GIL.map …` (a filter of
  the product range `nCS · W`, `chargedGroups_eq`), `members = memL.map labelOf`
  (`members_eq`), the directory as a filter over group indices with the rank of the label as
  a count (`chargedDirectory_eq`);
* `charged_eq : charged k = chargedN k`.

Cube port of `Multiscale/PlanStageChargedMath.lean` (credit to its authors). The whole file depends on the cube codes kit: the mask section is copied too, since it is stated with the cube `Cube.PlanStageCodes.bitN`/`eqN` (the cube codes kit has its own copies of these words), and the width-`k` sections read the cube width plan `Cube.WidthPlan`/`Cube.Policy` and the cube `Cube.PlannerSpec`. -/

namespace Cube.PlanStageCharged
open Multiscale
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.PlanCanList (ofList)
open Cube.PlannerSpec
open Multiscale.PlannerSpec (finTab maskCode flipCode can_of_prog Cell TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol TEnds TRoutes TSpec TGroup TCharged TLabel)
open Cube.PlanStageCodes (rL offL dig bitN eqN eqN_eq eqN_le bitN_le)

noncomputable section

/-! ## Position sets as masks -/

section Sets
variable {L : ℕ}

/-- The position set of a low-bit-first mask (`Shape.setOf`). -/
def setL (L n : ℕ) : Finset (Fin L) := univ.filter fun p => n.testBit p.val

theorem testBit_iff (x i : ℕ) : x.testBit i = true ↔ bitN x i = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp [bitN]

theorem bitN_cases (x i : ℕ) : bitN x i = 0 ∨ bitN x i = 1 := by
  have := bitN_le x i; omega

theorem mem_setL (n : ℕ) (p : Fin L) : p ∈ setL L n ↔ bitN n p = 1 := by
  simp [setL, testBit_iff]

theorem setL_maskCode (D : Finset (Fin L)) : setL L (maskCode D) = D := by
  ext p; rw [mem_setL]; exact (PlanStageSpectra.mem_iff_wbit D p).symm

theorem maskCode_setL (n : ℕ) (hn : n < 2 ^ L) : maskCode (setL L n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L
  · have h1 := PlanStageSpectra.wbit_maskCode (setL L n) ⟨i, hi⟩
    rw [Bool.eq_iff_iff, testBit_iff, testBit_iff]
    show ChartDigits.wbit _ i = 1 ↔ _
    rw [h1]
    have h2 := mem_setL (L := L) n ⟨i, hi⟩
    by_cases h3 : (⟨i, hi⟩ : Fin L) ∈ setL L n
    · rw [if_pos h3]; exact ⟨fun _ => h2.1 h3, fun _ => rfl⟩
    · rw [if_neg h3]; exact ⟨fun h => absurd h (by omega), fun h => absurd (h2.2 h) h3⟩
  · have hL : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((PlanStageSpectra.maskCode_lt' _).trans_le hL),
      Nat.testBit_lt_two_pow (hn.trans_le hL)]

/-- Sums over all position sets are sums over masks. -/
theorem sum_setL {β : Type*} [AddCommMonoid β] (g : Finset (Fin L) → β) :
    ∑ U : Finset (Fin L), g U = ∑ u ∈ range (2 ^ L), g (setL L u) := by
  symm
  refine Finset.sum_bij' (fun u _ => setL L u) (fun U _ => maskCode U) (fun _ _ => mem_univ _)
    (fun U _ => mem_range.2 (PlanStageSpectra.maskCode_lt' U)) (fun u hu => ?_) (fun U _ => ?_)
    (fun _ _ => rfl)
  · exact maskCode_setL u (mem_range.1 hu)
  · exact setL_maskCode U

/-- Popcount on `L` bits. -/
def pcN (L x : ℕ) : ℕ := ∑ p ∈ range L, bitN x p

theorem card_setL (x : ℕ) : (setL L x).card = pcN L x :=
  PlanStageCodes.card_eq_sum (L := L) _ _ fun p => by
    rcases bitN_cases x p with h | h <;> simp [h, testBit_iff]

/-- `0` iff `setL n ⊆ setL u`. -/
def subN (L n u : ℕ) : ℕ := ∑ p ∈ range L, bitN n p * (1 - bitN u p)

theorem subset_iff (n u : ℕ) : setL L n ⊆ setL L u ↔ subN L n u = 0 := by
  unfold subN
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h p hp
    have hp := mem_range.1 hp
    rcases bitN_cases n p with h1 | h1
    · simp [h1]
    · have := (mem_setL u ⟨p, hp⟩).1 (h ((mem_setL n ⟨p, hp⟩).2 h1))
      simp [this]
  · intro h p hp
    rw [mem_setL] at hp ⊢
    have := h p (mem_range.2 p.isLt)
    rw [hp, one_mul] at this
    have := bitN_le u p; omega

/-- Weight of a mask. -/
def omN (L : ℕ) (rr : ℕ → ℕ) (u : ℕ) : ℕ := ∑ p ∈ range L, bitN u p * rr p

/-- The chosen test as a word. -/
def chN (L : ℕ) (rr : ℕ → ℕ) (tot p0 u : ℕ) : ℕ :=
  (if 2 * omN L rr u < tot then 1 else 0) + eqN (2 * omN L rr u) tot * bitN u p0

theorem omega_setL (r : Fin L → ℕ) (rr : ℕ → ℕ) (hr : ∀ p : Fin L, rr p.val = r p) (u : ℕ) :
    ChargedMask.omega r (setL L u) = omN L rr u := by
  unfold ChargedMask.omega omN setL
  rw [sum_filter, ← Fin.sum_univ_eq_sum_range (fun p => bitN u p * rr p)]
  refine sum_congr rfl fun p _ => ?_
  rw [hr]
  rcases bitN_cases u p with h | h
  · have : u.testBit p.val = false := by
      cases hb : u.testBit p.val
      · rfl
      · rw [testBit_iff] at hb; omega
    simp [this, h]
  · have : u.testBit p.val = true := (testBit_iff _ _).2 h
    simp [this, h]

theorem chN_eq (r : Fin L → ℕ) (rr : ℕ → ℕ) (hr : ∀ p : Fin L, rr p.val = r p) (tot : ℕ)
    (htot : tot = ∑ p ∈ range L, rr p) (p₀ : Fin L) (u : ℕ) :
    chN L rr tot p₀.val u = if ChargedMask.Chosen r p₀ (setL L u) then 1 else 0 := by
  have hom := omega_setL r rr hr u
  have htot' : ChargedMask.omega r univ = tot := by
    rw [htot]; unfold ChargedMask.omega
    rw [← Fin.sum_univ_eq_sum_range rr]; exact sum_congr rfl fun p _ => (hr p).symm
  have key : ChargedMask.Chosen r p₀ (setL L u) ↔
      2 * omN L rr u < tot ∨ (2 * omN L rr u = tot ∧ bitN u p₀ = 1) := by
    unfold ChargedMask.Chosen; rw [hom, htot', mem_setL]
  unfold chN
  rw [eqN_eq]
  by_cases hc : ChargedMask.Chosen r p₀ (setL L u)
  · rw [if_pos hc]
    rcases key.1 hc with h1 | ⟨h1, h2⟩
    · rw [if_pos h1, if_neg (by omega)]; simp
    · rw [if_neg (by omega), if_pos h1, h2]
  · rw [if_neg hc]
    have := key.not.1 hc
    rw [not_or, not_and] at this
    rw [if_neg this.1]
    by_cases h2 : 2 * omN L rr u = tot
    · rw [if_pos h2]
      have := this.2 h2
      rcases bitN_cases u p₀ with h | h
      · rw [h]
      · exact absurd h this
    · rw [if_neg h2]; simp

theorem chN_le (L : ℕ) (rr : ℕ → ℕ) (tot p0 u : ℕ) : chN L rr tot p0 u ≤ 1 := by
  unfold chN; rw [eqN_eq]
  rcases bitN_cases u p0 with h | h <;> rw [h] <;> split_ifs <;> omega

/-- The signed term of `U = setL u` in the coefficient of `J = setL n`, parity `e`. -/
def twN (L : ℕ) (rr : ℕ → ℕ) (tot p0 n u e : ℕ) : ℕ :=
  chN L rr tot p0 u * eqN (subN L n u) 0 * eqN ((pcN L u - pcN L n) % 2) e

theorem twN_le (L : ℕ) (rr : ℕ → ℕ) (tot p0 n u e : ℕ) : twN L rr tot p0 n u e ≤ 1 := by
  unfold twN
  have := chN_le L rr tot p0 u
  have := eqN_le (subN L n u) 0
  have := eqN_le ((pcN L u - pcN L n) % 2) e
  calc _ ≤ 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul ‹_› ‹_›) ‹_›
    _ = 1 := rfl

def posN (L : ℕ) (rr : ℕ → ℕ) (tot p0 n : ℕ) : ℕ := ∑ u ∈ range (2 ^ L), twN L rr tot p0 n u 0
def negN (L : ℕ) (rr : ℕ → ℕ) (tot p0 n : ℕ) : ℕ := ∑ u ∈ range (2 ^ L), twN L rr tot p0 n u 1

theorem posN_le (L : ℕ) (rr : ℕ → ℕ) (tot p0 n : ℕ) : posN L rr tot p0 n ≤ 2 ^ L :=
  (sum_le_sum fun u _ => twN_le L rr tot p0 n u 0).trans (by simp)

theorem negN_le (L : ℕ) (rr : ℕ → ℕ) (tot p0 n : ℕ) : negN L rr tot p0 n ≤ 2 ^ L :=
  (sum_le_sum fun u _ => twN_le L rr tot p0 n u 1).trans (by simp)

theorem pcN_le (L x : ℕ) : pcN L x ≤ L :=
  (sum_le_sum fun p _ => bitN_le x p).trans (by simp)

/-- **The charged coefficient on masks.** -/
theorem coeff_setL (r : Fin L → ℕ) (rr : ℕ → ℕ) (hr : ∀ p : Fin L, rr p.val = r p) (tot : ℕ)
    (htot : tot = ∑ p ∈ range L, rr p) (p₀ : Fin L) (n : ℕ) :
    ChargedMask.coeff r p₀ (setL L n) = (2 : ℚ)⁻¹ ^ (L - 1) * (2 ^ pcN L n *
      ((posN L rr tot p₀.val n : ℚ) - (negN L rr tot p₀.val n : ℚ))) := by
  unfold ChargedMask.coeff ChargedMask.chosen
  congr 1
  rw [filter_filter, sum_filter, sum_setL, posN, negN, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib,
    mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [card_setL, card_setL]
  unfold twN
  rw [chN_eq r rr hr tot htot p₀ u, eqN_eq, eqN_eq, eqN_eq]
  by_cases hc : ChargedMask.Chosen r p₀ (setL L u)
  · by_cases hs : setL L n ⊆ setL L u
    · have h0 := (subset_iff n u).1 hs
      rw [if_pos ⟨hc, hs⟩, if_pos hc, if_pos h0]
      rcases Nat.mod_two_eq_zero_or_one (pcN L u - pcN L n) with he | he
      · rw [if_pos he, if_neg (by omega), (Nat.even_iff.2 he).neg_one_pow]; simp
      · rw [if_neg (by omega), if_pos he, (Nat.odd_iff.2 he).neg_one_pow]; simp
    · have h0 : ¬ subN L n u = 0 := fun h => hs ((subset_iff n u).2 h)
      rw [if_neg (fun h => hs h.2), if_neg h0]; simp
  · rw [if_neg (fun h => hc h.1), if_neg hc]; simp

end Sets

/-! ## Width-`k` numerics -/

abbrev Lk (k : ℕ) : ℕ := Policy.L k

def posK (k n : ℕ) : ℕ := posN (Lk k) (rL k) (WidthPlan.labelBits k) 0 n
def negK (k n : ℕ) : ℕ := negN (Lk k) (rL k) (WidthPlan.labelBits k) 0 n

theorem rL_hr (k : ℕ) : ∀ p : Fin (Sh k).L, rL k p.val = (Sh k).r p := PlanStageCodes.rL_eq k

theorem tot_eq (k : ℕ) : WidthPlan.labelBits k = ∑ p ∈ range (Lk k), rL k p :=
  PlanStageCodes.labelBits_eq' k

theorem coeff_k (k n : ℕ) :
    ChargedMask.coeff (Sh k).r (Sh k).p₀ ((Sh k).setOf n) = (2 : ℚ)⁻¹ ^ (Lk k - 1) *
      (2 ^ pcN (Lk k) n * ((posK k n : ℚ) - (negK k n : ℚ))) :=
  coeff_setL (Sh k).r (rL k) (rL_hr k) _ (tot_eq k) (Sh k).p₀ n

theorem coeff_ne_iff (k n : ℕ) :
    ChargedMask.coeff (Sh k).r (Sh k).p₀ ((Sh k).setOf n) ≠ 0 ↔ posK k n ≠ negK k n := by
  rw [coeff_k]
  have h1 : (2 : ℚ)⁻¹ ^ (Lk k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℚ) ^ pcN (Lk k) n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [ne_eq, mul_eq_zero, not_or, mul_eq_zero, not_or, sub_eq_zero, Nat.cast_inj]
  exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩

/-- The indices of the charged sets. -/
def CSi (k : ℕ) : List ℕ := (List.range (2 ^ Lk k)).filter fun n => decide (posK k n ≠ negK k n)

def nCS (k : ℕ) : ℕ := (CSi k).length

theorem chargedSets_eq (k : ℕ) : (Sh k).chargedSets = (CSi k).map (Sh k).setOf := by
  unfold Shape.chargedSets CSi
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun n _ => by
    simp only [Function.comp_apply]
    exact decide_eq_decide.2 (coeff_ne_iff k n)

theorem CSi_lt (k : ℕ) {n : ℕ} (h : n ∈ CSi k) : n < 2 ^ Lk k :=
  List.mem_range.1 (List.mem_of_mem_filter h)

theorem CSi_getD_lt (k c : ℕ) : (CSi k).getD c 0 < 2 ^ Lk k := by
  by_cases hc : c < (CSi k).length
  · rw [List.getD_eq_getElem _ _ hc]; exact CSi_lt k (List.getElem_mem hc)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.two_pow_pos _

theorem nCS_le (k : ℕ) : nCS k ≤ 2 ^ Lk k := by
  unfold nCS CSi; exact (List.length_filter_le _ _).trans (by simp)

/-! ## Labels -/

theorem W_eq (k : ℕ) : WidthPlan.W k = 2 ^ (Sh k).labelBits := rfl

theorem W_pos (k : ℕ) : 0 < WidthPlan.W k := Nat.two_pow_pos _

theorem dig_labelOf (k l : ℕ) (p : Fin (Sh k).L) :
    dig k l p = (bits ((Sh k).r p)).loc ((Sh k).labelOf l p) := by
  simp only [Shape.labelOf, RAM.bitsOf_loc]
  rw [dig, PlanStageCodes.rL_eq, PlanStageCodes.offL_eq]

theorem letter_eq_iff (k l l' : ℕ) (p : Fin (Sh k).L) :
    (Sh k).labelOf l p = (Sh k).labelOf l' p ↔ dig k l p = dig k l' p := by
  rw [dig_labelOf, dig_labelOf]
  exact ⟨fun h => by rw [h], fun h => (bits _).inj h⟩

theorem letter_zero_iff (k l : ℕ) (p : Fin (Sh k).L) :
    (Sh k).labelOf l p = 0 ↔ dig k l p = 0 := by
  rw [dig_labelOf, ← ChartDigits.loc_zero]
  exact ⟨fun h => by rw [h], fun h => (bits _).inj h⟩

/-- `0` iff the label `l` vanishes off the set `setL n`. -/
def vanN (k n l : ℕ) : ℕ := ∑ p ∈ range (Lk k), (1 - bitN n p) * (1 - eqN (dig k l p) 0)

theorem van_iff (k n l : ℕ) :
    (∀ p ∉ (Sh k).setOf n, (Sh k).labelOf l p = 0) ↔ vanN k n l = 0 := by
  unfold vanN
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h p hp
    have hp := mem_range.1 hp
    rcases bitN_cases n p with h1 | h1
    · have hz := (letter_zero_iff k l ⟨p, hp⟩).1 (h ⟨p, hp⟩ fun hm => by
        rw [show (Sh k).setOf n = setL (Sh k).L n from rfl, mem_setL] at hm; simp at hm; omega)
      simp [hz, eqN_eq]
    · simp [h1]
  · intro h p hp
    have hb : bitN n p = 0 := by
      have := (mem_setL (L := (Sh k).L) n p).not.1 hp
      rcases bitN_cases n p with h1 | h1 <;> simp_all
    have := h p (mem_range.2 p.isLt)
    rw [hb, eqN_eq] at this
    apply (letter_zero_iff k l p).2
    by_contra hne
    simp [hne] at this

/-- `0` iff `labelOf l` and `labelOf l'` agree on `setL n`. -/
def agrN (k n l l' : ℕ) : ℕ := ∑ p ∈ range (Lk k), bitN n p * (1 - eqN (dig k l p) (dig k l' p))

theorem agr_iff (k n l l' : ℕ) :
    (Sh k).Agree ((Sh k).setOf n) ((Sh k).labelOf l) ((Sh k).labelOf l') ↔ agrN k n l l' = 0 := by
  unfold agrN Shape.Agree
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h p hp
    have hp := mem_range.1 hp
    rcases bitN_cases n p with h1 | h1
    · simp [h1]
    · have := (letter_eq_iff k l l' ⟨p, hp⟩).1 (h ⟨p, hp⟩ ((mem_setL (L := (Sh k).L) n ⟨p, hp⟩).2 h1))
      simp [this, eqN_eq]
  · intro h p hp
    have hb := (mem_setL (L := (Sh k).L) n p).1 hp
    have := h p (mem_range.2 p.isLt)
    rw [hb, one_mul, eqN_eq] at this
    apply (letter_eq_iff k l l' p).2
    by_contra hne
    simp [hne] at this

theorem labels_eq (k : ℕ) : (Sh k).labels = (List.range (WidthPlan.W k)).map (Sh k).labelOf := rfl

theorem labelCode_labelOf' (k l : ℕ) (hl : l < WidthPlan.W k) : (Sh k).labelCode ((Sh k).labelOf l) = l :=
  (Sh k).labelCode_labelOf l hl

theorem labelOf_inj (k : ℕ) {l l' : ℕ} (hl : l < WidthPlan.W k) (hl' : l' < WidthPlan.W k)
    (h : (Sh k).labelOf l = (Sh k).labelOf l') : l = l' := by
  rw [← labelCode_labelOf' k l hl, ← labelCode_labelOf' k l' hl', h]

/-! ## Groups -/

/-- The product indices `c · W + l` of the charged groups. -/
def GIL (k : ℕ) : List ℕ :=
  (List.range (nCS k * WidthPlan.W k)).filter fun q =>
    decide (vanN k ((CSi k).getD (q / WidthPlan.W k) 0) (q % WidthPlan.W k) = 0)

theorem setOf_zero (k : ℕ) : (Sh k).setOf 0 = ∅ := by
  ext p; simp [Shape.setOf]

theorem chargedGroups_eq (k : ℕ) : (Sh k).chargedGroups = (GIL k).map fun q =>
    ((Sh k).setOf ((CSi k).getD (q / WidthPlan.W k) 0), (Sh k).labelOf (q % WidthPlan.W k)) := by
  unfold Shape.chargedGroups
  rw [chargedSets_eq, List.flatMap_map, labels_eq]
  have hin : ∀ n : ℕ, (((List.range (WidthPlan.W k)).map (Sh k).labelOf).filter fun a =>
        decide (∀ p ∉ (Sh k).setOf n, a p = 0)).map (fun a => ((Sh k).setOf n, a)) =
      ((List.range (WidthPlan.W k)).filter fun l =>
        decide (∀ p ∉ (Sh k).setOf n, (Sh k).labelOf l p = 0)).map
        fun l => ((Sh k).setOf n, (Sh k).labelOf l) := by
    intro n
    rw [List.filter_map, List.map_map]; rfl
  simp only [hin]
  rw [PlanCanList.flatMap_filter_map_range (CSi k) 0 (WidthPlan.W k)
    (fun n l => decide (∀ p ∉ (Sh k).setOf n, (Sh k).labelOf l p = 0))
    (fun n l => ((Sh k).setOf n, (Sh k).labelOf l))]
  unfold GIL nCS
  congr 1
  exact List.filter_congr fun q _ => decide_eq_decide.2 (van_iff k _ _)

theorem nG_eq (k : ℕ) : nG k = (GIL k).length := by
  rw [nG, cgroups, chargedGroups_eq, List.length_map]

def gq (k g : ℕ) : ℕ := (GIL k).getD g 0
def gJ (k g : ℕ) : ℕ := (CSi k).getD (gq k g / WidthPlan.W k) 0
def gA (k g : ℕ) : ℕ := gq k g % WidthPlan.W k

theorem group_eq (k g : ℕ) (hg : g < nG k) :
    group k g = ((Sh k).setOf (gJ k g), (Sh k).labelOf (gA k g)) := by
  rw [nG_eq] at hg
  unfold group cgroups
  rw [chargedGroups_eq, List.getD_eq_getElem _ _ (by simpa using hg), List.getElem_map]
  unfold gJ gA gq
  rw [List.getD_eq_getElem _ _ hg]

theorem gJ_lt (k g : ℕ) : gJ k g < 2 ^ Lk k := CSi_getD_lt k _

theorem gA_lt (k g : ℕ) : gA k g < WidthPlan.W k := Nat.mod_lt _ (W_pos k)

theorem GIL_lt (k : ℕ) {q : ℕ} (h : q ∈ GIL k) : q < nCS k * WidthPlan.W k :=
  List.mem_range.1 (List.mem_of_mem_filter h)

theorem nG_le (k : ℕ) : nG k ≤ nCS k * WidthPlan.W k := by
  rw [nG_eq]; unfold GIL; exact (List.length_filter_le _ _).trans (by simp)

theorem gq_lt (k g : ℕ) : gq k g < nCS k * WidthPlan.W k + 1 := by
  unfold gq
  by_cases hg : g < (GIL k).length
  · rw [List.getD_eq_getElem _ _ hg]; have := GIL_lt k (List.getElem_mem hg); omega
  · rw [List.getD_eq_default _ _ (by omega)]; omega

/-- The member codes of group `g`. -/
def memL (k g : ℕ) : List ℕ :=
  (List.range (WidthPlan.W k)).filter fun l => decide (agrN k (gJ k g) l (gA k g) = 0)

theorem members_eq (k g : ℕ) (hg : g < nG k) : members k g = (memL k g).map (Sh k).labelOf := by
  unfold members Shape.members
  rw [group_eq k g hg, labels_eq, List.filter_map]
  unfold memL
  congr 1
  exact List.filter_congr fun l _ => decide_eq_decide.2 (agr_iff k _ _ _)

theorem memL_lt (k g : ℕ) {l : ℕ} (h : l ∈ memL k g) : l < WidthPlan.W k :=
  List.mem_range.1 (List.mem_of_mem_filter h)

theorem members_codes (k g : ℕ) (hg : g < nG k) :
    (members k g).map (Sh k).labelCode = memL k g := by
  rw [members_eq k g hg, List.map_map]
  conv_rhs => rw [← List.map_id (memL k g)]
  exact List.map_congr_left fun l hl => labelCode_labelOf' k l (memL_lt k g hl)

theorem members_len (k g : ℕ) (hg : g < nG k) : (members k g).length = (memL k g).length := by
  rw [members_eq k g hg, List.length_map]

theorem memL_len (k g : ℕ) : (memL k g).length ≤ WidthPlan.W k := by
  unfold memL; exact (List.length_filter_le _ _).trans (by simp)

/-! ## The directory -/

theorem idxOf_filter_range (P : ℕ → Bool) {N l : ℕ} (hl : l < N) (hP : P l = true) :
    ((List.range N).filter P).idxOf l = (List.range l).countP P := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge l N with h | h
    · have hm : l ∈ (List.range N).filter P := List.mem_filter.2 ⟨List.mem_range.2 h, hP⟩
      rw [List.idxOf_append_of_mem hm, ih h]
    · obtain rfl : l = N := by omega
      have hm : l ∉ (List.range l).filter P := fun hm => by
        have := List.mem_range.1 (List.mem_of_mem_filter hm); omega
      rw [List.idxOf_append_of_notMem hm, List.countP_eq_length_filter]
      simp [hP]

theorem idxOf_map_inj {α : Type*} [BEq α] [LawfulBEq α] (F : ℕ → α) (N : ℕ)
    (hF : ∀ x y, x < N → y < N → F x = F y → x = y) (M : List ℕ) (hM : ∀ x ∈ M, x < N)
    {l : ℕ} (hl : l < N) : (M.map F).idxOf (F l) = M.idxOf l := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons,
      ih fun y hy => hM y (List.mem_cons_of_mem _ hy)]
    have hx := hM x List.mem_cons_self
    by_cases h : x = l
    · subst h; simp
    · have hFx : F x ≠ F l := fun he => h (hF x l hx hl he)
      rw [show ((F x) == (F l)) = false from by simp [hFx], show (x == l) = false from by simp [h]]

/-- The directory list of label `l`: the groups containing it, with its rank. -/
def dirL (k l : ℕ) : List (ℕ × ℕ) :=
  ((List.range (nG k)).filter fun g => decide (agrN k (gJ k g) l (gA k g) = 0)).map fun g =>
    (g, (List.range l).countP fun l' => decide (agrN k (gJ k g) l' (gA k g) = 0))

theorem zipIdx_eq {α : Type*} (L : List α) (d : α) :
    L.zipIdx = (List.range L.length).map fun i => (L.getD i d, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simpa using h1)]
  simp

theorem refs_eq (k l : ℕ) (hl : l < WidthPlan.W k) :
    ((List.range (nG k)).filterMap fun i =>
      if (Sh k).labelOf l ∈ members k i then
        some (i, (members k i).idxOf ((Sh k).labelOf l)) else none) = dirL k l := by
  unfold dirL
  rw [PlanCanList.map_filter_eq_filterMap]
  refine List.filterMap_congr fun g hg => ?_
  have hg := List.mem_range.1 hg
  have hiff : (Sh k).labelOf l ∈ members k g ↔ agrN k (gJ k g) l (gA k g) = 0 := by
    rw [members_eq k g hg, List.mem_map]
    constructor
    · rintro ⟨l', hl', he⟩
      have := labelOf_inj k (memL_lt k g hl') hl he
      subst this
      exact of_decide_eq_true (List.mem_filter.1 hl').2
    · intro h
      exact ⟨l, List.mem_filter.2 ⟨List.mem_range.2 hl, decide_eq_true h⟩, rfl⟩
  by_cases h : agrN k (gJ k g) l (gA k g) = 0
  · rw [if_pos (hiff.2 h), if_pos (decide_eq_true h), members_eq k g hg,
      idxOf_map_inj _ (WidthPlan.W k) (fun x y hx hy => labelOf_inj k hx hy) _
        (fun x hx => memL_lt k g hx) hl]
    unfold memL
    rw [idxOf_filter_range _ hl (decide_eq_true h)]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg (by simpa using h)]

theorem chargedDirectory_eq (k : ℕ) :
    (Sh k).chargedDirectory = Tape.tab (WidthPlan.W k) fun l => ofList (0, 0) (dirL k l) := by
  unfold Shape.chargedDirectory
  refine PlanCanList.tab_congr fun l hl => ?_
  rw [← refs_eq k l hl]
  show ofList (0, 0) _ = ofList (0, 0) _
  congr 1
  rw [zipIdx_eq _ ((∅ : Finset (Fin (Sh k).L)), (fun _ => 0 : (Sh k).Label)), List.filterMap_map]
  rfl

/-! ## The stage value -/

/-- The scaled coefficient of the set with mask `n`. -/
def coefC (k n : ℕ) : ℂ :=
  ((2 : ℂ) ^ (Lk k - 1))⁻¹ * ((2 : ℂ) ^ pcN (Lk k) n * ((posK k n : ℂ) - (negK k n : ℂ))) *
    ((2 : ℂ) ^ ((WidthPlan.a k + 1) * WidthPlan.f k))⁻¹

theorem coef_eq (k g : ℕ) (hg : g < nG k) :
    ((ChargedMask.coeff (Sh k).r (Sh k).p₀ (group k g).1 : ℚ) : ℂ) /
      (2 : ℂ) ^ ((WidthPlan.a k + 1) * WidthPlan.f k) = coefC k (gJ k g) := by
  rw [group_eq k g hg, coeff_k, coefC]
  push_cast
  rw [div_eq_mul_inv, inv_pow]

/-- The active flags of query `j`. -/
def flagT (k j : ℕ) : Tape ℕ :=
  Tape.tab (2 * (WidthPlan.m k + WidthPlan.a k)) fun q =>
    if q % (WidthPlan.m k + WidthPlan.a k) = j ∨ WidthPlan.m k ≤ q % (WidthPlan.m k + WidthPlan.a k)
    then 1 else 0

/-- The numeric form of the stage value. -/
def chargedN (k : ℕ) : TCharged.T :=
  (Tape.tab (nG k) fun g => ((memL k g).length, coefC k (gJ k g), ofList 0 (memL k g)),
    Tape.tab (WidthPlan.m k) (flagT k),
    Tape.tab (WidthPlan.W k) fun l => ofList (0, 0) (dirL k l))

theorem charged_eq (k : ℕ) : charged k = chargedN k := by
  unfold charged chargedN
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · refine PlanCanList.tab_congr fun g hg => ?_
    rw [members_len k g hg, coef_eq k g hg, members_codes k g hg]
  · refine PlanCanList.tab_congr fun j hj => ?_
    rw [dif_pos hj]; rfl
  · exact chargedDirectory_eq k

end

end Cube.PlanStageCharged


