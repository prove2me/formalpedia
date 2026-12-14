-- Prove2me | Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
-- name    : DSubmissionCubePlanStageCodesEnc
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:07:10.4736+00:00
-- url     : https://prove2.me/theorems/4ae9137e-0ea9-5744-a14f-9fa7893a9dd8
-- title:
--   D module Submission.Cube.PlanStageCodesEnc
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_18.hex_3d.Def_DSubmissionMultiscalePlanStageCodesRAM
import Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
import Definitions.hex_1d.hex_14.Def_DSubmissionCubePlanStageParams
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

/-! # Stage A1 (codes), the concrete encodings

Cube port of `Multiscale/PlanStageCodesEnc.lean` (credit to its authors).

Every object of the `codes` stage as a function of the width `k` and of numbers only:

* positions read from the parameter tapes: `rL`, `blkL` (zero past `L`), offsets `offL`,
  out offsets `outL`, label digits `dig`, block sizes `sizeN`;
* the cover relations on codes: `formF` (form tuple code `c` separates the difference word
  code `z`) and `flipF` (flip mask `φ` is admissible for the item code
  `κ + 2^L·δ`), with `formF_code` / `flipF_code`;
* candidate and item code lists as mixed-radix enumerations (`formC`, `formI`, `flipC`,
  `flipI`), equal to the encoded `BanksGreedy` lists (`formCands_map` …);
* `formB`/`flipB`, the greedy covers on codes, equal to the encoded banks (`forms_map`,
  `flips_map`), and `codes_eq : PlannerSpec.codes k = codesN k`;
* size bounds, all below `W k ^ 2`. -/

namespace Cube.PlanStageCodes
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.PlanCanList (ofList)
open Cube.PlannerSpec (Sh Bk)
open Multiscale.PlannerSpec (flipCode finTab)

/-! ## Word arithmetic -/

def eqN (a b : ℕ) : ℕ := (1 - if a < b then 1 else 0) * (1 - if b < a then 1 else 0)

theorem eqN_eq (a b : ℕ) : eqN a b = if a = b then 1 else 0 := by
  unfold eqN; split_ifs <;> omega

theorem eqN_le (a b : ℕ) : eqN a b ≤ 1 := by rw [eqN_eq]; split_ifs <;> omega

theorem eqN_ne_zero (a b : ℕ) : eqN a b ≠ 0 ↔ a = b := by rw [eqN_eq]; split_ifs <;> simp_all

def bitN (x p : ℕ) : ℕ := x / 2 ^ p % 2

theorem bitN_le (x p : ℕ) : bitN x p ≤ 1 := by unfold bitN; omega

/-- Parity of the bitwise product of the low `r` bits. -/
def pdot (r x y : ℕ) : ℕ := (∑ j ∈ range r, bitN x j * bitN y j) % 2

theorem sum_ite_lt (g : ℕ → ℕ) : ∀ n p : ℕ, p ≤ n →
    ∑ q ∈ range n, (if q < p then g q else 0) = ∑ q ∈ range p, g q
  | 0, p, h => by obtain rfl : p = 0 := by omega
                  rfl
  | n + 1, p, h => by
    rcases Nat.lt_or_ge n p with hp | hp
    · obtain rfl : p = n + 1 := by omega
      exact sum_congr rfl fun q hq => if_pos (mem_range.1 hq)
    · rw [sum_range_succ, if_neg (by omega), add_zero, sum_ite_lt g n p hp]

/-- A cardinality over `Fin L` as a sum of indicator words over `range L`. -/
theorem card_eq_sum {L : ℕ} (P : Fin L → Prop) [DecidablePred P] (g : ℕ → ℕ)
    (hg : ∀ p : Fin L, g p = if P p then 1 else 0) :
    (univ.filter P).card = ∑ p ∈ range L, g p := by
  rw [card_filter, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun p _ => (hg p).symm

theorem sum_range_eq_zero (L : ℕ) (g : ℕ → ℕ) :
    ∑ p ∈ range L, g p = 0 ↔ ∀ p : Fin L, g p = 0 := by
  rw [sum_eq_zero_iff]
  exact ⟨fun h p => h p (mem_range.2 p.2), fun h p hp => h ⟨p, mem_range.1 hp⟩⟩

theorem zmod2_val_one (x : F) : x.val = if x = 1 then 1 else 0 := by revert x; decide
theorem zmod2_val_zero (x : F) : x.val = if x = 0 then 0 else 1 := by revert x; decide

/-! ## Reading the shape off the parameters -/

section Shape
open Cube.PlanStageParams Cube.PlanPortFacts
open Cube.PlannerSpec (params rN blkN)

def rL (k p : ℕ) : ℕ := if p < Policy.L k then rN k p else 0
def blkL (k p : ℕ) : ℕ := if p < Policy.L k then blkN k p else 0
def offL (k p : ℕ) : ℕ := ∑ q ∈ range p, rL k q
def outL (k p : ℕ) : ℕ := ∑ q ∈ range p, (2 ^ rL k q - 1)
/-- Digit `p` of a label code. -/
def dig (k c p : ℕ) : ℕ := c / 2 ^ offL k p % 2 ^ rL k p
def sizeN (k i : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), eqN (blkL k p) i

theorem rL_look (k p : ℕ) : (params k).2.1.2.2.2.2.look p 0 = rL k p := by
  rw [params_r, Tape.look_tab]; rfl

theorem blkL_look (k p : ℕ) : (params k).2.1.2.2.2.1.look p 0 = blkL k p := by
  rw [params_blk, Tape.look_tab]; rfl

theorem rL_eq (k : ℕ) (p : Fin (Sh k).L) : rL k p = (Sh k).r p := by
  unfold rL; rw [if_pos (show (p : ℕ) < Policy.L k from p.2)]; exact rN_eq k p

theorem blkL_eq (k : ℕ) (p : Fin (Sh k).L) : blkL k p = (Sh k).blk p := by
  unfold blkL; rw [if_pos (show (p : ℕ) < Policy.L k from p.2)]; exact blkN_eq k p

theorem sum_fin_lt (k : ℕ) (g : Fin (Sh k).L → ℕ) (g' : ℕ → ℕ) (hg : ∀ q : Fin (Sh k).L, g q = g' q)
    (p : Fin (Sh k).L) :
    ∑ q ∈ univ.filter (fun q : Fin (Sh k).L => q < p), g q = ∑ q ∈ range p, g' q := by
  rw [sum_filter, ← sum_ite_lt g' (Sh k).L p p.2.le, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun q _ => ?_
  rw [hg q]; rfl

theorem offL_eq (k : ℕ) (p : Fin (Sh k).L) : offL k p = (Sh k).off p :=
  (sum_fin_lt k (Sh k).r (rL k) (fun q => (rL_eq k q).symm) p).symm

theorem outL_eq (k : ℕ) (p : Fin (Sh k).L) : outL k p = (Sh k).outOffset p :=
  (sum_fin_lt k (fun q => 2 ^ (Sh k).r q - 1) (fun q => 2 ^ rL k q - 1)
    (fun q => by rw [rL_eq]) p).symm

theorem size_eq (k i : ℕ) : (Sh k).size i = sizeN k i :=
  card_eq_sum (L := (Sh k).L) _ _ fun p => by rw [eqN_eq, blkL_eq]

theorem dig_code (k : ℕ) (v : (Sh k).Label) (p : Fin (Sh k).L) :
    dig k ((Sh k).labelCode v) p = (bits ((Sh k).r p)).loc (v p) := by
  have h := congrArg (fun u : (Sh k).Label => (bits ((Sh k).r p)).loc (u p))
    ((Sh k).labelOf_labelCode v)
  simp only [Shape.labelOf, RAM.bitsOf_loc] at h
  rw [dig, rL_eq, offL_eq]; exact h

theorem labelBits_eq' (k : ℕ) : WidthPlan.labelBits k = ∑ q ∈ range (Policy.L k), rL k q := by
  rw [labelBits_eq]
  exact sum_congr rfl fun q hq => by rw [rL, if_pos (mem_range.1 hq)]

theorem offL_le (k p : ℕ) : offL k p ≤ WidthPlan.labelBits k := by
  rw [labelBits_eq', offL]
  rcases Nat.lt_or_ge p (Policy.L k) with h | h
  · exact sum_le_sum_of_subset (range_subset_range.2 h.le)
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have : ∑ q ∈ Ico (Policy.L k) p, rL k q = 0 :=
      sum_eq_zero fun q hq => by rw [rL, if_neg (by simp at hq; omega)]
    omega

theorem rL_le (k p : ℕ) : rL k p ≤ WidthPlan.labelBits k := by
  rw [labelBits_eq']
  by_cases h : p < Policy.L k
  · exact single_le_sum (f := rL k) (fun _ _ => Nat.zero_le _) (mem_range.2 h)
  · rw [rL, if_neg h]; exact Nat.zero_le _

theorem L_le_labelBits (k : ℕ) : Policy.L k ≤ WidthPlan.labelBits k := by
  rw [labelBits_eq']
  calc Policy.L k = ∑ q ∈ range (Policy.L k), 1 := by simp
    _ ≤ _ := sum_le_sum fun q hq => by
      have h := mem_range.1 hq
      rw [rL, if_pos h, rN_eq k ⟨q, h⟩]; exact WidthPlan.r_pos k _

theorem blkL_lt (k p : ℕ) : blkL k p ≤ Policy.d k := by
  unfold blkL; split_ifs with h
  · exact (blkN_lt k p h).le
  · exact Nat.zero_le _

theorem sizeN_le (k i : ℕ) : sizeN k i ≤ Policy.L k := by
  unfold sizeN
  calc _ ≤ ∑ q ∈ range (Policy.L k), 1 := sum_le_sum fun q _ => eqN_le _ _
    _ = Policy.L k := by simp

end Shape

/-! ## The cover relations on codes -/

theorem pdot_loc {r : ℕ} (x y : Space (Fin r)) :
    pdot r ((bits r).loc x) ((bits r).loc y) = (dot x y).val := by
  have h1 : ∀ (z : Space (Fin r)) (i : Fin r), bitN ((bits r).loc z) i = (z i).val :=
    fun z i => bits_div r z i
  have e : dot x y = ((∑ i : Fin r, (x i).val * (y i).val : ℕ) : F) := by
    unfold dot; push_cast; simp [ZMod.natCast_val, ZMod.cast_id]
  rw [e, ZMod.val_natCast, pdot,
    ← Fin.sum_univ_eq_sum_range (fun j => bitN ((bits r).loc x) j * bitN ((bits r).loc y) j)]
  simp only [h1]

theorem pdot_lt (r x y : ℕ) : pdot r x y < 2 := by unfold pdot; omega

theorem loc_pos_iff {r : ℕ} (x : Space (Fin r)) : 0 < (bits r).loc x ↔ x ≠ 0 := by
  constructor
  · rintro h rfl; rw [ChartDigits.loc_zero] at h; omega
  · exact fun h => Shape.loc_pos x h

/-- Support size of a label code. -/
def formSz (k c : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), if 0 < dig k c p then 1 else 0

/-- A form tuple code separates a difference word code on its support. -/
def formF (k c z : ℕ) : ℕ :=
  if (∑ p ∈ range (Policy.L k), (if 0 < dig k z p then 1 else 0) *
      (if pdot (rL k p) (dig k c p) (dig k z p) < 1 then 1 else 0)) < 1 then 1 else 0

theorem formSz_code (k : ℕ) (z : (Sh k).Label) :
    formSz k ((Sh k).labelCode z) = (univ.filter fun p => z p ≠ 0).card :=
  (card_eq_sum (L := (Sh k).L) _ _ fun p => by rw [dig_code]; simp only [loc_pos_iff]).symm

theorem formF_code (k : ℕ) (ℓ z : (Sh k).Label) :
    decide (formF k ((Sh k).labelCode ℓ) ((Sh k).labelCode z) ≠ 0) = Shape.formCovers ℓ z := by
  unfold formF Shape.formCovers
  apply decide_eq_decide.2
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp, Nat.lt_one_iff]
  simp only [one_ne_zero, not_false_eq_true, and_true]
  refine (sum_range_eq_zero (Sh k).L _).trans (forall_congr' fun p => ?_)
  rw [dig_code, dig_code, rL_eq, pdot_loc]
  have h2 : ∀ x : F, x.val < 1 ↔ x ≠ 1 := by decide
  simp only [loc_pos_iff, h2]
  by_cases hz : z p = 0 <;> by_cases hd : dot (ℓ p) (z p) = 1 <;> simp [hz, hd]

theorem flipCode_eq {L : ℕ} (φ : Fin L → F) : flipCode φ = (bits L).loc φ := by
  rw [bits_loc]; rfl

theorem flipCode_lt {L : ℕ} (φ : Fin L → F) : flipCode φ < 2 ^ L := by
  rw [flipCode_eq]; exact (bits L).bd φ

theorem bitN_flip {L : ℕ} (φ : Fin L → F) (p : Fin L) : bitN (flipCode φ) p = (φ p).val := by
  rw [flipCode_eq]; exact bits_div L φ p

/-- `flipA = 0`: every difference position of the block is red. `flipR`: the red common
positions of the block. `flipD`: the difference positions of the block. -/
def flipA (k i φ κ δ : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * bitN δ p * ((bitN κ p + bitN φ p) % 2)
def flipR (k i φ κ δ : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * (1 - bitN δ p) * (1 - (bitN κ p + bitN φ p) % 2)
def flipD (k i δ : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * bitN δ p

/-- A flip mask is admissible for the item code `κ + 2^L·δ`. -/
def flipF (k i φ x : ℕ) : ℕ :=
  (if flipA k i φ (x % 2 ^ Policy.L k) (x / 2 ^ Policy.L k) < 1 then 1 else 0) *
    eqN (flipR k i φ (x % 2 ^ Policy.L k) (x / 2 ^ Policy.L k))
      ((sizeN k i - flipD k i (x / 2 ^ Policy.L k)) / 2)

/-- The item code of a flip item. -/
def itemCode {L : ℕ} (x : (Fin L → F) × (Fin L → F)) : ℕ := flipCode x.1 + 2 ^ L * flipCode x.2

theorem itemCode_mod {L : ℕ} (x : (Fin L → F) × (Fin L → F)) : itemCode x % 2 ^ L = flipCode x.1 := by
  unfold itemCode; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (flipCode_lt _)]

theorem itemCode_div {L : ℕ} (x : (Fin L → F) × (Fin L → F)) : itemCode x / 2 ^ L = flipCode x.2 := by
  unfold itemCode
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt (flipCode_lt _), zero_add]

theorem flipD_code (k i : ℕ) (δ : Fin (Sh k).L → F) :
    flipD k i (flipCode δ) = ((Sh k).block i |>.filter fun p => δ p = 1).card := by
  unfold Shape.block; rw [filter_filter]
  exact (card_eq_sum (L := (Sh k).L) _ _ fun p => by
    rw [eqN_eq, blkL_eq, bitN_flip, zmod2_val_one]; split_ifs <;> simp_all).symm

theorem flipF_code (k i : ℕ) (φ : Fin (Sh k).L → F) (x : (Fin (Sh k).L → F) × (Fin (Sh k).L → F)) :
    decide (flipF k i (flipCode φ) (itemCode x) ≠ 0) = (Sh k).flipCovers i φ x := by
  obtain ⟨κ, δ⟩ := x
  have hm := itemCode_mod (κ, δ)
  have hd := itemCode_div (κ, δ)
  have hL : Policy.L k = (Sh k).L := rfl
  unfold flipF Shape.flipCovers
  rw [hL, hm, hd]
  apply decide_eq_decide.2
  have hA : flipA k i (flipCode φ) (flipCode κ) (flipCode δ) =
      (univ.filter fun p : Fin (Sh k).L => (Sh k).blk p = i ∧ δ p = 1 ∧ κ p + φ p ≠ 0).card := by
    refine (card_eq_sum (L := (Sh k).L) _ _ fun p => ?_).symm
    rw [eqN_eq, blkL_eq, bitN_flip, bitN_flip, bitN_flip, ← ZMod.val_add, zmod2_val_one,
      zmod2_val_zero]
    split_ifs <;> simp_all
  have hR : flipR k i (flipCode φ) (flipCode κ) (flipCode δ) =
      ((Sh k).block i |>.filter fun p => δ p ≠ 1 ∧ κ p + φ p = 0).card := by
    unfold Shape.block; rw [filter_filter]
    refine (card_eq_sum (L := (Sh k).L) _ _ fun p => ?_).symm
    rw [eqN_eq, blkL_eq, bitN_flip, bitN_flip, bitN_flip, ← ZMod.val_add, zmod2_val_one,
      zmod2_val_zero]
    split_ifs <;> simp_all
  have hite : ∀ n : ℕ, ((if n < 1 then 1 else 0) ≠ 0) ↔ n = 0 := by
    intro n; split_ifs <;> omega
  rw [hA, hR, flipD_code, ← size_eq, mul_ne_zero_iff, eqN_ne_zero, hite, card_eq_zero,
    filter_eq_empty_iff]
  refine and_congr ?_ Iff.rfl
  simp [Shape.block]

end Cube.PlanStageCodes


