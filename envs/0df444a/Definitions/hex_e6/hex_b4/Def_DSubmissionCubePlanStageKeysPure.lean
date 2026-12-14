-- Prove2me | Definitions.hex_e6.hex_b4.Def_DSubmissionCubePlanStageKeysPure
-- name    : DSubmissionCubePlanStageKeysPure
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:18:29.218595+00:00
-- url     : https://prove2.me/theorems/e6b4f24f-ddbc-566b-ac75-2383b637a2ed
-- title:
--   D module Submission.Cube.PlanStageKeysPure
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_40.hex_bc.Def_DSubmissionCubePlanPortFacts
import Definitions.hex_52.hex_c0.Def_DSubmissionCubePlanStageCodesTapes
import Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_6f.hex_a5.Def_DSubmissionMultiscalePlanCanList
import Definitions.hex_18.hex_3d.Def_DSubmissionMultiscalePlanStageCodesRAM
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # Stage A2 (keys), pure part: the key table on numbers

Cube port of `Multiscale/PlanStageKeysPure.lean` (credit to its authors).

* `maskCode_wbit`, `maskCode_lt`: the read-back of position masks (statements of
  `PlannerSpec.maskCode_wbit` / `maskCode_lt`).
* Every field of a key `sig v w` as a word function of the label codes `c₁, c₂` of `v, w`
  (`v = labelOf c₁`): difference indicator `nq`, `maskN`, `cardN`, `commonN`, `ellN`, `locN`,
  the first separating form `formIdxN` (a search over the stored form bank of `codes`, with
  separation read off parities `sepN`), the first admissible flip `flipIdxN` (`admN`), and
  the colouring and order tables.
* `keyEqN`: equality of keys read off the encodings (`keyEqN_iff`).
* `keys_eq`: the realized keys are a filter of the index range of the odd pair codes
  `PL` (`dedup_eq_filter_range`, the covering of the greedy banks makes `Covered` trivial),
  and `keyTab_eq : keyTab k = keyTabN k`. -/

namespace Cube.PlanStageKeys
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.PlanCanList (ofList)
open Cube.PlannerSpec (Sh Bk)
open Multiscale.PlannerSpec (flipCode finTab maskCode)
open Cube.PlanStageCodes

noncomputable section

/-! ## Masks -/

theorem maskCode_eq_flipCode {L : ℕ} (D : Finset (Fin L)) :
    maskCode D = flipCode (fun p => if p ∈ D then (1 : F) else 0) := by
  unfold maskCode flipCode
  rw [← sum_filter_add_sum_filter_not univ (fun p => p ∈ D)]
  have h1 : ∑ x ∈ univ.filter (fun p => p ∈ D), ((if x ∈ D then (1 : F) else 0).val * 2 ^ x.val) =
      ∑ x ∈ D, 2 ^ x.val := by
    rw [show univ.filter (fun p => p ∈ D) = D by ext; simp]
    exact sum_congr rfl fun x hx => by rw [if_pos hx]; simp [ZMod.val_one]
  have h2 : ∑ x ∈ univ.filter (fun p => p ∉ D), ((if x ∈ D then (1 : F) else 0).val * 2 ^ x.val) = 0 :=
    sum_eq_zero fun x hx => by
      rw [mem_filter] at hx; rw [if_neg hx.2]; simp
  rw [h1, h2, add_zero]

/-- A2 (read-back used by B1, B2, C2): the mask code determines membership bitwise. -/
theorem maskCode_wbit {L : ℕ} (D : Finset (Fin L)) (q : Fin L) :
    q ∈ D ↔ ChartDigits.wbit (maskCode D) q.val = 1 := by
  have h := bitN_flip (fun p => if p ∈ D then (1 : F) else 0) q
  rw [← maskCode_eq_flipCode] at h
  show q ∈ D ↔ bitN (maskCode D) q.val = 1
  rw [h]
  by_cases hq : q ∈ D <;> simp [hq, ZMod.val_one]

theorem maskCode_lt {L : ℕ} (D : Finset (Fin L)) : maskCode D < 2 ^ L := by
  rw [maskCode_eq_flipCode]; exact flipCode_lt _

theorem maskCode_inj {L : ℕ} {D D' : Finset (Fin L)} (h : maskCode D = maskCode D') : D = D' := by
  ext q; rw [maskCode_wbit, maskCode_wbit, h]

/-! ## Digits of label codes -/

/-- The label of a code. -/
abbrev V (k c : ℕ) : (Sh k).Label := (Sh k).labelOf c

theorem dig_labelOf (k c : ℕ) (p : Fin (Sh k).L) :
    dig k c p = (bits ((Sh k).r p)).loc (V k c p) := by
  simp only [V, Shape.labelOf, RAM.bitsOf_loc]
  rw [dig, rL_eq, offL_eq]

theorem labelCode_zero (k : ℕ) : (Sh k).labelCode 0 = 0 := by
  unfold Shape.labelCode
  exact sum_eq_zero fun p _ => by
    rw [show (0 : (Sh k).Label) p = (0 : Space (Fin ((Sh k).r p))) from rfl, ChartDigits.loc_zero,
      zero_mul]

theorem flipCode_zero (L : ℕ) : flipCode (0 : Fin L → F) = 0 := by
  unfold flipCode; simp

theorem loc_eq_iff {r : ℕ} (x y : Space (Fin r)) : (bits r).loc x = (bits r).loc y ↔ x = y :=
  (bits r).inj.eq_iff

/-- Difference indicator of two label codes at position `p`. -/
def nq (k c₁ c₂ p : ℕ) : ℕ := 1 - eqN (dig k c₁ p) (dig k c₂ p)

theorem nq_le (k c₁ c₂ p : ℕ) : nq k c₁ c₂ p ≤ 1 := by unfold nq; omega

theorem nq_eq (k c₁ c₂ : ℕ) (p : Fin (Sh k).L) :
    nq k c₁ c₂ p = if p ∈ (Sh k).diff (V k c₁) (V k c₂) then 1 else 0 := by
  unfold nq
  rw [eqN_eq, dig_labelOf, dig_labelOf]
  simp only [loc_eq_iff, Shape.diff, mem_filter, mem_univ, true_and]
  split_ifs <;> simp_all

theorem nq_ne_zero (k c₁ c₂ : ℕ) (p : Fin (Sh k).L) :
    nq k c₁ c₂ p ≠ 0 ↔ p ∈ (Sh k).diff (V k c₁) (V k c₂) := by
  rw [nq_eq]; split_ifs with h <;> simp [h]

/-- A sum over the difference set as a sum of indicator words. -/
theorem sum_diff (k c₁ c₂ : ℕ) (g : ℕ → ℕ) :
    ∑ p ∈ (Sh k).diff (V k c₁) (V k c₂), g p.val =
      ∑ p ∈ range (Policy.L k), nq k c₁ c₂ p * g p := by
  rw [show Policy.L k = (Sh k).L from rfl,
    ← Fin.sum_univ_eq_sum_range (fun p => nq k c₁ c₂ p * g p)]
  simp only [nq_eq, ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter]

/-- Mask code of the difference set. -/
def maskN (k c₁ c₂ : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), nq k c₁ c₂ p * 2 ^ p

theorem maskN_eq (k c₁ c₂ : ℕ) : maskN k c₁ c₂ = maskCode ((Sh k).diff (V k c₁) (V k c₂)) := by
  unfold maskN maskCode; rw [sum_diff k c₁ c₂ fun p => 2 ^ p]

/-- Size of the difference set. -/
def cardN (k c₁ c₂ : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), nq k c₁ c₂ p

theorem cardN_eq (k c₁ c₂ : ℕ) : cardN k c₁ c₂ = ((Sh k).diff (V k c₁) (V k c₂)).card := by
  have := sum_diff k c₁ c₂ fun _ => 1
  simp only [mul_one] at this
  rw [cardN, ← this, card_eq_sum_ones]

theorem cardN_le (k c₁ c₂ : ℕ) : cardN k c₁ c₂ ≤ Policy.L k :=
  sum_le_of_le_one _ _ fun p => nq_le _ _ _ _

/-- Coordinate bits `ell` of the key. -/
def ellN (k c₁ c₂ : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), nq k c₁ c₂ p * (rL k p - 1)

/-- Local difference size in block `i`. -/
def locN (k c₁ c₂ i : ℕ) : ℕ := ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * nq k c₁ c₂ p

theorem locN_eq (k c₁ c₂ i : ℕ) :
    locN k c₁ c₂ i = ((Sh k).localDiff (V k c₁) (V k c₂) i).card := by
  have h := card_eq_sum (L := (Sh k).L) (fun p => p ∈ (Sh k).localDiff (V k c₁) (V k c₂) i)
    (fun p => eqN (blkL k p) i * nq k c₁ c₂ p) fun p => by
      rw [eqN_eq, blkL_eq, nq_eq]
      simp only [Shape.mem_localDiff, Shape.diff, mem_filter, mem_univ, true_and]
      split_ifs <;> simp_all
  rw [show univ.filter (fun p => p ∈ (Sh k).localDiff (V k c₁) (V k c₂) i) =
      (Sh k).localDiff (V k c₁) (V k c₂) i by ext; simp] at h
  exact h.symm

theorem locN_le (k c₁ c₂ i : ℕ) : locN k c₁ c₂ i ≤ Policy.L k :=
  sum_le_of_le_one _ _ fun p => (Nat.mul_le_mul (eqN_le _ _) (nq_le _ _ _ _)).trans (by norm_num)

theorem locN_le_size (k c₁ c₂ i : ℕ) : locN k c₁ c₂ i ≤ sizeN k i :=
  sum_le_sum fun p _ => (Nat.mul_le_mul_left _ (nq_le _ _ _ _)).trans (by simp)

/-- Code of the common letters (zero on the difference set). -/
def commonN (k c₁ c₂ : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), (1 - nq k c₁ c₂ p) * dig k c₁ p * 2 ^ offL k p

/-- Offset of position `p` in the local label. -/
def dOffN (k c₁ c₂ p : ℕ) : ℕ := ∑ q ∈ range p, nq k c₁ c₂ q * (rL k q - 1)

/-! ## The bank lists of `codes` -/

/-- The stored form bank (label codes). -/
def FL (k i s : ℕ) : List ℕ := ((Bk k).forms i s).map (Sh k).labelCode
/-- The stored flip bank (bit masks). -/
def GLs (k i s : ℕ) : List ℕ := ((Bk k).flips i s).map flipCode

theorem FL_getD (k i s j : ℕ) :
    (FL k i s).getD j 0 = (Sh k).labelCode (((Bk k).forms i s).getD j 0) := by
  rw [FL, ← labelCode_zero k, List.getD_map]

theorem GLs_getD (k i s j : ℕ) :
    (GLs k i s).getD j 0 = flipCode (((Bk k).flips i s).getD j 0) := by
  rw [GLs, ← flipCode_zero, List.getD_map]

/-! ## Separation and admissibility on codes -/

/-- Zero iff the form code `l` separates the pair on its block-`i` difference set. -/
def sepN (k l c₁ c₂ i : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * nq k c₁ c₂ p *
    (1 - (pdot (rL k p) (dig k l p) (dig k c₁ p) + pdot (rL k p) (dig k l p) (dig k c₂ p)) % 2)

theorem zmod2_cases (x : F) : x = 0 ∨ x = 1 := by revert x; decide

theorem sepN_iff (k c₁ c₂ i : ℕ) (ℓ : ∀ p : Fin (Sh k).L, (Sh k).Letter p) :
    sepN k ((Sh k).labelCode ℓ) c₁ c₂ i = 0 ↔
      (Sh k).Separates ℓ ((Sh k).localDiff (V k c₁) (V k c₂) i) (V k c₁) (V k c₂) := by
  have hv1 : (1 : F).val = 1 := rfl
  have hv0 : (0 : F).val = 0 := rfl
  unfold sepN Shape.Separates
  rw [show Policy.L k = (Sh k).L from rfl, sum_range_eq_zero]
  refine forall_congr' fun p => ?_
  rw [eqN_eq, blkL_eq, nq_eq, rL_eq, dig_code, dig_labelOf, dig_labelOf, pdot_loc, pdot_loc,
    ← ZMod.val_add, ← dot_add_right, Shape.mem_localDiff]
  simp only [Shape.diff, mem_filter, mem_univ, true_and]
  rcases zmod2_cases (dot (ℓ p) (V k c₁ p + V k c₂ p)) with h | h <;>
    by_cases h1 : (Sh k).blk p = i <;> by_cases h2 : V k c₁ p ≠ V k c₂ p <;> simp_all

/-- Colour bit of position `p` of the source under form code `l` and flip mask `φ`. -/
def colN (k l φ c₁ p : ℕ) : ℕ := (pdot (rL k p) (dig k l p) (dig k c₁ p) + bitN φ p) % 2

def admA (k l φ c₁ c₂ i : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * nq k c₁ c₂ p * colN k l φ c₁ p
def admR (k l φ c₁ c₂ i : ℕ) : ℕ :=
  ∑ p ∈ range (Policy.L k), eqN (blkL k p) i * (1 - nq k c₁ c₂ p) * (1 - colN k l φ c₁ p)

/-- Nonzero iff the flip mask `φ` is admissible for the source under form code `l`. -/
def admN (k φ l c₁ c₂ i : ℕ) : ℕ :=
  (if admA k l φ c₁ c₂ i < 1 then 1 else 0) *
    eqN (admR k l φ c₁ c₂ i) ((sizeN k i - locN k c₁ c₂ i) / 2)

theorem colN_eq (k c₁ : ℕ) (ℓ : ∀ p : Fin (Sh k).L, (Sh k).Letter p) (φ : Fin (Sh k).L → F)
    (p : Fin (Sh k).L) :
    colN k ((Sh k).labelCode ℓ) (flipCode φ) c₁ p =
      (Shape.Colouring.colour ⟨ℓ, φ⟩ p (V k c₁ p)).val := by
  unfold colN Shape.Colouring.colour
  rw [rL_eq, dig_code, dig_labelOf, pdot_loc, bitN_flip, ← ZMod.val_add]

theorem admN_iff (k c₁ c₂ i : ℕ) (ℓ : ∀ p : Fin (Sh k).L, (Sh k).Letter p) (φ : Fin (Sh k).L → F) :
    admN k (flipCode φ) ((Sh k).labelCode ℓ) c₁ c₂ i ≠ 0 ↔
      (Sh k).Admissible i ℓ φ ((Sh k).localDiff (V k c₁) (V k c₂) i) (V k c₁) := by
  have hv1 : (1 : F).val = 1 := rfl
  have hv0 : (0 : F).val = 0 := rfl
  have hA : admA k ((Sh k).labelCode ℓ) (flipCode φ) c₁ c₂ i = 0 ↔
      ∀ p ∈ (Sh k).localDiff (V k c₁) (V k c₂) i,
        Shape.Colouring.colour ⟨ℓ, φ⟩ p (V k c₁ p) = 0 := by
    unfold admA
    rw [show Policy.L k = (Sh k).L from rfl, sum_range_eq_zero]
    refine forall_congr' fun p => ?_
    rw [eqN_eq, blkL_eq, nq_eq, colN_eq, Shape.mem_localDiff]
    simp only [Shape.diff, mem_filter, mem_univ, true_and]
    rcases zmod2_cases (Shape.Colouring.colour ⟨ℓ, φ⟩ p (V k c₁ p)) with h | h <;>
      by_cases h1 : (Sh k).blk p = i <;> by_cases h2 : V k c₁ p ≠ V k c₂ p <;> simp_all
  have hR : admR k ((Sh k).labelCode ℓ) (flipCode φ) c₁ c₂ i =
      (((Sh k).block i \ (Sh k).localDiff (V k c₁) (V k c₂) i).filter fun p =>
        Shape.Colouring.colour ⟨ℓ, φ⟩ p (V k c₁ p) = 0).card := by
    refine (card_eq_sum (L := (Sh k).L) (fun p => p ∈ (((Sh k).block i \
      (Sh k).localDiff (V k c₁) (V k c₂) i).filter fun p =>
        Shape.Colouring.colour ⟨ℓ, φ⟩ p (V k c₁ p) = 0)) _ fun p => ?_).symm.trans ?_
    · rw [eqN_eq, blkL_eq, nq_eq, colN_eq]
      simp only [mem_filter, mem_sdiff, Shape.mem_localDiff, Shape.block, mem_univ, true_and,
        Shape.diff]
      rcases zmod2_cases (Shape.Colouring.colour ⟨ℓ, φ⟩ p (V k c₁ p)) with h | h <;>
        by_cases h1 : (Sh k).blk p = i <;> by_cases h2 : V k c₁ p ≠ V k c₂ p <;> simp_all
    · congr 1; ext p; simp
  have hite : ∀ n : ℕ, ((if n < 1 then 1 else 0) ≠ 0) ↔ n = 0 := by
    intro n; split_ifs <;> omega
  unfold admN Shape.Admissible Shape.target
  rw [mul_ne_zero_iff, hite, eqN_ne_zero, hA, hR, locN_eq, ← size_eq]

/-! ## First form and first flip -/

theorem find?_range_congr {n : ℕ} {P Q : ℕ → Bool} (h : ∀ j, j < n → P j = Q j) :
    (List.range n).find? P = (List.range n).find? Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PlanCanList.find?_range_succ, PlanCanList.find?_range_succ,
      ih (fun j hj => h j (by omega)), h n (by omega)]

/-- The size index `s` of block `i`. -/
abbrev sOf (k c₁ c₂ i : ℕ) : ℕ := locN k c₁ c₂ i

/-- Index of the first separating form tuple of block `i`. -/
def formIdxN (k c₁ c₂ i : ℕ) : ℕ :=
  ((List.range (FL k i (sOf k c₁ c₂ i)).length).find? fun j =>
    decide (sepN k ((FL k i (sOf k c₁ c₂ i)).getD j 0) c₁ c₂ i = 0)).getD 0

theorem formIdxN_eq (k c₁ c₂ i : ℕ) :
    formIdxN k c₁ c₂ i = ((Bk k).firstForm (V k c₁) (V k c₂) i).getD 0 := by
  unfold formIdxN Shape.Banks.firstForm
  simp only [sOf, locN_eq]
  rw [PlanCanList.findIdx?_eq_find?_range _ _ 0, FL, List.length_map]
  congr 1
  refine find?_range_congr fun j _ => ?_
  rw [← FL, FL_getD, decide_eq_decide, ← locN_eq, sepN_iff, locN_eq]

/-- Code of the selected form tuple of block `i`. -/
def formCodeN (k c₁ c₂ i : ℕ) : ℕ := (FL k i (sOf k c₁ c₂ i)).getD (formIdxN k c₁ c₂ i) 0

/-- Index of the first admissible flip of block `i`. -/
def flipIdxN (k c₁ c₂ i : ℕ) : ℕ :=
  ((List.range (GLs k i (sOf k c₁ c₂ i)).length).find? fun j =>
    decide (admN k ((GLs k i (sOf k c₁ c₂ i)).getD j 0) (formCodeN k c₁ c₂ i) c₁ c₂ i ≠ 0)).getD 0

theorem flipIdxN_eq (k c₁ c₂ i : ℕ) :
    flipIdxN k c₁ c₂ i = ((Bk k).firstFlip ((Bk k).formAt i
      ((Sh k).localDiff (V k c₁) (V k c₂) i).card (((Bk k).firstForm (V k c₁) (V k c₂) i).getD 0))
      (V k c₁) ((Sh k).localDiff (V k c₁) (V k c₂) i) i).getD 0 := by
  unfold flipIdxN Shape.Banks.firstFlip
  rw [PlanCanList.findIdx?_eq_find?_range _ _ 0, GLs, List.length_map]
  simp only [sOf, locN_eq]
  congr 1
  refine find?_range_congr fun j _ => ?_
  rw [← GLs, GLs_getD, formCodeN, decide_eq_decide]
  simp only [sOf, locN_eq]
  rw [FL_getD, formIdxN_eq, ← locN_eq, admN_iff, locN_eq]
  rfl

/-! ## Key equality on codes -/

/-- The key of the pair of label codes. -/
abbrev sigN (k c₁ c₂ : ℕ) : (Sh k).Key := (Bk k).sig (V k c₁) (V k c₂)

theorem sigN_D (k c₁ c₂ : ℕ) : (sigN k c₁ c₂).D = (Sh k).diff (V k c₁) (V k c₂) := rfl

theorem sigN_form (k c₁ c₂ : ℕ) (i : Fin (Sh k).d) : (sigN k c₁ c₂).form i = formIdxN k c₁ c₂ i :=
  (formIdxN_eq k c₁ c₂ i).symm

theorem sigN_flip (k c₁ c₂ : ℕ) (i : Fin (Sh k).d) : (sigN k c₁ c₂).flip i = flipIdxN k c₁ c₂ i :=
  (flipIdxN_eq k c₁ c₂ i).symm

theorem commonN_eq (k c₁ c₂ : ℕ) : commonN k c₁ c₂ = (Sh k).labelCode (sigN k c₁ c₂).common := by
  unfold commonN Shape.labelCode
  rw [show Policy.L k = (Sh k).L from rfl, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun p _ => ?_
  rw [nq_eq, dig_labelOf, offL_eq]
  show _ = (bits ((Sh k).r p)).loc (if p ∈ (Sh k).diff (V k c₁) (V k c₂) then 0 else V k c₁ p) * _
  split_ifs with h
  · rw [ChartDigits.loc_zero]; simp
  · simp

theorem ellN_eq (k c₁ c₂ : ℕ) : ellN k c₁ c₂ = (Sh k).ell (sigN k c₁ c₂) := by
  unfold ellN Shape.ell
  rw [sigN_D, ← sum_diff k c₁ c₂ fun p => rL k p - 1]
  exact sum_congr rfl fun p _ => by rw [rL_eq]

theorem dOffN_eq (k c₁ c₂ : ℕ) (p : Fin (Sh k).L) : dOffN k c₁ c₂ p = (Sh k).dOff (sigN k c₁ c₂) p := by
  unfold dOffN Shape.dOff
  rw [sigN_D, ← sum_ite_lt _ (Sh k).L p p.2.le, ← Fin.sum_univ_eq_sum_range
    (fun q => if q < (p : ℕ) then nq k c₁ c₂ q * (rL k q - 1) else 0), sum_filter,
    ← univ_inter ((Sh k).diff _ _), ← sum_ite_mem]
  refine sum_congr rfl fun q _ => ?_
  rw [nq_eq, rL_eq]
  by_cases h1 : q ∈ (Sh k).diff (V k c₁) (V k c₂) <;> by_cases h2 : q < p <;>
    simp [h1, h2] at *

/-! ## Key equality on codes -/

theorem key_ext {k : ℕ} {σ τ : (Sh k).Key} (h1 : σ.D = τ.D) (h2 : σ.form = τ.form) (h3 : σ.flip = τ.flip)
    (h4 : σ.common = τ.common) : σ = τ := by
  cases σ; cases τ; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

/-- Number of blocks where the form or flip index differs. -/
def mmN (k c₁ c₂ c₁' c₂' : ℕ) : ℕ := ∑ i ∈ range (Policy.d k),
  ((1 - eqN (formIdxN k c₁ c₂ i) (formIdxN k c₁' c₂' i)) +
    (1 - eqN (flipIdxN k c₁ c₂ i) (flipIdxN k c₁' c₂' i)))

/-- Nonzero iff the two pairs have the same key. -/
def keyEqN (k c₁ c₂ c₁' c₂' : ℕ) : ℕ :=
  eqN (maskN k c₁ c₂) (maskN k c₁' c₂') * eqN (commonN k c₁ c₂) (commonN k c₁' c₂') *
    (if mmN k c₁ c₂ c₁' c₂' < 1 then 1 else 0)

theorem keyEqN_iff (k c₁ c₂ c₁' c₂' : ℕ) :
    keyEqN k c₁ c₂ c₁' c₂' ≠ 0 ↔ sigN k c₁ c₂ = sigN k c₁' c₂' := by
  have hmm : mmN k c₁ c₂ c₁' c₂' = 0 ↔ ∀ i : Fin (Sh k).d,
      (sigN k c₁ c₂).form i = (sigN k c₁' c₂').form i ∧
        (sigN k c₁ c₂).flip i = (sigN k c₁' c₂').flip i := by
    unfold mmN
    rw [show Policy.d k = (Sh k).d from rfl, sum_range_eq_zero]
    refine forall_congr' fun i => ?_
    rw [sigN_form, sigN_form, sigN_flip, sigN_flip, eqN_eq, eqN_eq]
    split_ifs <;> simp_all
  have hite : ∀ n : ℕ, ((if n < 1 then 1 else 0) ≠ 0) ↔ n = 0 := by
    intro n; split_ifs <;> omega
  unfold keyEqN
  rw [mul_ne_zero_iff, mul_ne_zero_iff, eqN_ne_zero, eqN_ne_zero, hite, hmm, maskN_eq, maskN_eq,
    commonN_eq, commonN_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine key_ext (maskCode_inj h1) (funext fun i => (h3 i).1) (funext fun i => (h3 i).2) ?_
    have := congrArg (Sh k).labelOf h2
    rwa [(Sh k).labelOf_labelCode, (Sh k).labelOf_labelCode] at this
  · intro h
    refine ⟨⟨?_, ?_⟩, fun _ => ⟨by rw [h], by rw [h]⟩⟩
    · show maskCode (sigN k c₁ c₂).D = maskCode (sigN k c₁' c₂').D
      rw [h]
    · rw [h]

/-! ## The realized keys as a filter of the odd pair codes -/

/-- The pair codes `c = c₁·W + c₂` at odd distance. -/
def PL (k : ℕ) : List ℕ :=
  (List.range (WidthPlan.W k * WidthPlan.W k)).filter fun j =>
    decide (cardN k (j / WidthPlan.W k) (j % WidthPlan.W k) % 2 = 1)

/-- The key of a pair code. -/
abbrev sigOf (k j : ℕ) : (Sh k).Key := sigN k (j / WidthPlan.W k) (j % WidthPlan.W k)

theorem length_labels (k : ℕ) : (Sh k).labels.length = WidthPlan.W k := by
  unfold Shape.labels; rw [List.length_map, List.length_range]; rfl

theorem pairList_eq (k : ℕ) : (Sh k).pairList =
    (List.range (WidthPlan.W k * WidthPlan.W k)).map fun j =>
      (V k (j / WidthPlan.W k), V k (j % WidthPlan.W k)) := by
  have h := PlanCanList.flatMap_filter_map_range (Sh k).labels (V k 0) (WidthPlan.W k)
    (fun _ _ => true) (fun v b => (v, V k b))
  simp only [List.filter_true] at h
  unfold Shape.pairList
  have e1 : ∀ v : (Sh k).Label, (Sh k).labels.map (fun w => (v, w)) =
      (List.range (WidthPlan.W k)).map fun b => (v, V k b) := fun v => by
    unfold Shape.labels; rw [List.map_map]; rfl
  simp only [e1]
  rw [h, length_labels]
  refine List.map_congr_left fun j hj => ?_
  have hj : j / WidthPlan.W k < WidthPlan.W k :=
    Nat.div_lt_of_lt_mul (List.mem_range.1 hj)
  have : (Sh k).labels.getD (j / WidthPlan.W k) (V k 0) = V k (j / WidthPlan.W k) := by
    unfold Shape.labels
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hj),
      List.getElem_map, List.getElem_range]
  rw [this]

theorem covered_all (k : ℕ) (v w : (Sh k).Label) : (Bk k).Covered v w :=
  (Sh k).greedyBanks_covered_all (WidthPlan.r_pos k) v w

theorem freePairs_eq (k : ℕ) : (Sh k).freePairs (Bk k) =
    (PL k).map fun j => (V k (j / WidthPlan.W k), V k (j % WidthPlan.W k)) := by
  unfold Shape.freePairs PL
  rw [pairList_eq, List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp_apply]
  rw [decide_eq_decide, cardN_eq, ← Nat.odd_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, covered_all k _ _⟩⟩

/-- `lastN = 0` iff no later odd pair has the same key. -/
def lastN (k i : ℕ) : ℕ := (List.range (PL k).length).countP fun j =>
  decide (i < j) && decide (keyEqN k ((PL k).getD j 0 / WidthPlan.W k) ((PL k).getD j 0 % WidthPlan.W k)
    ((PL k).getD i 0 / WidthPlan.W k) ((PL k).getD i 0 % WidthPlan.W k) ≠ 0)

/-- Indices (into `PL`) of the last occurrences of the keys. -/
def keyIdx (k : ℕ) : List ℕ := (List.range (PL k).length).filter fun i => decide (lastN k i = 0)

/-- Default key of the spec. -/
abbrev dflt (k : ℕ) : (Sh k).Key := ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem keys_eq (k : ℕ) :
    PlannerSpec.keys k = (keyIdx k).map fun i => sigOf k ((PL k).getD i 0) := by
  unfold PlannerSpec.keys Shape.keyList
  rw [freePairs_eq, List.map_map, PlanCanList.dedup_eq_filter_range _ (dflt k), List.length_map]
  have hg : ∀ i, i < (PL k).length →
      ((PL k).map ((fun vw : (Sh k).Label × (Sh k).Label => (Bk k).sig vw.1 vw.2) ∘
        fun j => (V k (j / WidthPlan.W k), V k (j % WidthPlan.W k)))).getD i (dflt k) =
        sigOf k ((PL k).getD i 0) := fun i hi => by
    rw [PlanCanList.getD_map _ _ 0 hi]; rfl
  unfold keyIdx
  rw [List.map_congr_left fun i hi => hg i (List.mem_range.1 (List.mem_filter.1 hi).1)]
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hi := List.mem_range.1 hi
  rw [decide_eq_decide, PlanCanList.lastOcc_iff_count, List.length_map]
  unfold lastN
  rw [List.countP_congr fun j hj => ?_]
  have hj := List.mem_range.1 hj
  rw [hg i hi, hg j hj]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [keyEqN_iff]

/-! ## The key encoding on codes -/

def ptN (k c₁ c₂ : ℕ) : ℕ :=
  ((List.range (Policy.L k)).find? fun p => decide (nq k c₁ c₂ p = 0)).getD 0
def psN (k c₁ c₂ : ℕ) : ℕ :=
  ((List.range (Policy.L k)).find? fun p => decide (p ≠ ptN k c₁ c₂)).getD 0
def hsN (k c₁ c₂ : ℕ) : ℕ := if cardN k c₁ c₂ < Policy.L k then 1 else 0
def hdN (k c₁ c₂ : ℕ) : ℕ :=
  if cardN k c₁ c₂ < Policy.L k then Policy.L k - cardN k c₁ c₂ - 1 else 0

/-- Source order after the pivot. -/
def SL (k c₁ c₂ : ℕ) : List ℕ :=
  (List.range (Policy.L k)).filter fun p => decide (p ≠ psN k c₁ c₂ ∧ p ≠ ptN k c₁ c₂)
def srcPosN (k c₁ c₂ e : ℕ) : ℕ := if e = 0 then ptN k c₁ c₂ else (SL k c₁ c₂).getD (e - 1) 0

/-- Destination order: inside positions except the pivot, then `D`. -/
def DL1 (k c₁ c₂ : ℕ) : List ℕ :=
  (List.range (Policy.L k)).filter fun p => decide (nq k c₁ c₂ p = 0 ∧ p ≠ ptN k c₁ c₂)
def DL2 (k c₁ c₂ : ℕ) : List ℕ :=
  (List.range (Policy.L k)).filter fun p => decide (nq k c₁ c₂ p ≠ 0)
def dstPosN (k c₁ c₂ e : ℕ) : ℕ :=
  if e < (DL1 k c₁ c₂).length then (DL1 k c₁ c₂).getD e 0
  else (DL2 k c₁ c₂).getD (e - (DL1 k c₁ c₂).length) 0

def colFormN (k c₁ c₂ p : ℕ) : ℕ := dig k (formCodeN k c₁ c₂ (blkL k p)) p
def colFlipN (k c₁ c₂ p : ℕ) : ℕ :=
  bitN ((GLs k (blkL k p) (sOf k c₁ c₂ (blkL k p))).getD (flipIdxN k c₁ c₂ (blkL k p)) 0) p

/-- Plain order. -/
def PLs (k : ℕ) : List ℕ := (List.range (Policy.L k)).filter fun p => decide (p ≠ 0)

/-- The encoding of the key of the pair `(c₁, c₂)`, on numbers. -/
def keyEncC (k c₁ c₂ : ℕ) : PlannerSpec.KeyEnc.T :=
  ((maskN k c₁ c₂, commonN k c₁ c₂, ellN k c₁ c₂),
   (Tape.tab (Policy.d k) (fun i => (locN k c₁ c₂ i, formIdxN k c₁ c₂ i, flipIdxN k c₁ c₂ i)),
    ((ptN k c₁ c₂, psN k c₁ c₂, hsN k c₁ c₂, hdN k c₁ c₂),
     ((Tape.tab (Policy.L k - 1) (srcPosN k c₁ c₂), Tape.tab (Policy.L k - 1) (dstPosN k c₁ c₂),
        Tape.tab (Policy.L k) (dOffN k c₁ c₂)),
      (Tape.tab (Policy.L k) (colFormN k c₁ c₂), Tape.tab (Policy.L k) (colFlipN k c₁ c₂))))))

theorem finRange_find_getD {n : ℕ} (P : Fin n → Bool) (Q : ℕ → Bool) (h : ∀ p : Fin n, P p = Q p)
    (z : Fin n) : (((List.finRange n).find? P).getD z).val = ((List.range n).find? Q).getD z.val := by
  rw [← List.map_coe_finRange_eq_range, List.find?_map, Option.getD_map]
  have : (Q ∘ Fin.val) = P := funext fun p => (h p).symm
  rw [this]

theorem finRange_filter_getD {n : ℕ} (P : Fin n → Bool) (Q : ℕ → Bool) (h : ∀ p : Fin n, P p = Q p)
    (e : ℕ) (z : Fin n) :
    (((List.finRange n).filter P).getD e z).val = ((List.range n).filter Q).getD e z.val := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, List.getD_map]
  have : (Q ∘ Fin.val) = P := funext fun p => (h p).symm
  rw [this]

theorem p₀_val (k : ℕ) : ((Sh k).p₀ : ℕ) = 0 := rfl

theorem ptN_eq (k c₁ c₂ : ℕ) : ((Sh k).ptOf (sigN k c₁ c₂) : ℕ) = ptN k c₁ c₂ := by
  unfold Shape.ptOf ptN
  rw [finRange_find_getD _ (fun p => decide (nq k c₁ c₂ p = 0)) fun p => ?_, p₀_val]
  · rfl
  · rw [decide_eq_decide, sigN_D, ← nq_ne_zero]; exact not_not

theorem psN_eq (k c₁ c₂ : ℕ) : ((Sh k).psOf (sigN k c₁ c₂) : ℕ) = psN k c₁ c₂ := by
  unfold Shape.psOf psN
  rw [finRange_find_getD _ (fun p => decide (p ≠ ptN k c₁ c₂)) fun p => ?_, p₀_val]
  · rfl
  · rw [decide_eq_decide, ← ptN_eq, ne_eq, ne_eq, Fin.val_eq_val]

theorem D_univ_iff (k c₁ c₂ : ℕ) : (sigN k c₁ c₂).D = univ ↔ ¬ cardN k c₁ c₂ < Policy.L k := by
  rw [← card_eq_iff_eq_univ, Fintype.card_fin, sigN_D, ← cardN_eq]
  have := cardN_le k c₁ c₂
  exact ⟨fun h => by rw [h]; exact lt_irrefl _, fun h => by
    have : Policy.L k = (Sh k).L := rfl; omega⟩

theorem finRange_filter_map {n : ℕ} (P : Fin n → Bool) (Q : ℕ → Bool) (h : ∀ p : Fin n, P p = Q p) :
    ((List.finRange n).filter P).map Fin.val = (List.range n).filter Q := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  have : (Q ∘ Fin.val) = P := funext fun p => (h p).symm
  rw [this]

theorem dstPos_eq (k c₁ c₂ e : ℕ) (he : e < (Sh k).L - 1) :
    (((Sh k).dstPos (sigN k c₁ c₂) ⟨e, he⟩) : ℕ) = dstPosN k c₁ c₂ e := by
  have Q1 : ∀ p : Fin (Sh k).L, decide (p ∉ (sigN k c₁ c₂).D ∧ p ≠ (Sh k).ptOf (sigN k c₁ c₂)) =
      decide (nq k c₁ c₂ p = 0 ∧ (p : ℕ) ≠ ptN k c₁ c₂) := fun p => by
    rw [decide_eq_decide, ← ptN_eq, sigN_D, ← nq_ne_zero, not_not, ne_eq, ne_eq, Fin.val_eq_val]
  have Q2 : ∀ p : Fin (Sh k).L, decide (p ∈ (sigN k c₁ c₂).D) = decide (nq k c₁ c₂ p ≠ 0) :=
    fun p => by rw [decide_eq_decide, sigN_D, nq_ne_zero]
  have e1 : ((List.finRange (Sh k).L).filter fun p =>
      decide (p ∉ (sigN k c₁ c₂).D ∧ p ≠ (Sh k).ptOf (sigN k c₁ c₂))).map Fin.val = DL1 k c₁ c₂ :=
    finRange_filter_map _ _ Q1
  have g1 : ∀ j, Fin.val (((List.finRange (Sh k).L).filter fun p =>
      decide (p ∉ (sigN k c₁ c₂).D ∧ p ≠ (Sh k).ptOf (sigN k c₁ c₂))).getD j (Sh k).p₀) =
        (DL1 k c₁ c₂).getD j 0 := fun j => finRange_filter_getD _ _ Q1 j _
  have g2 : ∀ j, Fin.val (((List.finRange (Sh k).L).filter fun p =>
      decide (p ∈ (sigN k c₁ c₂).D)).getD j (Sh k).p₀) = (DL2 k c₁ c₂).getD j 0 :=
    fun j => finRange_filter_getD _ _ Q2 j _
  have l1 := congrArg List.length e1
  rw [List.length_map] at l1
  unfold Shape.dstPos dstPosN
  by_cases hlt : e < (DL1 k c₁ c₂).length
  · rw [if_pos hlt, List.getD_append _ _ _ _ (l1 ▸ hlt), g1]
  · rw [if_neg hlt, List.getD_append_right _ _ _ _ (by show _ ≤ e; omega), l1, g2]

theorem colFormN_eq (k c₁ c₂ : ℕ) (p : Fin (Sh k).L) : colFormN k c₁ c₂ p =
    (bits ((Sh k).r p)).loc (((Bk k).keyColouring (sigN k c₁ c₂)).form p) := by
  rw [colFormN, formCodeN, blkL_eq, FL_getD, dig_code]
  simp only [sOf, locN_eq, formIdxN_eq]
  rfl

theorem colFlipN_eq (k c₁ c₂ : ℕ) (p : Fin (Sh k).L) : colFlipN k c₁ c₂ p =
    (((Bk k).keyColouring (sigN k c₁ c₂)).flip p).val := by
  rw [colFlipN, blkL_eq, GLs_getD, bitN_flip]
  simp only [sOf, locN_eq, flipIdxN_eq]
  rfl

theorem keyEnc_eq (k c₁ c₂ : ℕ) : PlannerSpec.keyEnc k (sigN k c₁ c₂) = keyEncC k c₁ c₂ := by
  unfold PlannerSpec.keyEnc keyEncC
  have hd : (Sh k).d = Policy.d k := rfl
  have hL : (Sh k).L = Policy.L k := rfl
  congr 1
  · rw [maskN_eq, commonN_eq, ellN_eq]; rfl
  congr 1
  · unfold ofList Shape.keyStates
    rw [List.length_map, List.length_finRange]
    refine PlanCanList.tab_congr fun e he => ?_
    rw [List.getD_eq_getElem _ _ (by simpa using he)]
    simp only [List.getElem_map, List.getElem_finRange]
    rw [sigN_form, sigN_flip, locN_eq]
    rfl
  congr 1
  · have h1 := D_univ_iff k c₁ c₂
    have h2 : ((sigN k c₁ c₂).D).card = cardN k c₁ c₂ := (cardN_eq k c₁ c₂).symm
    unfold Shape.hsOf Shape.hdOf hsN hdN
    rw [ptN_eq, psN_eq, h2]
    by_cases h : cardN k c₁ c₂ < Policy.L k
    · rw [if_neg (fun e => (h1.1 e) h), if_neg (fun e => (h1.1 e) h), if_pos h, if_pos h]; rfl
    · rw [if_pos (h1.2 h), if_pos (h1.2 h), if_neg h, if_neg h]
  congr 1
  · congr 1
    · unfold finTab
      refine PlanCanList.tab_congr fun e he => ?_
      rw [dif_pos he]
      beta_reduce
      unfold Shape.srcPos srcPosN
      rcases e with _ | e
      · rw [List.getD_cons_zero, ptN_eq]; rfl
      · rw [List.getD_cons_succ, if_neg (Nat.succ_ne_zero e), Nat.add_sub_cancel]
        unfold SL
        rw [finRange_filter_getD _ (fun p => decide (p ≠ psN k c₁ c₂ ∧ p ≠ ptN k c₁ c₂)) fun p => ?_,
          p₀_val]
        · rfl
        rw [decide_eq_decide, ← ptN_eq, ← psN_eq, ne_eq, ne_eq, ne_eq, ne_eq, Fin.val_eq_val,
          Fin.val_eq_val]
    congr 1
    · unfold finTab
      refine PlanCanList.tab_congr fun e he => ?_
      rw [dif_pos he]
      beta_reduce
      exact dstPos_eq k c₁ c₂ e he
    · unfold finTab
      exact PlanCanList.tab_congr fun e he => by rw [dif_pos he]; exact (dOffN_eq k c₁ c₂ ⟨e, he⟩).symm
  · congr 1
    · unfold finTab
      refine PlanCanList.tab_congr fun e he => ?_
      rw [dif_pos he]
      exact (colFormN_eq k c₁ c₂ ⟨e, he⟩).symm
    · unfold finTab
      refine PlanCanList.tab_congr fun e he => ?_
      rw [dif_pos he]
      exact (colFlipN_eq k c₁ c₂ ⟨e, he⟩).symm


theorem plainPos_eq (k e : ℕ) (he : e < (Sh k).L - 1) :
    (((Sh k).plainPos ⟨e, he⟩) : ℕ) = (PLs k).getD e 0 := by
  unfold Shape.plainPos PLs
  exact finRange_filter_getD _ (fun x => decide (x ≠ 0))
    (fun p => by rw [decide_eq_decide]; exact not_congr Fin.ext_iff) e _

/-- The stage value on numbers. -/
def keyTabN (k : ℕ) : PlannerSpec.TKeys.T :=
  (ofList PlannerSpec.KeyEnc.blank ((keyIdx k).map fun i =>
      keyEncC k ((PL k).getD i 0 / WidthPlan.W k) ((PL k).getD i 0 % WidthPlan.W k)),
    Tape.tab (Policy.L k - 1) fun e => (PLs k).getD e 0)

theorem keyTab_eq (k : ℕ) : PlannerSpec.keyTab k = keyTabN k := by
  unfold PlannerSpec.keyTab keyTabN
  congr 1
  · unfold ofList PlannerSpec.nK
    rw [keys_eq, List.length_map, List.length_map]
    refine PlanCanList.tab_congr fun e he => ?_
    unfold PlannerSpec.key
    rw [keys_eq, PlanCanList.getD_map _ _ 0 he, PlanCanList.getD_map _ _ 0 he, keyEnc_eq]
  · unfold finTab
    exact PlanCanList.tab_congr fun e he => by rw [dif_pos he]; exact plainPos_eq k e he

end

end Cube.PlanStageKeys


