-- Prove2me | Definitions.hex_34.hex_7f.Def_DSubmissionCubePlanStageCodesLists
-- name    : DSubmissionCubePlanStageCodesLists
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:09:15.955918+00:00
-- url     : https://prove2.me/theorems/347fa959-3d72-56c8-ac41-72d3f056b869
-- title:
--   D module Submission.Cube.PlanStageCodesLists
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4a.hex_e9.Def_DSubmissionCubePlanStageCodesEnc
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

/-! # Stage A1 (codes), candidate and item code lists

Cube port of `Multiscale/PlanStageCodesLists.lean` (credit to its authors).

The encoded `BanksGreedy` lists as mixed-radix enumerations over numbers, the encoded banks
as greedy covers on codes (`forms_map`, `flips_map`), the closed form `codes_eq` of the stage
value, and size bounds below `W k ^ 2`. -/

namespace Cube.PlanStageCodes
open Multiscale Multiscale.PlanStageCodes
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.PlanCanList (ofList)
open Cube.PlannerSpec (Sh Bk)
open Multiscale.PlannerSpec (flipCode finTab)

/-! ## The lists -/

/-- Codes of all letters of `F₂^r`, in `Shape.allLetters` order. -/
def letCodes (r : ℕ) : List ℕ := sufN (fun _ => [0, 1]) (fun q => 2 ^ q) 0 r

/-- Options per position: form letters, all letters, flip bits (block `i` only). -/
def OF (k i p : ℕ) : List ℕ :=
  if eqN (blkL k p) i = 0 then [0] else (letCodes (rL k p)).filter fun x => decide (0 < x)
def OI (k i p : ℕ) : List ℕ := if eqN (blkL k p) i = 0 then [0] else letCodes (rL k p)
def OB (k i p : ℕ) : List ℕ := if eqN (blkL k p) i = 0 then [0] else [0, 1]
def wOff (k p : ℕ) : ℕ := 2 ^ offL k p

def formC (k i : ℕ) : List ℕ := sufN (OF k i) (wOff k) 0 (Policy.L k)
def formI0 (k i : ℕ) : List ℕ := sufN (OI k i) (wOff k) 0 (Policy.L k)
def formI (k i s : ℕ) : List ℕ := (formI0 k i).filter fun c => decide (eqN (formSz k c) s ≠ 0)
def flipC (k i : ℕ) : List ℕ := sufN (OB k i) (fun p => 2 ^ p) 0 (Policy.L k)
def flipP (k i : ℕ) : List ℕ :=
  (flipC k i).flatMap fun a => (flipC k i).map fun b => a + 2 ^ Policy.L k * b
def flipI (k i s : ℕ) : List ℕ :=
  (flipP k i).filter fun x => decide (eqN (flipD k i (x / 2 ^ Policy.L k)) s ≠ 0)
def formFuelN (k i s : ℕ) : ℕ := 2 ^ s * (Nat.log 2 (formI k i s).length + 1) + 1
def flipFuelN (k i s : ℕ) : ℕ :=
  (sizeN k i + 1) * 2 ^ s * (Nat.log 2 (flipI k i s).length + 1) + 1

/-- The greedy banks on codes. -/
def formB (k i s : ℕ) : List ℕ :=
  Cover.greedy (fun c x => decide (formF k c x ≠ 0)) (formC k i) (formFuelN k i s) (formI k i s)
def flipB (k i s : ℕ) : List ℕ :=
  Cover.greedy (fun c x => decide (flipF k i c x ≠ 0)) (flipC k i) (flipFuelN k i s) (flipI k i s)

/-- The stage value on numbers. -/
def codesN (k : ℕ) : PlannerSpec.TCodes.T :=
  ((Tape.tab (Policy.L k) (offL k), Tape.tab (Policy.L k) (outL k)),
    Tape.tab (Policy.d k) fun i => Tape.tab (sizeN k i + 1) fun s =>
      (ofList 0 (formB k i s), ofList 0 (flipB k i s)))

/-! ## The encoded lists -/

theorem allLetters_map (r : ℕ) : (Shape.allLetters r).map (bits r).loc = letCodes r := by
  have h := map_allPi_sufN (n := r) (α := fun _ => F) (fun _ => ([0, 1] : List F))
    (fun _ => ZMod.val) (fun _ => [0, 1]) (fun q => 2 ^ q) 0 (fun _ => by decide)
  unfold Shape.allLetters letCodes
  rw [← h]
  congr 1
  funext f
  rw [bits_loc]
  simp

theorem nzLetters_map (r : ℕ) :
    (Shape.nzLetters r).map (bits r).loc = (letCodes r).filter fun x => decide (0 < x) := by
  unfold Shape.nzLetters
  rw [← allLetters_map, List.filter_map]
  congr 1
  exact List.filter_congr fun a _ => by simp [loc_pos_iff]

theorem labelCode_eq (k : ℕ) : (Sh k).labelCode =
    fun f => ∑ i, (bits ((Sh k).r i)).loc (f i) * wOff k (0 + i) := by
  funext v
  unfold Shape.labelCode wOff
  exact sum_congr rfl fun p _ => by rw [zero_add, offL_eq]

theorem formOpts_map (k i : ℕ) (p : Fin (Sh k).L) :
    ((Sh k).formOpts i p).map (bits ((Sh k).r p)).loc = OF k i (0 + p) := by
  rw [zero_add]
  unfold Shape.formOpts OF
  rw [eqN_eq, blkL_eq]
  by_cases h : (Sh k).blk p = i
  · simp [h, nzLetters_map, rL_eq]
  · simp [h, ChartDigits.loc_zero]

theorem letterOpts_map (k i : ℕ) (p : Fin (Sh k).L) :
    ((Sh k).letterOpts i p).map (bits ((Sh k).r p)).loc = OI k i (0 + p) := by
  rw [zero_add]
  unfold Shape.letterOpts OI
  rw [eqN_eq, blkL_eq]
  by_cases h : (Sh k).blk p = i
  · simp [h, allLetters_map, rL_eq]
  · simp [h, ChartDigits.loc_zero]

theorem formCands_map (k i : ℕ) : ((Sh k).formCands i).map (Sh k).labelCode = formC k i := by
  rw [labelCode_eq]; exact map_allPi_sufN _ _ _ _ 0 (formOpts_map k i)

theorem formI0_eq (k i : ℕ) :
    (Enum.allPi ((Sh k).letterOpts i)).map (Sh k).labelCode = formI0 k i := by
  rw [labelCode_eq]; exact map_allPi_sufN _ _ _ _ 0 (letterOpts_map k i)

theorem formItems_map (k i s : ℕ) : ((Sh k).formItems i s).map (Sh k).labelCode = formI k i s := by
  unfold Shape.formItems formI
  rw [← formI0_eq, List.filter_map]
  congr 1
  exact List.filter_congr fun z _ => by
    simp only [Function.comp_apply, eqN_ne_zero, formSz_code]

theorem bitOpts_map (k i : ℕ) (p : Fin (Sh k).L) :
    ((Sh k).bitOpts i p).map ZMod.val = OB k i (0 + p) := by
  rw [zero_add]
  unfold Shape.bitOpts OB
  rw [eqN_eq, blkL_eq]
  by_cases h : (Sh k).blk p = i
  · simp only [h, if_true, one_ne_zero, if_false]; decide
  · simp only [h, if_false, if_true]; decide

theorem flipCands_map (k i : ℕ) : ((Sh k).flipCands i).map flipCode = flipC k i := by
  have e : (flipCode : (Fin (Sh k).L → F) → ℕ) =
      fun f => ∑ q : Fin (Sh k).L, (fun _ => ZMod.val) q (f q) * (fun p : ℕ => 2 ^ p) (0 + (q : ℕ)) := by
    funext f; unfold flipCode; simp
  rw [e]; exact map_allPi_sufN _ _ _ _ 0 (bitOpts_map k i)

theorem flipItems_map (k i s : ℕ) : ((Sh k).flipItems i s).map itemCode = flipI k i s := by
  have hP : ((Sh k).flipCands i ×ˢ (Sh k).flipCands i).map itemCode = flipP k i :=
    product_map (flipC k i) (flipC k i) (fun a b => a + 2 ^ Policy.L k * b) flipCode _ _
      (flipCands_map k i) (flipCands_map k i) itemCode fun _ _ => rfl
  unfold Shape.flipItems flipI
  rw [← hP, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by
    have hd := itemCode_div x
    simp only [Function.comp_apply, eqN_ne_zero]
    rw [show (2 : ℕ) ^ Policy.L k = 2 ^ (Sh k).L from rfl, hd, flipD_code]

theorem formFuel_eq (k i s : ℕ) : (Sh k).formFuel i s = formFuelN k i s := by
  unfold Shape.formFuel formFuelN; rw [← formItems_map, List.length_map]

theorem flipFuel_eq (k i s : ℕ) : (Sh k).flipFuel i s = flipFuelN k i s := by
  unfold Shape.flipFuel flipFuelN; rw [size_eq, ← flipItems_map, List.length_map]

theorem forms_map (k i s : ℕ) : ((Bk k).forms i s).map (Sh k).labelCode = formB k i s := by
  show (Cover.greedy Shape.formCovers ((Sh k).formCands i) ((Sh k).formFuel i s)
    ((Sh k).formItems i s)).map _ = _
  rw [greedy_map Shape.formCovers (fun c x => decide (formF k c x ≠ 0)) (Sh k).labelCode
    (Sh k).labelCode (fun ℓ z => formF_code k ℓ z), formCands_map, formItems_map, formFuel_eq]
  rfl

theorem flips_map (k i s : ℕ) : ((Bk k).flips i s).map flipCode = flipB k i s := by
  show (Cover.greedy ((Sh k).flipCovers i) ((Sh k).flipCands i) ((Sh k).flipFuel i s)
    ((Sh k).flipItems i s)).map _ = _
  rw [greedy_map ((Sh k).flipCovers i) (fun c x => decide (flipF k i c x ≠ 0)) flipCode
    itemCode (fun φ x => flipF_code k i φ x), flipCands_map, flipItems_map, flipFuel_eq]
  rfl

/-- **The stage value in closed form.** -/
theorem codes_eq (k : ℕ) : PlannerSpec.codes k = codesN k := by
  unfold PlannerSpec.codes codesN
  congr 1
  · congr 1
    · unfold finTab
      exact PlanCanList.tab_congr fun e he => by rw [dif_pos he, ← offL_eq]
    · unfold finTab
      exact PlanCanList.tab_congr fun e he => by rw [dif_pos he, ← outL_eq]
  · congr 1
    funext i
    rw [size_eq]
    congr 1
    funext s
    rw [forms_map, flips_map]

/-! ## Bounds -/

theorem letCodes_bound (r s : ℕ) (hs : s ≤ r) :
    (∀ x ∈ sufN (fun _ => [0, 1]) (fun q => 2 ^ q) 0 s, x < 2 ^ s) ∧
      (sufN (fun _ => [0, 1]) (fun q => 2 ^ q) 0 s).length ≤ 2 ^ s := by
  have h := sufN_bound (fun _ => [0, 1]) (fun q => 2 ^ q) (fun _ => 1) r
    (fun q _ x hx => by simp at hx; omega) (fun q _ => by simp) (fun q _ => by simp) s hs
  simpa using h

theorem letCodes_lt (r : ℕ) : ∀ x ∈ letCodes r, x < 2 ^ r := (letCodes_bound r r le_rfl).1
theorem letCodes_len (r : ℕ) : (letCodes r).length ≤ 2 ^ r := (letCodes_bound r r le_rfl).2

theorem OF_bound (k i p : ℕ) : (∀ x ∈ OF k i p, x < 2 ^ rL k p) ∧ (OF k i p).length ≤ 2 ^ rL k p := by
  unfold OF; split_ifs
  · exact ⟨fun x hx => by simp at hx; subst hx; exact Nat.two_pow_pos _,
      by simpa using Nat.one_le_two_pow⟩
  · exact ⟨fun x hx => letCodes_lt _ x (List.mem_of_mem_filter hx),
      (List.length_filter_le _ _).trans (letCodes_len _)⟩

theorem OI_bound (k i p : ℕ) : (∀ x ∈ OI k i p, x < 2 ^ rL k p) ∧ (OI k i p).length ≤ 2 ^ rL k p := by
  unfold OI; split_ifs
  · exact ⟨fun x hx => by simp at hx; subst hx; exact Nat.two_pow_pos _,
      by simpa using Nat.one_le_two_pow⟩
  · exact ⟨letCodes_lt _, letCodes_len _⟩

theorem OB_bound (k i p : ℕ) : (∀ x ∈ OB k i p, x < 2 ^ 1) ∧ (OB k i p).length ≤ 2 ^ 1 := by
  unfold OB; split_ifs <;> exact ⟨fun x hx => by simp at hx; omega, by simp⟩

theorem two_pow_L_le_W (k : ℕ) : 2 ^ Policy.L k ≤ WidthPlan.W k :=
  Nat.pow_le_pow_right (by norm_num) (L_le_labelBits k)

theorem W_pos' (k : ℕ) : 1 ≤ WidthPlan.W k := WidthPlan.W_pos k

/-- Prefix enumerations of label codes stay below `W`. -/
theorem labelSuf_bound (k : ℕ) (O : ℕ → List ℕ)
    (hO : ∀ p, (∀ x ∈ O p, x < 2 ^ rL k p) ∧ (O p).length ≤ 2 ^ rL k p) (s : ℕ)
    (hs : s ≤ Policy.L k) :
    (∀ x ∈ sufN O (wOff k) 0 s, x < WidthPlan.W k) ∧ (sufN O (wOff k) 0 s).length ≤ WidthPlan.W k := by
  have h := sufN_bound O (wOff k) (rL k) (Policy.L k) (fun q _ => (hO q).1) (fun q _ => (hO q).2)
    (fun q _ => rfl) s hs
  have hle : 2 ^ ∑ q ∈ range s, rL k q ≤ WidthPlan.W k :=
    Nat.pow_le_pow_right (by norm_num) (offL_le k s)
  exact ⟨fun x hx => (h.1 x hx).trans_le hle, h.2.trans hle⟩

theorem flipSuf_bound (k i s : ℕ) (hs : s ≤ Policy.L k) :
    (∀ x ∈ sufN (OB k i) (fun p => 2 ^ p) 0 s, x < 2 ^ Policy.L k) ∧
      (sufN (OB k i) (fun p => 2 ^ p) 0 s).length ≤ 2 ^ Policy.L k := by
  have h := sufN_bound (OB k i) (fun p => 2 ^ p) (fun _ => 1) (Policy.L k)
    (fun q _ => (OB_bound k i q).1) (fun q _ => (OB_bound k i q).2) (fun q _ => by simp) s hs
  have hle : 2 ^ ∑ q ∈ range s, (fun _ => 1) q ≤ 2 ^ Policy.L k :=
    Nat.pow_le_pow_right (by norm_num) (by simpa using hs)
  exact ⟨fun x hx => (h.1 x hx).trans_le hle, h.2.trans hle⟩

theorem flipP_bound (k i : ℕ) :
    (∀ x ∈ flipP k i, x < 2 ^ Policy.L k * 2 ^ Policy.L k) ∧
      (flipP k i).length ≤ 2 ^ Policy.L k * 2 ^ Policy.L k := by
  have hC := flipSuf_bound k i (Policy.L k) le_rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [flipP, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have h1 := hC.1 a ha
    have h2 := hC.1 b hb
    have : 2 ^ Policy.L k * (b + 1) ≤ 2 ^ Policy.L k * 2 ^ Policy.L k := Nat.mul_le_mul_left _ h2
    nlinarith
  · rw [flipP, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul hC.2 hC.2

/-- Every list of the stage: values and lengths below `W k ^ 2`. -/
theorem formC_bound (k i : ℕ) :
    (∀ x ∈ formC k i, x ≤ WidthPlan.W k ^ 2) ∧ (formC k i).length ≤ WidthPlan.W k ^ 2 := by
  have h := labelSuf_bound k (OF k i) (OF_bound k i) _ le_rfl
  have hW : WidthPlan.W k ≤ WidthPlan.W k ^ 2 := Nat.le_self_pow (by norm_num) _
  exact ⟨fun x hx => ((h.1 x hx).le).trans hW, h.2.trans hW⟩

theorem formI_bound (k i s : ℕ) :
    (∀ x ∈ formI k i s, x ≤ WidthPlan.W k ^ 2) ∧ (formI k i s).length ≤ WidthPlan.W k ^ 2 := by
  have h := labelSuf_bound k (OI k i) (OI_bound k i) _ le_rfl
  have hW : WidthPlan.W k ≤ WidthPlan.W k ^ 2 := Nat.le_self_pow (by norm_num) _
  exact ⟨fun x hx => ((h.1 x (List.mem_of_mem_filter hx)).le).trans hW,
    ((List.length_filter_le _ _).trans h.2).trans hW⟩

theorem formI_len_W (k i s : ℕ) : (formI k i s).length ≤ WidthPlan.W k :=
  (List.length_filter_le _ _).trans (labelSuf_bound k (OI k i) (OI_bound k i) _ le_rfl).2

theorem flipC_bound (k i : ℕ) :
    (∀ x ∈ flipC k i, x ≤ WidthPlan.W k ^ 2) ∧ (flipC k i).length ≤ WidthPlan.W k ^ 2 := by
  have h := flipSuf_bound k i _ le_rfl
  have hW : 2 ^ Policy.L k ≤ WidthPlan.W k ^ 2 :=
    (two_pow_L_le_W k).trans (Nat.le_self_pow (by norm_num) _)
  exact ⟨fun x hx => ((h.1 x hx).le).trans hW, h.2.trans hW⟩

theorem sq_le_W2 (k : ℕ) : 2 ^ Policy.L k * 2 ^ Policy.L k ≤ WidthPlan.W k ^ 2 := by
  rw [sq]; exact Nat.mul_le_mul (two_pow_L_le_W k) (two_pow_L_le_W k)

theorem flipI_bound (k i s : ℕ) :
    (∀ x ∈ flipI k i s, x ≤ WidthPlan.W k ^ 2) ∧ (flipI k i s).length ≤ WidthPlan.W k ^ 2 := by
  have h := flipP_bound k i
  exact ⟨fun x hx => ((h.1 x (List.mem_of_mem_filter hx)).le).trans (sq_le_W2 k),
    ((List.length_filter_le _ _).trans h.2).trans (sq_le_W2 k)⟩

theorem log_le_of_le' {n R : ℕ} (h : n ≤ 2 ^ R) : Nat.log 2 n ≤ R :=
  (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) R).le

theorem formFuel_le (k i s : ℕ) (hs : s ≤ Policy.L k) :
    formFuelN k i s ≤ 12 * WidthPlan.W k ^ 3 := by
  have h1 : 2 ^ s ≤ WidthPlan.W k := (Nat.pow_le_pow_right (by norm_num) hs).trans (two_pow_L_le_W k)
  have h2 : Nat.log 2 (formI k i s).length ≤ WidthPlan.W k :=
    (log_le_of_le' (formI_len_W k i s)).trans (Nat.lt_two_pow_self).le
  have h3 := W_pos' k
  unfold formFuelN
  have : 2 ^ s * (Nat.log 2 (formI k i s).length + 1) ≤ WidthPlan.W k * (WidthPlan.W k + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have : WidthPlan.W k * (WidthPlan.W k + 1) + 1 ≤ 12 * WidthPlan.W k ^ 3 := by
    have : WidthPlan.W k ≤ WidthPlan.W k ^ 2 := Nat.le_self_pow (by norm_num) _
    have : WidthPlan.W k ^ 2 ≤ WidthPlan.W k ^ 3 := Nat.pow_le_pow_right h3 (by norm_num)
    nlinarith
  omega

theorem flipFuel_le (k i s : ℕ) (hs : s ≤ Policy.L k) :
    flipFuelN k i s ≤ 12 * WidthPlan.W k ^ 3 := by
  have h1 : 2 ^ s ≤ WidthPlan.W k := (Nat.pow_le_pow_right (by norm_num) hs).trans (two_pow_L_le_W k)
  have h3 := W_pos' k
  have hL : Policy.L k ≤ WidthPlan.W k :=
    (Nat.lt_two_pow_self).le.trans (two_pow_L_le_W k)
  have hsz : sizeN k i + 1 ≤ 2 * WidthPlan.W k := by have := sizeN_le k i; omega
  have h2 : Nat.log 2 (flipI k i s).length ≤ 2 * WidthPlan.W k := by
    have hlen : (flipI k i s).length ≤ 2 ^ (2 * Policy.L k) := by
      rw [two_mul, pow_add]; exact (List.length_filter_le _ _).trans (flipP_bound k i).2
    exact (log_le_of_le' hlen).trans (by omega)
  unfold flipFuelN
  have hA : (sizeN k i + 1) * 2 ^ s ≤ 2 * WidthPlan.W k * WidthPlan.W k := Nat.mul_le_mul hsz h1
  have hB : (sizeN k i + 1) * 2 ^ s * (Nat.log 2 (flipI k i s).length + 1) ≤
      2 * WidthPlan.W k * WidthPlan.W k * (3 * WidthPlan.W k) := Nat.mul_le_mul hA (by omega)
  have e : 2 * WidthPlan.W k * WidthPlan.W k * (3 * WidthPlan.W k) = 6 * WidthPlan.W k ^ 3 := by ring
  have : 1 ≤ WidthPlan.W k ^ 3 := Nat.one_le_pow _ _ h3
  omega

end Cube.PlanStageCodes


