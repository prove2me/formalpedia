-- Prove2me | Definitions.hex_d0.hex_b2.Def_DSubmissionCubePlanStageLocalCodesMath
-- name    : DSubmissionCubePlanStageLocalCodesMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:43:21.482733+00:00
-- url     : https://prove2.me/theorems/d0b287da-0f2b-55c7-8deb-02bf56275b8c
-- title:
--   D module Submission.Cube.PlanStageLocalCodesMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ed.hex_9d.Def_DSubmissionMultiscalePlanStageLocalCodesMath
import Definitions.hex_ca.hex_7b.Def_DSubmissionCubePlanStageTreesDry
import Definitions.hex_f4.hex_61.Def_DSubmissionMultiscalePlanStageSpectraBounds
import Definitions.hex_cc.hex_71.Def_DSubmissionMultiscaleKeyFacts3
import Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
import Definitions.hex_fc.hex_b1.Def_DSubmissionCubePlannerSpec
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_de.hex_d8.Def_DSubmissionMultiscalePlanStageTreesDry
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2

set_option autoImplicit false

/-! # D2 helper: the local-label numerics (`LocalCodes`), pure part

For key `e` the key table entry `EK k e` holds the mask code of `D` (`dmK`), the label code of
the common letters (`ccK`), `ell` (`elK`), the local offsets `dOff` (`ddK`), the letter codes of
the key's forms (`kkK`) and its flip bits (`ffK`). From these and the shape tables `rr`, `of`:

* `srcCN k e l`: the label code of the red source of local word `l`. Off `D` bit `i` of
  letter `p` is bit `of p + i` of the common code; on `D` it is bit `i` of
  `Coset.ins form_p flip_p (part x p)` (`insN`, with `PlanStageSpectra.pivN`/`sN`);
* `dstWN k j u ≠ 0` iff the label of code `u` is a destination (`dBad` counts the positions
  whose letter is wrong);
* `pkWN k j u`: the high-bit-first packed local index, `drop` of the pivot bit per position.

`src_spec'`, `dst_spec'`, `pk_spec'` are the specifications of `LocalCodes`.

Cube port of `Multiscale/PlanStageLocalCodesMath.lean` (credit to its authors). Only the
declarations that read the width plan are copied, with
`Multiscale.{WidthPlan,Policy,PlannerSpec,PlanCanParams}` replaced by the cube modules (cube
read-backs of the parameter tuple in `Cube/PlanPortFacts3.lean`); cube names in
`Cube.PlanStageTrees` shadow the multiscale ones. The generic declarations (`finTab_bound`
`blank_look_w` `insN` `nat_expand` `loc_expand` `dot_spread_val` `ins_bit` `F_val_one`
`range_ell_eq` `pack_toLocal`) are imported unchanged from `Multiscale.PlanStageTrees`. -/

namespace Cube.PlanStageTrees
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty OAI.PowerSaving.Binary
open Finset
open Cube.WidthPlan Cube.PlannerSpec
open Multiscale (Shape)
open Multiscale.PlannerSpec (finTab maskCode flipCode TBank TCodes TState KeyEnc TKeys Desc Dir TTrees TVol
  TEnds TRoutes TSpec TGroup TCharged TLabel Cell can_of_prog)
open Multiscale.PlanStageTrees
open Multiscale.ChartDigits (wbit wbit_lt)
noncomputable section

/-! ## The key table entry -/

def EK (k e : ℕ) : KeyEnc.T := (KT k).look e (Ty.blank KeyEnc)
def dmK (k e : ℕ) : ℕ := (EK k e).1.1
def ccK (k e : ℕ) : ℕ := (EK k e).1.2.1
def elK (k e : ℕ) : ℕ := (EK k e).1.2.2
def ddK (k e p : ℕ) : ℕ := (EK k e).2.2.2.1.2.2.look p 0
def kkK (k e p : ℕ) : ℕ := (EK k e).2.2.2.2.1.look p 0
def ffK (k e p : ℕ) : ℕ := (EK k e).2.2.2.2.2.look p 0

theorem encL_dm (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).1.1 = maskCode σ.D := rfl
theorem encL_cc (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).1.2.1 = (Sh k).labelCode σ.common := rfl
theorem encL_el (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).1.2.2 = (Sh k).ell σ := rfl
theorem encL_dd (k : ℕ) (σ : (Sh k).Key) :
    (keyEnc k σ).2.2.2.1.2.2 = finTab (Sh k).L ((Sh k).dOff σ) := rfl
theorem encL_kk (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).2.2.2.2.1 =
    finTab (Sh k).L fun p => (bits ((Sh k).r p)).loc (((Bk k).keyColouring σ).form p) := rfl
theorem encL_ff (k : ℕ) (σ : (Sh k).Key) : (keyEnc k σ).2.2.2.2.2 =
    finTab (Sh k).L fun p => (((Bk k).keyColouring σ).flip p).val := rfl

theorem EK_eq (k e : ℕ) (he : e < nK k) : EK k e = keyEnc k (key k e) := KT_look k e he

theorem EK_ge (k e : ℕ) (he : ¬ e < nK k) : EK k e = Ty.blank KeyEnc := by
  have h : KT k = Tape.tab (nK k) fun e => keyEnc k (key k e) := rfl
  unfold EK; rw [h, Tape.look_tab, if_neg he]

theorem dmK_eq (k e : ℕ) (he : e < nK k) : dmK k e = maskCode (key k e).D := by
  unfold dmK; rw [EK_eq k e he]; exact encL_dm _ _
theorem ccK_eq (k e : ℕ) (he : e < nK k) : ccK k e = (Sh k).labelCode (key k e).common := by
  unfold ccK; rw [EK_eq k e he]; exact encL_cc _ _
theorem elK_eq (k e : ℕ) (he : e < nK k) : elK k e = (Sh k).ell (key k e) := by
  unfold elK; rw [EK_eq k e he]; exact encL_el _ _
theorem ddK_eq (k e : ℕ) (he : e < nK k) (p : Fin (Sh k).L) :
    ddK k e p = (Sh k).dOff (key k e) p := by
  unfold ddK; rw [EK_eq k e he, encL_dd]; exact finTab_look _ _ p
theorem kkK_eq (k e : ℕ) (he : e < nK k) (p : Fin (Sh k).L) :
    kkK k e p = (bits ((Sh k).r p)).loc (((Bk k).keyColouring (key k e)).form p) := by
  unfold kkK; rw [EK_eq k e he, encL_kk]; exact finTab_look _ _ p
theorem ffK_eq (k e : ℕ) (he : e < nK k) (p : Fin (Sh k).L) :
    ffK k e p = (((Bk k).keyColouring (key k e)).flip p).val := by
  unfold ffK; rw [EK_eq k e he, encL_ff]; exact finTab_look _ _ p

/-! ## Bounds on the entries (every `e`) -/

theorem dmK_le (k e : ℕ) : dmK k e ≤ 2 ^ (Sh k).L := by
  by_cases he : e < nK k
  · rw [dmK_eq k e he]; exact (Multiscale.PlanStageSpectra.maskCode_lt' _).le
  · unfold dmK; rw [EK_ge k e he]; exact Nat.zero_le _

theorem ccK_lt (k e : ℕ) : ccK k e < W k := by
  by_cases he : e < nK k
  · rw [ccK_eq k e he]; exact (Sh k).labelCode_lt _
  · unfold ccK; rw [EK_ge k e he]; exact W_pos k

theorem elK_le (k e : ℕ) : elK k e ≤ labelBits k := by
  by_cases he : e < nK k
  · rw [elK_eq k e he]; exact Multiscale.PlanStageSpectra.ell_le_lb _ _
  · unfold elK; rw [EK_ge k e he]; exact Nat.zero_le _

theorem ddK_le (k e p : ℕ) : ddK k e p ≤ labelBits k := by
  by_cases he : e < nK k
  · unfold ddK; rw [EK_eq k e he, encL_dd]
    exact finTab_bound _ _ _ (fun q => (Multiscale.PlanStageSpectra.dOff_le_ell _ _ q).trans
      (Multiscale.PlanStageSpectra.ell_le_lb _ _)) p
  · unfold ddK; rw [EK_ge k e he]; exact (blank_look_w p).le.trans (Nat.zero_le _)

theorem kkK_le (k e p : ℕ) : kkK k e p ≤ 2 ^ labelBits k := by
  by_cases he : e < nK k
  · unfold kkK; rw [EK_eq k e he, encL_kk]
    exact finTab_bound _ _ _ (fun q => (Multiscale.PlanStageSpectra.loc_lt _ _).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Multiscale.PlanStageSpectra.r_le_lb _ q))) p
  · unfold kkK; rw [EK_ge k e he]; exact (blank_look_w p).le.trans (Nat.zero_le _)

theorem ffK_le (k e p : ℕ) : ffK k e p ≤ 1 := by
  by_cases he : e < nK k
  · unfold ffK; rw [EK_eq k e he, encL_ff]
    exact finTab_bound _ _ _ (fun q => by
      have := ZMod.val_lt (((Bk k).keyColouring (key k e)).flip q); omega) p
  · unfold ffK; rw [EK_ge k e he]; exact (blank_look_w p).le.trans (Nat.zero_le _)

theorem of_rr_le (k p : ℕ) : of k p + rr k p ≤ labelBits k := by
  by_cases hp : p < (Sh k).L
  · have h1 := of_eq k ⟨p, hp⟩; have h2 := rr_eq k ⟨p, hp⟩
    simp only at h1 h2; rw [h1, h2]; exact Multiscale.PlanStageSpectra.off_add_le _ _
  · rw [rr_ge k p (by omega)]; exact of_le k p

/-! ## The numerics -/

/-- Bit `i` of letter `p` of the red source of local word `l`. -/
def srcBit (k e l p i : ℕ) : ℕ :=
  if wbit (dmK k e) p = 0 then wbit (ccK k e) (of k p + i)
  else insN (ffK k e p) (kkK k e p) l (elK k e) (ddK k e p) (rr k p) i

def srcLet (k e l p : ℕ) : ℕ := ∑ i ∈ range (rr k p), srcBit k e l p i * 2 ^ i

/-- The label code of the red source of local word `l` of key `e`. -/
def srcCN (k e l : ℕ) : ℕ := ∑ p ∈ range (Sh k).L, srcLet k e l p * 2 ^ of k p

/-- Position `p` of the label with code `u` violates the destination test of key `j`. -/
def dBad (k j u p : ℕ) : ℕ :=
  if wbit (dmK k j) p = 0 then (if dig k u p = dig k (ccK k j) p then 0 else 1)
  else (if (dotN (kkK k j p) (dig k u p) (rr k p) + ffK k j p) % 2 = 1 then 0 else 1)

def dstWN (k j u : ℕ) : ℕ := if ∑ p ∈ range (Sh k).L, dBad k j u p = 0 then 1 else 0

/-- Bit `i` of `Multiscale.Coset.drop pivot` of letter `p` of the label with code `u`. -/
def pkBit (k j u p i : ℕ) : ℕ :=
  wbit u (of k p + (if i < Multiscale.PlanStageSpectra.pivN (kkK k j p) (rr k p) then i else i + 1))

def pkLet (k j u p : ℕ) : ℕ :=
  ∑ i ∈ range (rr k p - 1), pkBit k j u p i * 2 ^ (elK k j - 1 - (ddK k j p + i))

/-- The packed local index of the label with code `u` in key `j`. -/
def pkWN (k j u : ℕ) : ℕ :=
  ∑ p ∈ range (Sh k).L, (if wbit (dmK k j) p = 0 then 0 else pkLet k j u p)

/-! ## The source code -/

theorem srcBit_eq (k e l : ℕ) (he : e < nK k) (hl : l < 2 ^ ell k e) (p : Fin (Sh k).L) (i : ℕ)
    (hi : i < (Sh k).r p) : srcBit k e l p i = (srcLoc k e l p ⟨i, hi⟩).val := by
  have hl' : l < 2 ^ (Sh k).ell (key k e) := hl
  unfold srcBit srcLoc Shape.srcLabel Shape.cosetLabel
  have hw := Multiscale.PlanStageSpectra.wbit_maskCode (key k e).D p
  rw [dmK_eq k e he, hw]
  by_cases hp : p ∈ (key k e).D
  · rw [if_pos hp, if_neg (by norm_num), if_pos hp, ffK_eq k e he, kkK_eq k e he, elK_eq k e he,
      ddK_eq k e he, rr_eq, add_zero]
    exact (ins_bit (Bk k) (key k e) l hl' p hp _ ⟨i, hi⟩).symm
  · rw [if_neg hp, if_pos rfl, if_neg hp, ccK_eq k e he, of_eq]
    exact (Multiscale.PlanStageSpectra.labelCode_bit (Sh k) (key k e).common p ⟨i, hi⟩).symm

theorem src_spec' (k e l : ℕ) (he : e < nK k) (hl : l < 2 ^ ell k e) :
    srcCN k e l = (Sh k).labelCode (srcLoc k e l) := by
  unfold srcCN Shape.labelCode
  rw [← Fin.sum_univ_eq_sum_range (fun p => srcLet k e l p * 2 ^ of k p)]
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [of_eq, loc_expand ((Sh k).r p) (srcLoc k e l p)]
  congr 1
  unfold srcLet
  rw [rr_eq]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [srcBit_eq k e l he hl p i hi', Multiscale.PlanStageTrees.letter_bit _ _ ⟨i, hi'⟩]

/-! ## The destination test -/

theorem dBad_zero (k j : ℕ) (hj : j < nK k) (v : (Sh k).Label) (p : Fin (Sh k).L) :
    dBad k j ((Sh k).labelCode v) p = 0 ↔
      (p ∉ (key k j).D → v p = (key k j).common p) ∧
        (p ∈ (key k j).D → ((Bk k).keyColouring (key k j)).colour p (v p) = 1) := by
  unfold dBad
  rw [dmK_eq k j hj, Multiscale.PlanStageSpectra.wbit_maskCode]
  by_cases hp : p ∈ (key k j).D
  · rw [if_pos hp, if_neg (by norm_num), kkK_eq k j hj, ffK_eq k j hj, dig_code, rr_eq, dotN_loc]
    simp only [hp, not_true_eq_false, IsEmpty.forall_iff, true_and, forall_const]
    rw [Shape.Colouring.colour, ← F_val_one, ZMod.val_add]
    split_ifs with h <;> simp [h]
  · rw [if_neg hp, if_pos rfl, ccK_eq k j hj, dig_code, dig_code]
    simp only [hp, not_false_eq_true, forall_const, IsEmpty.forall_iff, and_true]
    constructor
    · intro h
      split_ifs at h with h1
      · exact (bits ((Sh k).r p)).inj h1
    · intro h; rw [h, if_pos rfl]

theorem dst_spec' (k j : ℕ) (v : (Sh k).Label) (hj : j < nK k) :
    dstWN k j ((Sh k).labelCode v) ≠ 0 ↔ (Bk k).Dst (key k j) v := by
  unfold dstWN
  have h1 : (∑ p ∈ range (Sh k).L, dBad k j ((Sh k).labelCode v) p = 0) ↔
      ∀ p : Fin (Sh k).L, dBad k j ((Sh k).labelCode v) p = 0 := by
    rw [sum_eq_zero_iff]
    constructor
    · intro h p; exact h p (mem_range.2 p.isLt)
    · intro h p hp; exact h ⟨p, mem_range.1 hp⟩
  have h2 : (if ∑ p ∈ range (Sh k).L, dBad k j ((Sh k).labelCode v) p = 0 then 1 else 0) ≠ 0 ↔
      ∑ p ∈ range (Sh k).L, dBad k j ((Sh k).labelCode v) p = 0 := by
    split_ifs with h <;> simp [h]
  rw [h2, h1]
  simp only [dBad_zero k j hj v]
  unfold Shape.Banks.Dst
  constructor
  · intro h; exact ⟨fun p hp => (h p).1 hp, fun p hp => (h p).2 hp⟩
  · intro h p; exact ⟨h.1 p, h.2 p⟩

/-! ## The packed local index -/

theorem pkBit_eq (k j : ℕ) (hj : j < nK k) (v : (Sh k).Label) (p : Fin (Sh k).L) (i : ℕ)
    (hi : i < (Sh k).r p - 1) :
    pkBit k j ((Sh k).labelCode v) p i =
      (Multiscale.Coset.drop ((Sh k).keyPivot (Bk k) (key k j) p) (v p) ⟨i, hi⟩).val := by
  unfold pkBit Multiscale.Coset.drop Shape.keyPivot
  rw [kkK_eq k j hj, rr_eq, ← Multiscale.PlanStageSpectra.pivot_eq, of_eq]
  split_ifs with h
  · rw [Multiscale.Coset.get_of_lt _ _ (by omega)]
    exact (Multiscale.PlanStageSpectra.labelCode_bit (Sh k) v p ⟨i, by omega⟩).symm
  · rw [Multiscale.Coset.get_of_lt _ _ (by omega)]
    exact (Multiscale.PlanStageSpectra.labelCode_bit (Sh k) v p ⟨i + 1, by omega⟩).symm

theorem pk_spec' (k j : ℕ) (v : (Sh k).Label) (hj : j < nK k) :
    pkWN k j ((Sh k).labelCode v) =
      AdaptiveDFT.FlatLabelConvolutionRAM.pack ((Sh k).ell (key k j))
        ((Sh k).localOf (Bk k) (key k j) v) := by
  unfold Shape.localOf
  rw [pack_toLocal, pkWN]
  rw [← Fin.sum_univ_eq_sum_range (fun p => if wbit (dmK k j) p = 0 then 0 else pkLet k j ((Sh k).labelCode v) p)]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ (key k j).D)]
  have h0 : ∑ p ∈ univ.filter (fun p : Fin (Sh k).L => p ∉ (key k j).D),
      (if wbit (dmK k j) p.val = 0 then 0 else pkLet k j ((Sh k).labelCode v) p) = 0 :=
    sum_eq_zero fun p hp => by
      simp only [mem_filter, mem_univ, true_and] at hp
      rw [dmK_eq k j hj, Multiscale.PlanStageSpectra.wbit_maskCode, if_neg hp, if_pos rfl]
  rw [h0, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun p hp => ?_
  rw [dmK_eq k j hj, Multiscale.PlanStageSpectra.wbit_maskCode, if_pos hp, if_neg (by norm_num)]
  unfold pkLet
  rw [rr_eq, elK_eq k j hj, ddK_eq k j hj]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [dif_pos hi', pkBit_eq k j hj v p i hi']

end
end Cube.PlanStageTrees


