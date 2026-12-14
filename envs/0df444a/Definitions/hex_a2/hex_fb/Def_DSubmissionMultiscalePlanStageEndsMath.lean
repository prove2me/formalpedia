-- Prove2me | Definitions.hex_a2.hex_fb.Def_DSubmissionMultiscalePlanStageEndsMath
-- name    : DSubmissionMultiscalePlanStageEndsMath
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:49:14.438242+00:00
-- url     : https://prove2.me/theorems/a2fb114c-2cdc-5db3-adb5-da610fd21dfe
-- title:
--   D module Submission.Multiscale.PlanStageEndsMath
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_42.hex_d3.Def_DSubmissionAdaptiveNativeAdaptiveSignedRoutingRAM
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! # B1 helper: the endpoint charts as numeric column tables

Pure mathematics for `PlanStageEnds.stage_ends'`:

* bits of digit sums (`wbit_digits`, `digits_lt`) and of masks (`mask_wbit`, a local proof
  that avoids the open `PlannerSpec.maskCode_wbit`);
* **the fits decision**: a fitting source (destination) endpoint exists iff the label is red
  (blue) on `D` (`src_exists_iff`, `dst_exists_iff`), using `KeyFacts.keyList_letters` for
  the blue (red) letters at every position of `D`;
* the chart of an endpoint label as `liftColumns` of one column table chosen by one numeric
  bit (`src_chart`, `dst_chart`; for a label that does not fit, the identity table);
* on the plan of width `k`: every local label of a realized key is a red source `srcLoc`
  and a blue destination `dstLoc` (coset coordinates, `KeyFacts.srcLabel_src`,
  `dstLabel_dst`), so all charts of one side of a key are the lift of one column table
  `Tsrc k e` / `Tdst k e` read from the key encoding (`src_entry`, `dst_entry`,
  `freeEnds_eq`). Only these two lemmas see the local-label enumeration. -/

namespace Multiscale.PlanStageEnds
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.ChartDigits
noncomputable section

/-! ## Bits of digit sums -/

theorem wbit_low (x y b c : ℕ) (hb : b < c) : wbit (x + 2 ^ c * y) b = wbit x b := by
  unfold wbit
  have : 2 ^ c * y = 2 ^ b * (2 * (2 ^ (c - b - 1) * y)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega
  rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.add_mul_mod_self_left]

theorem wbit_top (x y b : ℕ) (hx : x < 2 ^ b) : wbit (x + 2 ^ b * y) b = y % 2 := by
  unfold wbit
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b), Nat.div_eq_of_lt hx, zero_add]

theorem wbit_of_lt (x b : ℕ) (hx : x < 2 ^ b) : wbit x b = 0 := by
  unfold wbit; rw [Nat.div_eq_of_lt hx]

theorem digits_lt (c : ℕ → ℕ) (hc : ∀ n, c n < 2) (N : ℕ) :
    ∑ n ∈ range N, c n * 2 ^ n < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    have := hc N
    have : c N * 2 ^ N ≤ 1 * 2 ^ N := Nat.mul_le_mul_right _ (by omega)
    omega

theorem wbit_digits (c : ℕ → ℕ) (hc : ∀ n, c n < 2) (N q : ℕ) :
    wbit (∑ n ∈ range N, c n * 2 ^ n) q = if q < N then c q else 0 := by
  induction N with
  | zero => simp [wbit]
  | succ N ih =>
    rw [sum_range_succ, mul_comm (c N)]
    rcases lt_trichotomy q N with h | h | h
    · rw [wbit_low _ _ _ _ h, ih, if_pos h, if_pos (by omega)]
    · subst h
      rw [wbit_top _ _ _ (digits_lt c hc q), if_pos (by omega), Nat.mod_eq_of_lt (hc q)]
    · rw [if_neg (by omega)]
      apply wbit_of_lt
      have h1 := digits_lt c hc N
      have h2 : 2 ^ N * c N ≤ 2 ^ N * 1 := Nat.mul_le_mul_left _ (by have := hc N; omega)
      have h3 : 2 ^ (N + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at h3
      omega

/-! ## Masks -/

theorem maskCode_digits {L : ℕ} (D : Finset (Fin L)) :
    PlannerSpec.maskCode D = ∑ n ∈ range L,
      (if h : n < L then (if (⟨n, h⟩ : Fin L) ∈ D then 1 else 0) else 0) * 2 ^ n := by
  classical
  unfold PlannerSpec.maskCode
  rw [← Fin.sum_univ_eq_sum_range (fun n => (if h : n < L then
    (if (⟨n, h⟩ : Fin L) ∈ D then 1 else 0) else 0) * 2 ^ n)]
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ D)]
  have h1 : univ.filter (· ∈ D) = D := by ext p; simp
  rw [h1]
  have h2 : ∑ x ∈ univ.filter (fun x : Fin L => x ∉ D),
      (if h : x.val < L then (if (⟨x.val, h⟩ : Fin L) ∈ D then 1 else 0) else 0) * 2 ^ x.val = 0 :=
    sum_eq_zero fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx
      simp [x.isLt, hx]
  rw [h2, add_zero]
  refine sum_congr rfl fun x hx => ?_
  simp [x.isLt, hx]

theorem mask_wbit {L : ℕ} (D : Finset (Fin L)) (q : Fin L) :
    q ∈ D ↔ wbit (PlannerSpec.maskCode D) q.val = 1 := by
  rw [maskCode_digits, wbit_digits _ (fun n => by split_ifs <;> omega), if_pos q.isLt]
  simp only [q.isLt, ↓reduceDIte, Fin.eta]
  split_ifs with h <;> simp [h]

/-! ## Endpoint labels -/

section Labels
variable {S : Shape}

/-! ## The fits decision -/

section Fits
variable (B : S.Banks) (hL : Odd S.L) (σ : S.Key) (hσ : σ ∈ S.keyList B)
include hL hσ

theorem src_exists_iff (v : S.Label) (hc : ∀ p ∉ σ.D, v p = σ.common p) :
    (if σ.D = univ then ∃ x : Shape.PlainData S, S.PlainSrcFits B σ v x
      else ∃ x : Shape.SrcData S, S.SrcFits B σ v x) ↔ ∀ p ∈ σ.D, ¬ S.blueOf B σ ⟨p, v p⟩ := by
  have hodd := (Shape.keyList_valid B σ hσ).1
  have letters := Shape.keyList_letters B σ hσ
  by_cases hU : σ.D = univ
  · rw [if_pos hU]
    constructor
    · rintro ⟨x, hv, hb, -, -⟩ p _ h
      apply x.R.srcRed p
      rw [hb, hv]; exact h
    · intro h
      exact Shape.plain_src_fits_exists B hL σ hodd hU v (fun p => h p (by rw [hU]; exact mem_univ p))
        (fun p => (letters p (by rw [hU]; exact mem_univ p)).1)
  · rw [if_neg hU]
    constructor
    · rintro ⟨x, hv, hD, -, hb, -, -⟩ p hp h
      apply x.R.srcRed p (by rw [hD]; exact hp)
      rw [hb, hv]; exact h
    · intro h
      exact Shape.src_fits_exists B hL σ hodd hU v hc h (fun p hp => (letters p hp).1)

theorem dst_exists_iff (w : S.Label) (hc : ∀ p ∉ σ.D, w p = σ.common p) :
    (if σ.D = univ then ∃ x : Shape.PlainData S, S.PlainDstFits B σ w x
      else ∃ x : Shape.DstData S, S.DstFits B σ w x) ↔ ∀ p ∈ σ.D, S.blueOf B σ ⟨p, w p⟩ := by
  have hodd := (Shape.keyList_valid B σ hσ).1
  have letters := Shape.keyList_letters B σ hσ
  by_cases hU : σ.D = univ
  · rw [if_pos hU]
    constructor
    · rintro ⟨x, hw, hb, -, -⟩ p _
      have := x.R.dstBlue p
      rw [hb, hw] at this; exact this
    · intro h
      exact Shape.plain_dst_fits_exists B hL σ hodd hU w (fun p => h p (by rw [hU]; exact mem_univ p))
        (fun p => (letters p (by rw [hU]; exact mem_univ p)).2)
  · rw [if_neg hU]
    constructor
    · rintro ⟨x, hw, hD, -, hb, -, -⟩ p hp
      have := x.R.dstBlue p (by rw [hD]; exact hp)
      rw [hb, hw] at this; exact this
    · intro h
      exact Shape.dst_fits_exists B hL σ hodd hU w hc h (fun p hp => (letters p hp).2)

end Fits

/-! ## The chart of an endpoint label -/

/-- Inside matrices of the source halves: plain if `hs = 0` (`D = univ`), else pivot. -/
def srcM (dm pt hs : ℕ) (spos ppos : ℕ → ℕ) (isDual : Bool) (i k : ℕ) : ℕ :=
  if hs = 0 then plainMat 0 isDual ppos i k else srcMat 0 isDual dm pt spos i k

/-- Inside matrices of the destination halves. -/
def dstM (L dm pt hs : ℕ) (dpos ppos : ℕ → ℕ) (isDual : Bool) (i k : ℕ) : ℕ :=
  if hs = 0 then plainMat 0 isDual ppos i k else dstMat L 0 isDual dm pt dpos i k

open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)

section Charts
variable (B : S.Banks) (hL : Odd S.L) (σ : S.Key) (hσ : σ ∈ S.keyList B) {m f : ℕ}
  (dm pt hs : ℕ) (ppos : ℕ → ℕ) (hp0 : S.p₀.val = 0)
  (hD : ∀ q : Fin S.L, q ∈ σ.D ↔ wbit dm q.val = 1) (hpt : (S.ptOf σ).val = pt)
  (hhs : S.hsOf σ = hs) (hpp : ∀ k : Fin (S.L - 1), (S.plainPos k).val = ppos k.val)
include hL hσ hp0 hD hpt hhs hpp

theorem src_chart (spos : ℕ → ℕ) (hsp : ∀ k : Fin (S.L - 1), (S.srcPos σ k).val = spos k.val)
    (v : S.Label) (hc : ∀ p ∉ σ.D, v p = σ.common p) (bit : ℕ)
    (hbit : bit = 0 ↔ ∀ p ∈ σ.D, ¬ S.blueOf B σ ⟨p, v p⟩) :
    (S.chartOf m f (S.srcHalvesOf B σ v)).tape = liftColumns (if bit = 0 then
      endTab m S.auxDim S.L (srcM dm pt hs spos ppos false) (srcM dm pt hs spos ppos true)
      else idTab (2 * (m + S.auxDim))) f := by
  have hiff := src_exists_iff B hL σ hσ v hc
  by_cases hb : bit = 0
  · rw [if_pos hb]
    have hr := hbit.1 hb
    by_cases hU : σ.D = univ
    · have hs0 : hs = 0 := by rw [← hhs]; simp [Shape.hsOf, hU]
      have hex : ∃ x, S.PlainSrcFits B σ v x := by have := hiff.2 hr; rwa [if_pos hU] at this
      rw [chartOf_plainSrc_tape B σ v hU hex ppos hpp]
      have e : ∀ isDual, srcM dm pt hs spos ppos isDual = plainMat S.p₀ isDual ppos := fun isDual => by
        funext i k; simp [srcM, hs0, hp0]
      rw [e, e]
    · have hs0 : hs ≠ 0 := by rw [← hhs]; simp [Shape.hsOf, hU]
      have hex : ∃ x, S.SrcFits B σ v x := by have := hiff.2 hr; rwa [if_neg hU] at this
      rw [chartOf_src_tape B σ v hU hex dm pt spos hD hpt hsp]
      have e : ∀ isDual, srcM dm pt hs spos ppos isDual = srcMat S.p₀ isDual dm pt spos := fun isDual => by
        funext i k; simp [srcM, hs0, hp0]
      rw [e, e]
  · rw [if_neg hb]
    apply chartOf_src_none
    by_cases hU : σ.D = univ
    · rw [if_pos hU]; intro hex; exact hb (hbit.2 (hiff.1 (by rw [if_pos hU]; exact hex)))
    · rw [if_neg hU]; intro hex; exact hb (hbit.2 (hiff.1 (by rw [if_neg hU]; exact hex)))

theorem dst_chart (dpos : ℕ → ℕ) (hdp : ∀ k : Fin (S.L - 1), (S.dstPos σ k).val = dpos k.val)
    (w : S.Label) (hc : ∀ p ∉ σ.D, w p = σ.common p) (bit : ℕ)
    (hbit : bit = 0 ↔ ∀ p ∈ σ.D, S.blueOf B σ ⟨p, w p⟩) :
    (S.chartOf m f (S.dstHalvesOf B σ w)).tape = liftColumns (if bit = 0 then
      endTab m S.auxDim S.L (dstM S.L dm pt hs dpos ppos false) (dstM S.L dm pt hs dpos ppos true)
      else idTab (2 * (m + S.auxDim))) f := by
  have hiff := dst_exists_iff B hL σ hσ w hc
  by_cases hb : bit = 0
  · rw [if_pos hb]
    have hr := hbit.1 hb
    by_cases hU : σ.D = univ
    · have hs0 : hs = 0 := by rw [← hhs]; simp [Shape.hsOf, hU]
      have hex : ∃ x, S.PlainDstFits B σ w x := by have := hiff.2 hr; rwa [if_pos hU] at this
      rw [chartOf_plainDst_tape B σ w hU hex ppos hpp]
      have e : ∀ isDual, dstM S.L dm pt hs dpos ppos isDual = plainMat S.p₀ isDual ppos :=
        fun isDual => by funext i k; simp [dstM, hs0, hp0]
      rw [e, e]
    · have hs0 : hs ≠ 0 := by rw [← hhs]; simp [Shape.hsOf, hU]
      have hex : ∃ x, S.DstFits B σ w x := by have := hiff.2 hr; rwa [if_neg hU] at this
      rw [chartOf_dst_tape B σ w hU hex dm pt dpos hD hpt hdp]
      have e : ∀ isDual, dstM S.L dm pt hs dpos ppos isDual = dstMat S.L S.p₀ isDual dm pt dpos :=
        fun isDual => by funext i k; simp [dstM, hs0, hp0]
      rw [e, e]
  · rw [if_neg hb]
    apply chartOf_dst_none
    by_cases hU : σ.D = univ
    · rw [if_pos hU]; intro hex; exact hb (hbit.2 (hiff.1 (by rw [if_pos hU]; exact hex)))
    · rw [if_neg hU]; intro hex; exact hb (hbit.2 (hiff.1 (by rw [if_neg hU]; exact hex)))

end Charts

end Labels


/-! ## The plan of width `k` -/

section Plan
open PlannerSpec WidthPlan
open AdaptiveDFT.AdaptiveSignedRoutingRAM (liftColumns)

/-- Entry `i` of a word tape (zero outside). -/
def lk (T : Tape ℕ) (i : ℕ) : ℕ := T.look i 0

theorem finTab_lk (n : ℕ) (g : Fin n → ℕ) (i : Fin n) : lk (finTab n g) i.val = g i := by
  unfold lk finTab; rw [Tape.look_tab, if_pos i.isLt, dif_pos i.isLt]

/-- The encoding of key `e`. -/
abbrev KE (k e : ℕ) : KeyEnc.T := keyEnc k (key k e)
/-- Letter widths, offsets and the plain order (tapes of earlier stages). -/
def ppT (k : ℕ) : Tape ℕ := (keyTab k).2
/-- Fields of the key encoding. -/
def dmE (k e : ℕ) : ℕ := (KE k e).1.1
def ellE (k e : ℕ) : ℕ := (KE k e).1.2.2
def ptE (k e : ℕ) : ℕ := (KE k e).2.2.1.1
def hsE (k e : ℕ) : ℕ := (KE k e).2.2.1.2.2.1
def spT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.1.1
def dpT (k e : ℕ) : Tape ℕ := (KE k e).2.2.2.1.2.1

/-- The source column table of key `e`. -/
def Tsrc (k e : ℕ) : Tape (ℕ × ℕ) :=
  endTab (m k) (a k) (Policy.L k) (srcM (dmE k e) (ptE k e) (hsE k e) (lk (spT k e)) (lk (ppT k)) false)
    (srcM (dmE k e) (ptE k e) (hsE k e) (lk (spT k e)) (lk (ppT k)) true)
/-- The destination column table of key `e`. -/
def Tdst (k e : ℕ) : Tape (ℕ × ℕ) :=
  endTab (m k) (a k) (Policy.L k)
    (dstM (Policy.L k) (dmE k e) (ptE k e) (hsE k e) (lk (dpT k e)) (lk (ppT k)) false)
    (dstM (Policy.L k) (dmE k e) (ptE k e) (hsE k e) (lk (dpT k e)) (lk (ppT k)) true)
theorem key_mem (k e : ℕ) (he : e < nK k) : key k e ∈ (Sh k).keyList (Bk k) := by
  unfold key
  rw [List.getD_eq_getElem _ _ he]
  exact List.getElem_mem he


variable (k e : ℕ)



theorem p0_eq : (Sh k).p₀.val = 0 := rfl
theorem pt_eq : ((Sh k).ptOf (key k e)).val = ptE k e := by simp only [ptE, KE, keyEnc]
theorem hs_eq : (Sh k).hsOf (key k e) = hsE k e := by simp only [hsE, KE, keyEnc]
theorem ell_eq : ellE k e = ell k e := by simp only [ellE, KE, keyEnc, ell]
theorem pp_lk (i : Fin ((Sh k).L - 1)) : ((Sh k).plainPos i).val = lk (ppT k) i.val :=
  (finTab_lk _ (fun i => ((Sh k).plainPos i).val) i).symm
theorem sp_lk (i : Fin ((Sh k).L - 1)) : ((Sh k).srcPos (key k e) i).val = lk (spT k e) i.val :=
  (finTab_lk _ (fun i => ((Sh k).srcPos (key k e) i).val) i).symm
theorem dp_lk (i : Fin ((Sh k).L - 1)) : ((Sh k).dstPos (key k e) i).val = lk (dpT k e) i.val :=
  (finTab_lk _ (fun i => ((Sh k).dstPos (key k e) i).val) i).symm



theorem dm_iff (q : Fin (Sh k).L) : q ∈ (key k e).D ↔ wbit (dmE k e) q.val = 1 := mask_wbit _ q

/-- **Source endpoint chart of every local label** of a realized key: the coset source labels are
red sources, so the chart is the source column table (independent of the label). -/
theorem src_entry (he : e < nK k) (l : ℕ) :
    ((Sh k).chartOf (m k) (f k) (srcE k e l)).tape = liftColumns (Tsrc k e) (f k) := by
  have hσ := key_mem k e he
  have hs := Shape.srcLabel_src (Bk k) (key k e) hσ (Shape.unpackLocal (ell k e) l)
  have h := src_chart (Bk k) (hL k) (key k e) hσ (dmE k e) (ptE k e) (hsE k e) (lk (ppT k))
    (p0_eq k) (dm_iff k e) (pt_eq k e) (hs_eq k e) (pp_lk k) (lk (spT k e)) (sp_lk k e)
    (m := m k) (f := f k) (srcLoc k e l) hs.1 0
    ⟨fun _ p hp => Shape.src_red (Bk k) (key k e) _ hs p hp, fun _ => rfl⟩
  rw [if_pos rfl] at h
  exact h

/-- **Destination endpoint chart of every local label**: the coset destination labels are blue. -/
theorem dst_entry (he : e < nK k) (l : ℕ) :
    ((Sh k).chartOf (m k) (f k) (dstE k e l)).tape = liftColumns (Tdst k e) (f k) := by
  have hσ := key_mem k e he
  have hd : (Bk k).Dst (key k e) (dstLoc k e l) :=
    Shape.dstLabel_dst (Bk k) (key k e) hσ (Shape.unpackLocal (ell k e) l)
  have h := dst_chart (Bk k) (hL k) (key k e) hσ (dmE k e) (ptE k e) (hsE k e) (lk (ppT k))
    (p0_eq k) (dm_iff k e) (pt_eq k e) (hs_eq k e) (pp_lk k) (lk (dpT k e)) (dp_lk k e)
    (m := m k) (f := f k) (dstLoc k e l) hd.1 0
    ⟨fun _ p hp => by unfold Shape.blueOf; dsimp only; exact hd.2 p hp, fun _ => rfl⟩
  rw [if_pos rfl] at h
  exact h

/-- The endpoint stage value as column lifts of the two tables of every key. -/
theorem freeEnds_eq (k : ℕ) : freeEnds k = Tape.tab (nK k) fun e =>
    (Tape.tab (2 ^ ell k e) fun _ => liftColumns (Tsrc k e) (f k),
     Tape.tab (2 ^ ell k e) fun _ => liftColumns (Tdst k e) (f k)) :=
  PlanCanList.tab_congr fun e he => by
    rw [PlanCanList.tab_congr fun l _ => src_entry k e he l, PlanCanList.tab_congr fun l _ => dst_entry k e he l]

end Plan

end
end Multiscale.PlanStageEnds


