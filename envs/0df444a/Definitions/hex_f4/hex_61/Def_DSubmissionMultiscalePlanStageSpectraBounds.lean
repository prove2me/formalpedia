-- Prove2me | Definitions.hex_f4.hex_61.Def_DSubmissionMultiscalePlanStageSpectraBounds
-- name    : DSubmissionMultiscalePlanStageSpectraBounds
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:30:18.893614+00:00
-- url     : https://prove2.me/theorems/f4615d3f-f702-52c2-84db-ae16e8b28641
-- title:
--   D module Submission.Multiscale.PlanStageSpectraBounds
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_66.hex_80.Def_DSubmissionMultiscalePlanStageSpectraGrain
import Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_42.hex_05.Def_DSubmissionAdaptiveEnvelopeTransfer
import Definitions.hex_fd.hex_22.Def_DSubmissionAdaptiveEnvelopeWalsh
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler

set_option autoImplicit false

/-! # Size bounds and table read-backs for the spectra stage (work item C2, helper)

Everything the `Dry` derivation of `PlanStageSpectra` needs to know about the planner tables
of width `k`, with `Λ = labelBits k`:
* bit positions: `L, ell, dOff p, off p + r p ≤ Λ`, `d ≤ Λ + 1`;
* words: letter codes `≤ 2^r ≤ 2^Λ`, label codes `< 2^Λ`, mask codes `< 2^L`;
* lengths: `nK ≤ 2^(2Λ)`, bank form lists `≤ Φ = 2^L (Λ + 1) + 1`;
* all of these are `Small small` and `Small 2^k` (`labelBits_lin`);
* read-backs of the key encoding, the block states and the bank (`Fsel`, `fsel`). -/

namespace Multiscale.PlanStageSpectra
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open Multiscale.WidthPlan Multiscale.PlannerSpec
open Multiscale.ChartDigits (wbit wbit_lt)
noncomputable section

/-! ## Shape facts -/

section ShapeFacts
variable (S : Shape)

theorem off_add_le (p : Fin S.L) : S.off p + S.r p ≤ S.labelBits := by
  unfold Shape.off Shape.labelBits
  rw [add_comm, ← sum_insert (f := S.r) (s := univ.filter (fun q : Fin S.L => q < p)) (a := p)
    (by simp)]
  exact sum_le_sum_of_subset (subset_univ _)

theorem r_le_lb (p : Fin S.L) : S.r p ≤ S.labelBits := (Nat.le_add_left _ _).trans (off_add_le S p)

theorem ell_le_lb (σ : S.Key) : S.ell σ ≤ S.labelBits := by
  unfold Shape.ell Shape.labelBits
  exact (sum_le_sum fun p _ => Nat.sub_le _ _).trans (sum_le_sum_of_subset (subset_univ _))

theorem dOff_le_ell (σ : S.Key) (p : Fin S.L) : S.dOff σ p ≤ S.ell σ := by
  unfold Shape.dOff Shape.ell
  exact sum_le_sum_of_subset (filter_subset _ _)

theorem keyList_len (B : S.Banks) : (S.keyList B).length ≤ 2 ^ S.labelBits * 2 ^ S.labelBits := by
  unfold Shape.keyList
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_map]
  unfold Shape.freePairs
  refine (List.length_filter_le _ _).trans (le_of_eq ?_)
  unfold Shape.pairList
  rw [List.length_flatMap]
  simp only [List.length_map, S.labels_length]
  rw [List.map_const', List.sum_replicate, S.labels_length, smul_eq_mul]

theorem block_card_le (i : ℕ) : S.size i ≤ S.L := by
  unfold Shape.size
  exact (card_le_univ _).trans (by simp)

theorem forms_len (i s : ℕ) (hs : s ≤ S.size i) :
    (S.greedyBanks.forms i s).length ≤ 2 ^ S.L * (S.labelBits + 1) + 1 := by
  refine (S.greedyBanks_forms_length i s).trans ?_
  have h1 : ∑ p ∈ S.block i, S.r p ≤ S.labelBits := sum_le_sum_of_subset (subset_univ _)
  have h2 : 2 ^ s ≤ 2 ^ S.L := Nat.pow_le_pow_right (by norm_num) (hs.trans (block_card_le S i))
  have := Nat.mul_le_mul h2 (Nat.add_le_add_right h1 1)
  omega

theorem loc_lt (r : ℕ) (ℓ : Binary.Bits r) : (Binary.bits r).loc ℓ < 2 ^ r := (Binary.bits r).bd ℓ

theorem local_card_le (σ : S.Key) (i : ℕ) : (σ.local i).card ≤ S.size i :=
  card_le_card inter_subset_right

end ShapeFacts

/-! ## Width-`k` facts -/

/-- The bit bound. -/
abbrev lb (k : ℕ) : ℕ := (Sh k).labelBits

/-- The bank length bound. -/
def Φ (k : ℕ) : ℕ := 2 ^ (Sh k).L * (lb k + 1) + 1

theorem L_le_lb (k : ℕ) : (Sh k).L ≤ lb k := by
  unfold lb Shape.labelBits
  calc (Sh k).L = ∑ _p : Fin (Sh k).L, 1 := by simp
    _ ≤ _ := sum_le_sum fun p _ => r_pos k p

theorem d_le_lb (k : ℕ) : (Sh k).d ≤ lb k + 1 :=
  (PlanCanParams.blocks_le _).trans (Nat.add_le_add_right (L_le_lb k) 1)

theorem nK_le (k : ℕ) : nK k ≤ 2 ^ (2 * lb k) := by
  rw [two_mul, pow_add]; exact keyList_len _ _

theorem pow_lb_small (k : ℕ) : 2 ^ (2 * lb k) ≤ small k := by
  have : 2 ^ (2 * lb k) ≤ 2 ^ smallExp k :=
    Nat.pow_le_pow_right (by norm_num) (by
      have : lb k = WidthPlan.labelBits k := rfl
      unfold smallExp; omega)
  unfold small; omega

theorem pow_lb_le (k : ℕ) : 2 ^ lb k ≤ 2 ^ (2 * lb k) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem lb_lt (k : ℕ) : lb k < 2 ^ lb k := Nat.lt_two_pow_self

theorem Φ_le (k : ℕ) : Φ k ≤ 2 * 2 ^ (2 * lb k) := by
  have h1 : 2 ^ (Sh k).L ≤ 2 ^ lb k := Nat.pow_le_pow_right (by norm_num) (L_le_lb k)
  have h2 : lb k + 1 ≤ 2 ^ lb k := lb_lt k
  have h3 : 2 ^ (2 * lb k) = 2 ^ lb k * 2 ^ lb k := by rw [two_mul, pow_add]
  have := Nat.mul_le_mul h1 h2
  have : 1 ≤ 2 ^ lb k := Nat.one_le_two_pow
  unfold Φ; nlinarith

/-- `2^(c·Λ)` is polynomial in the bench size `2^k`. -/
theorem powlb (c : ℕ) : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ (c * lb k) := by
  obtain ⟨C, hC⟩ := PlanCanParams.labelBits_lin
  exact (PlanCanParams.pow_lin (c * C)).mono fun k =>
    Nat.pow_le_pow_right (by norm_num) (by
      have := hC k; unfold lb; rw [mul_assoc]; exact Nat.mul_le_mul_left _ this)

theorem smallS_pow : Small small fun k => 2 ^ (2 * lb k) := (Small.self _).mono pow_lb_small

theorem smallB_pow : Small (fun k : ℕ => 2 ^ k) fun k => 2 ^ (2 * lb k) := powlb 2

/-- Every quantity below `c·2^(2Λ) + c` is `Small` in both measures. -/
theorem small_both (F : ℕ → ℕ) (c : ℕ) (h : ∀ k, F k ≤ c * 2 ^ (2 * lb k) + c) :
    Small small F ∧ Small (fun k : ℕ => 2 ^ k) F :=
  ⟨(((Small.const _ c).mul smallS_pow).add (Small.const _ c)).mono h,
    (((Small.const _ c).mul smallB_pow).add (Small.const _ c)).mono h⟩

/-! ## Read-backs -/

theorem p0_eq (k : ℕ) : ((Sh k).p₀).val = 0 := rfl

theorem blank_len : (Ty.blank (a w)).len = 0 := rfl

theorem blank_look (j : ℕ) : (Ty.blank (a w)).look j 0 = 0 := by
  simp [Ty.blank, Tape.look, Tape.empty]

theorem key_enc (k e : ℕ) (he : e < nK k) :
    (keyTab k).1.look e (Ty.blank KeyEnc) = keyEnc k (key k e) := by
  simp [keyTab, Tape.look_tab, he]

theorem states_look (k : ℕ) (σ : (Sh k).Key) (i : ℕ) (hi : i < (Sh k).d) :
    (PlanCanList.ofList (0, 0, 0) ((Sh k).keyStates σ)).look i (Ty.blank (p w (p w w))) =
      ((σ.local i).card, σ.form ⟨i, hi⟩, σ.flip ⟨i, hi⟩) := by
  have hb : Ty.blank (p w (p w w)) = ((0 : ℕ), (0 : ℕ), (0 : ℕ)) := rfl
  rw [hb, PlanCanList.ofList_look]
  have hl : i < ((Sh k).keyStates σ).length := by simp [Shape.keyStates, hi]
  rw [List.getD_eq_getElem _ _ hl]
  simp [Shape.keyStates]

/-- The bank tape of block `i` of a key. -/
theorem Fsel_eq (k : ℕ) (σ : (Sh k).Key) (i : ℕ) (hi : i < (Sh k).d) :
    Fsel (codes k).2 (PlanCanList.ofList (0, 0, 0) ((Sh k).keyStates σ)) i =
      PlanCanList.ofList 0 (((Bk k).forms i (σ.local i).card).map (Sh k).labelCode) := by
  unfold Fsel
  rw [states_look k σ i hi]
  have hs : (σ.local i).card < (Sh k).size i + 1 := Nat.lt_succ_of_le (local_card_le _ σ i)
  simp [codes, Tape.look_tab, hi, hs]

theorem fsel_eq (k : ℕ) (σ : (Sh k).Key) (i : ℕ) (hi : i < (Sh k).d) :
    fsel (PlanCanList.ofList (0, 0, 0) ((Sh k).keyStates σ)) i = σ.form ⟨i, hi⟩ := by
  unfold fsel; rw [states_look k σ i hi]

/-- Any bank entry is the code list of a bank entry, or blank. -/
theorem Fsel_cases (k : ℕ) (st : Tape (ℕ × ℕ × ℕ)) (i : ℕ) :
    Fsel (codes k).2 st i = Ty.blank (a w) ∨
      ∃ s ≤ (Sh k).size i, Fsel (codes k).2 st i =
        PlanCanList.ofList 0 (((Bk k).forms i s).map (Sh k).labelCode) := by
  unfold Fsel
  by_cases hi : i < (Sh k).d
  · by_cases hs : (st.look i (Ty.blank (p w (p w w)))).1 < (Sh k).size i + 1
    · right
      exact ⟨_, Nat.le_of_lt_succ hs, by simp [codes, Tape.look_tab, hi, hs]⟩
    · left
      simp [codes, Tape.look_tab, hi, hs]; rfl
  · left
    simp [codes, Tape.look_tab, hi]; rfl

theorem Fsel_len (k : ℕ) (st : Tape (ℕ × ℕ × ℕ)) (i : ℕ) : (Fsel (codes k).2 st i).len ≤ Φ k := by
  rcases Fsel_cases k st i with h | ⟨s, hs, h⟩
  · rw [h, blank_len]; exact Nat.zero_le _
  · rw [h, PlanCanList.ofList_len, List.length_map]
    exact forms_len _ i s hs

theorem Fsel_code (k : ℕ) (st : Tape (ℕ × ℕ × ℕ)) (i j : ℕ) :
    (Fsel (codes k).2 st i).look j 0 < 2 ^ lb k := by
  rcases Fsel_cases k st i with h | ⟨s, _, h⟩
  · rw [h, blank_look]; exact Nat.one_le_two_pow
  · rw [h, PlanCanList.ofList_look]
    by_cases hj : j < (((Bk k).forms i s).map (Sh k).labelCode).length
    · rw [List.getD_eq_getElem _ _ hj, List.getElem_map]; exact Shape.labelCode_lt _ _
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.one_le_two_pow

end
end Multiscale.PlanStageSpectra


