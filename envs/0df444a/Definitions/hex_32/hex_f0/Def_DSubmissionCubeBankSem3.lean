-- Prove2me | Definitions.hex_32.hex_f0.Def_DSubmissionCubeBankSem3
-- name    : DSubmissionCubeBankSem3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:50:37.170885+00:00
-- url     : https://prove2.me/theorems/32f008b2-e85e-54a0-9039-751331d9fde7
-- title:
--   D module Submission.Cube.BankSem
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e7.hex_1a.Def_DSubmissionCubeBankRAM3
import Definitions.hex_bf.hex_2e.Def_DSubmissionCubeAlgebraProofs2
import Definitions.hex_32.hex_d6.Def_DSubmissionCubeScheduleProofs2
import Definitions.hex_ac.hex_38.Def_DSubmissionAdaptiveNativeRectangleAxisEnvelope3
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_17.hex_6f.Def_DSubmissionAdaptiveNativePackedMiddleSemantics
import Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge
import Definitions.hex_62.hex_86.Def_DSubmissionCubeDelayedProofs2
import Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
import Definitions.hex_39.hex_02.Def_DSubmissionCubeLoopProofs3
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # Values of the cube bank stages

The value-level semantics of the bank stages of `Cube.BankRAM`: a vertex row (a
`W × 1 × V` bank) is read as the label-indexed row family `dR V r : ℕ → Row V`, on which
`Query V` acts labelwise (Pi module). Ingress gauge, split, grade sign, merge and readout
are computed exactly. -/

namespace Cube.BankSem
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT
open AdaptiveDFT.MiddleGradeInjectionRAM (Bank Data)
open AdaptiveDFT.PackedMiddleSemantics (Row Query signAt)
open Cube.Design (RowBank St Program)
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open Cube.BankRAM
noncomputable section

/-- A label-indexed row family. -/
abbrev LRow (V : ℕ) := ℕ → Row V

/-- The row family of a vertex row: label `l`, its unique row, coordinate `i`. -/
def dR (V : ℕ) (r : RowBank.T) : LRow V :=
  fun l i => ((r.look l (Tape.empty _)).look 0 (Tape.empty _)).look i.val 0

/-- Cell `(l, r, x)` of a bank. -/
def cell (U : Data) (l r x : ℕ) : ℂ := ((U.look l (Tape.empty _)).look r (Tape.empty _)).look x 0

theorem look_empty {α : Type*} (i : ℕ) (z : α) : (Tape.empty α).look i z = z :=
  Tape.look_of_le _ _ (Nat.zero_le _)


/-- Ingress gauge. -/
theorem cell_image0 (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (U : Data) (l r x : ℕ) (hr : r < P.len)
    (hx : x < G.len) :
    cell (MiddleGaugeReadoutRAM.image 0 1 P G U) l r x = signAt G x * cell U l r x := by
  unfold cell MiddleGaugeReadoutRAM.image
  by_cases hl : l < U.len
  · simp only [Tape.look_tab, if_pos hl, if_pos hr, if_pos hx, MiddleGaugeReadoutRAM.value,
      if_true, one_mul, signAt]
    split <;> simp
  · simp only [Tape.look_tab, if_neg hl, look_empty, mul_zero]
    rw [Tape.look_of_le _ _ (not_lt.1 hl), look_empty, look_empty]; simp

/-- Readout gauge. -/
theorem cell_image1 (c : ℂ) (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (Y : Data) (l r x : ℕ) (hl : l < Y.len)
    (hr : r < P.len) (hx : x < G.len) :
    cell (MiddleGaugeReadoutRAM.image 1 c P G Y) l r x =
      c * (signAt G x * cell Y l (P.look r 0) (G.look x (0, 0)).1) := by
  unfold cell MiddleGaugeReadoutRAM.image
  simp only [Tape.look_tab, if_pos hl, if_pos hr, if_pos hx, MiddleGaugeReadoutRAM.value,
    one_ne_zero, if_false, signAt]
  split <;> simp

theorem dR_split (n : ℕ) (X : Data) (V : ℕ) (r : ℕ) (hr : r < n) (l : ℕ) (i : Fin V) :
    dR V ((splitV n X).look r (Tape.empty _)) l i = cell X l r i.val := by
  unfold dR splitV cell
  by_cases hl : l < X.len
  · simp only [Tape.look_tab, if_pos hr, if_pos hl, zero_lt_one, if_true]
  · simp only [Tape.look_tab, if_pos hr, if_neg hl, look_empty]
    rw [Tape.look_of_le _ _ (not_lt.1 hl), look_empty, look_empty]

theorem dR_neg (V V' : ℕ) (hV : V' ≤ V) (r : RowBank.T) : dR V' (negV V r) = -dR V' r := by
  funext l i
  unfold dR negV MiddleGaugeReadoutRAM.image
  have hi : i.val < V := lt_of_lt_of_le i.isLt hV
  by_cases hl : l < r.len
  · simp only [Tape.look_tab, if_pos hl, zero_lt_one, if_true, Tape.len_tab, hi,
      MiddleGaugeReadoutRAM.value, if_true, Pi.neg_apply]
    simp
  · simp only [Tape.look_tab, if_neg hl, look_empty, Pi.neg_apply]
    rw [Tape.look_of_le _ _ (not_lt.1 hl), look_empty, look_empty]; simp

theorem dR_sign (V V' : ℕ) (hV : V' ≤ V) (par : Tape ℕ) (R : Tape Data) (k : ℕ) (hk : k < R.len) :
    dR V' ((signV V par R).look k (Tape.empty _)) =
      if par.look k 0 = 0 then dR V' (R.look k (Tape.empty _)) else -dR V' (R.look k (Tape.empty _)) := by
  unfold signV
  rw [Tape.look_tab, if_pos hk]
  split_ifs
  · rfl
  · exact dR_neg V V' hV _

theorem cell_merge (W : ℕ) (R : Tape Data) (V : ℕ) (l r : ℕ) (hl : l < W) (hr : r < R.len) (i : Fin V) :
    cell (mergeV W R) l r i.val = dR V (R.look r (Tape.empty _)) l i := by
  unfold cell mergeV dR
  simp only [Tape.look_tab, if_pos hl, if_pos hr]

/-! ## Dropping the padding identity -/

open AdaptiveDFT.PackedWalshGauge (physicalQuery physical_comm address axes Tagged)

theorem word_image {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [Ring R] (g : κ → ι)
    (hg : Function.Injective g) (Q : ι → R) (hc : ∀ i j, Commute (Q i) (Q j)) (S : Finset κ) :
    MiddleLayer.word Q hc (S.image g) = MiddleLayer.word (Q ∘ g) (fun _ _ => hc _ _) S := by
  unfold MiddleLayer.word
  induction S using Finset.induction_on with
  | empty => simp only [Finset.image_empty, Finset.noncommProd_empty]; rfl
  | insert a S ha ih =>
    simp only [Finset.image_insert]
    rw [Finset.noncommProd_insert_of_notMem' _ _ _ _ (by simpa [hg.eq_iff] using ha), ih]
    exact (Finset.noncommProd_insert_of_notMem' _ _ _ _ ha).symm

/-- `Cube.Design.cube_word`, proved. -/
theorem cube_word_proof {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) :
    MiddleLayer.word (Cube.Design.cubeQuery a f hm) (Cube.Design.cube_comm a f hm) univ =
      MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) univ := by
  let g : Fin m → Fin (2 * t) := fun j => j.castSucc.cast hm.symm
  have hg : Function.Injective g := by
    intro i j hij; simpa [g, Fin.ext_iff] using hij
  let L : Fin (2 * t) := (Fin.last m).cast hm.symm
  have hL : L ∉ univ.image g := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro j hj
    have := congrArg Fin.val hj
    simp [g, L] at this
    omega
  have hU : (univ : Finset (Fin (2 * t))) = insert L (univ.image g) := by
    ext x
    simp only [mem_univ, mem_insert, mem_image, true_and, true_iff]
    by_cases hx : x.val = m
    · left; ext; simp [L, hx]
    · right; exact ⟨⟨x.val, by omega⟩, by ext; simp [g]⟩
  have e1 : MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) univ =
      MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) (insert L (univ.image g)) := by
    unfold MiddleLayer.word; exact Finset.noncommProd_congr hU (fun _ _ => rfl) _
  rw [e1]
  unfold MiddleLayer.word
  symm
  refine (Finset.noncommProd_insert_of_notMem' _ _ _ _ hL).trans ?_
  have hQL : physicalQuery a f hm L = 1 := PackedWalshGauge.physical_identity a f hm
  rw [hQL, mul_one]
  have := word_image g hg (physicalQuery a f hm) (physical_comm a f hm) univ
  unfold MiddleLayer.word at this
  exact this.trans rfl

/-! ## Rows on the cube -/

open Cube.LoopProofs (mask_lt mask_inj)

/-- The row families of a vertex tape, indexed by subsets. -/
def rowsOf (V m : ℕ) (R : Tape Data) : Finset (Fin m) → LRow V :=
  fun S => dR V (R.look (Cube.Schedule.mask m S) (Tape.empty _))

theorem rows_signV {m : ℕ} (V V' : ℕ) (hV : V' ≤ V) (par : Tape ℕ) (R : Tape Data) (hR : R.len = 2 ^ m)
    (hpar : ∀ S : Finset (Fin m), par.look (Cube.Schedule.mask m S) 0 = 0 ↔ Even S.card) :
    rowsOf V' m (signV V par R) = Cube.Algebra.gradeSign (rowsOf V' m R) := by
  funext S
  unfold rowsOf Cube.Algebra.gradeSign
  rw [dR_sign V V' hV par R _ (hR ▸ mask_lt S)]
  split_ifs with h
  · rw [((hpar S).1 h).neg_one_pow, one_smul]
  · have ho : Odd S.card := Nat.not_even_iff_odd.1 (fun he => h ((hpar S).2 he))
    rw [ho.neg_one_pow, neg_one_smul]

/-- The ingress row families: the gauge sign times the input rows. -/
def ingress (V m : ℕ) (G : Tape (ℕ × ℕ)) (U : Data) : Finset (Fin m) → LRow V :=
  fun S l i => signAt G i.val * cell U l (Cube.Schedule.mask m S) i.val

theorem rows_split0 {m : ℕ} (V : ℕ) (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (U : Data) (hP : P.len = 2 ^ m)
    (hG : V ≤ G.len) :
    rowsOf V m (splitV P.len (MiddleGaugeReadoutRAM.image 0 1 P G U)) = ingress V m G U := by
  funext S l i
  unfold rowsOf ingress
  rw [dR_split _ _ _ _ (hP ▸ mask_lt S), cell_image0 _ _ _ _ _ _ (hP ▸ mask_lt S)
    (lt_of_lt_of_le i.isLt hG)]

variable {Pl C A : Ty}

theorem rows_state0 {m : ℕ} (V : ℕ) (bp : (BPlan Pl).T) (U : Data) (hP : bp.2.2.1.len = 2 ^ m)
    (hG : V ≤ bp.2.2.2.len) (hpar : ∀ S : Finset (Fin m), bp.2.1.2.look (Cube.Schedule.mask m S) 0 = 0 ↔ Even S.card) :
    rowsOf V m (state0 (C := C) (A := A) bp U).1 =
      Cube.Algebra.gradeSign (ingress V m bp.2.2.2 U) := by
  unfold state0
  dsimp only
  rw [rows_signV _ _ hG _ _ (by rw [splitV_len, hP]) hpar, rows_split0 V _ _ U hP hG]

theorem rows_signSt {m : ℕ} (V : ℕ) (bp : (BPlan Pl).T) (s : (St C A).T) (hs : s.1.len = 2 ^ m)
    (hG : V ≤ bp.2.2.2.len) (hpar : ∀ S : Finset (Fin m), bp.2.1.2.look (Cube.Schedule.mask m S) 0 = 0 ↔ Even S.card) :
    rowsOf V m (signSt bp s).1 = Cube.Algebra.gradeSign (rowsOf V m s.1) :=
  rows_signV _ _ hG _ _ hs hpar

/-! ## The bank value -/

/-- The output of one bank is the unnormalized Walsh transform of every input row, at every
physical address, given the three pass results as row-family identities. -/
theorem bank_value {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (odd : Odd m)
    (bp : (BPlan Pl).T) (U : Data) (s1 s2 s3 : (St C A).T)
    (hP : bp.2.2.1.len = 2 ^ m) (hPc : ∀ S : Finset (Fin m), bp.2.2.1.look (Cube.Schedule.mask m S) 0 = Cube.Schedule.mask m Sᶜ)
    (hpar : ∀ S : Finset (Fin m), bp.2.1.2.look (Cube.Schedule.mask m S) 0 = 0 ↔ Even S.card)
    (hG : bp.2.2.2 = MiddleGaugeTableRAM.table (m + a) f) (he : bp.2.1.1 = (m + a) * f)
    (hl1 : s1.1.len = 2 ^ m) (hl2 : s2.1.len = 2 ^ m) (hl3 : s3.1.len = 2 ^ m)
    (h1 : rowsOf (2 ^ (2 * (m + a) * f)) m s1.1 = Cube.Algebra.runRows (Cube.Design.cubeQuery a f hm) 1
      (Cube.Schedule.upEdges m) (rowsOf _ m (state0 (C := C) (A := A) bp U).1))
    (h2 : rowsOf (2 ^ (2 * (m + a) * f)) m s2.1 = Cube.Algebra.runRows (Cube.Design.cubeQuery a f hm) 1
      (Cube.Schedule.downEdges m) (rowsOf _ m (signSt bp s1).1))
    (h3 : rowsOf (2 ^ (2 * (m + a) * f)) m s3.1 = Cube.Algebra.runRows (Cube.Design.cubeQuery a f hm) 1
      (Cube.Schedule.upEdges m) (rowsOf _ m (signSt bp s2).1))
    (l : ℕ) (hl : l < U.len) (S : Finset (Fin m)) (x : PairedWalshProduct.Address (Tagged m a f)) :
    cell (MiddleGaugeReadoutRAM.image 1 ((2 : ℂ) ^ bp.2.1.1) bp.2.2.1 bp.2.2.2 (mergeV U.len s3.1))
        l (Cube.Schedule.mask m S) (address m a f x).val =
      (Matrix.mulVec (Binary.wal (Fin (2 * (m + a) * f)))
        (fun y => cell U l (Cube.Schedule.mask m S) ((Binary.bits (2 * (m + a) * f)).toIx y).val)) (axes m a f x) := by
  set V := 2 ^ (2 * (m + a) * f)
  set Q := Cube.Design.cubeQuery a f hm
  have hc := Cube.Design.cube_comm a f hm
  have hGl : bp.2.2.2.len = V := by rw [hG]; exact MiddleGaugeTableRAM.table_len _ _
  have hGV : V ≤ bp.2.2.2.len := hGl.ge
  -- the three passes
  have hthree : rowsOf V m s3.1 = Cube.Algebra.threePass Q hc (ingress V m bp.2.2.2 U) := by
    rw [h3, rows_signSt V bp s2 hl2 hGV hpar, h2, rows_signSt V bp s1 hl1 hGV hpar, h1,
      rows_state0 V bp U hP hGV hpar,
      Cube.Algebra.runRows_up_proof Q hc 1 _ Cube.ScheduleProofs.upEdges_valid_proof
        Cube.ScheduleProofs.upEdges_up_proof Cube.ScheduleProofs.upEdges_rising_proof,
      Cube.Algebra.runRows_down_proof Q hc _ Cube.ScheduleProofs.downEdges_valid_proof
        Cube.ScheduleProofs.downEdges_up_proof Cube.ScheduleProofs.downEdges_rising_proof,
      Cube.Algebra.runRows_up_proof Q hc 1 _ Cube.ScheduleProofs.upEdges_valid_proof
        Cube.ScheduleProofs.upEdges_up_proof Cube.ScheduleProofs.upEdges_rising_proof,
      ← Cube.Algebra.up_neg_proof]
    rfl
  have hword := Cube.Algebra.three_pass_proof Q hc (Cube.Design.cube_invol a f hm)
    (ingress V m bp.2.2.2 U) Sᶜ
  rw [compl_compl] at hword
  -- readout
  have hx : (address m a f x).val < bp.2.2.2.len := hGl ▸ (address m a f x).isLt
  have hml : l < (mergeV U.len s3.1).len := by rw [mergeV_len]; exact hl
  rw [cell_image1 _ _ _ _ _ _ _ hml (hP ▸ mask_lt S) hx, hPc S]
  have hT : bp.2.2.2.look (address m a f x).val (0, 0) =
      ((address m a f (PairedWalshProduct.swap x)).val, (PairedWalshProduct.phase x).val) := by
    rw [hG]; exact PackedWalshGauge.tagged_table x
  rw [hT]
  dsimp only
  rw [cell_merge U.len s3.1 V l _ hl (hl3 ▸ mask_lt _) (address m a f (PairedWalshProduct.swap x))]
  have e3 : dR V (s3.1.look (Cube.Schedule.mask m Sᶜ) (Tape.empty _)) = rowsOf V m s3.1 Sᶜ := rfl
  rw [e3, hthree, hword, he, hG]
  have hrec := PackedWalshGauge.physical_recover a f hm odd (fun i => cell U l (Cube.Schedule.mask m S) i.val) x
  rw [← cube_word_proof a f hm] at hrec
  exact hrec

/-! ## Every grade row, in the packed Walsh form -/

theorem mask_surj {m : ℕ} (r : ℕ) (hr : r < 2 ^ m) : ∃ S : Finset (Fin m), Cube.Schedule.mask m S = r := by
  let g : Finset (Fin m) → Fin (2 ^ m) := fun S => ⟨Cube.Schedule.mask m S, mask_lt S⟩
  have hg : Function.Injective g := fun S T h => mask_inj (congrArg Fin.val h)
  have hb : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hg, by simp⟩
  obtain ⟨S, hS⟩ := hb.2 ⟨r, hr⟩
  exact ⟨S, congrArg Fin.val hS⟩

/-- The bank output, written `out`. -/
def bankOut (bp : (BPlan Pl).T) (U : Data) (s3 : (St C A).T) : Data :=
  MiddleGaugeReadoutRAM.image 1 ((2 : ℂ) ^ bp.2.1.1) bp.2.2.1 bp.2.2.2 (mergeV U.len s3.1)

/-- The row hypotheses of `bank_value`, bundled. -/
structure PassRows {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (bp : (BPlan Pl).T) (U : Data)
    (s1 s2 s3 : (St C A).T) : Prop where
  hl1 : s1.1.len = 2 ^ m
  hl2 : s2.1.len = 2 ^ m
  hl3 : s3.1.len = 2 ^ m
  h1 : rowsOf (2 ^ (2 * (m + a) * f)) m s1.1 = Cube.Algebra.runRows (Cube.Design.cubeQuery a f hm) 1
    (Cube.Schedule.upEdges m) (rowsOf _ m (state0 (C := C) (A := A) bp U).1)
  h2 : rowsOf (2 ^ (2 * (m + a) * f)) m s2.1 = Cube.Algebra.runRows (Cube.Design.cubeQuery a f hm) 1
    (Cube.Schedule.downEdges m) (rowsOf _ m (signSt bp s1).1)
  h3 : rowsOf (2 ^ (2 * (m + a) * f)) m s3.1 = Cube.Algebra.runRows (Cube.Design.cubeQuery a f hm) 1
    (Cube.Schedule.upEdges m) (rowsOf _ m (signSt bp s2).1)

/-- The plan facts the readout needs. -/
structure PlanOK (m a f : ℕ) (bp : (BPlan Pl).T) : Prop where
  hP : bp.2.2.1.len = 2 ^ m
  hPc : ∀ S : Finset (Fin m), bp.2.2.1.look (Cube.Schedule.mask m S) 0 = Cube.Schedule.mask m Sᶜ
  hpar : ∀ S : Finset (Fin m), bp.2.1.2.look (Cube.Schedule.mask m S) 0 = 0 ↔ Even S.card
  hG : bp.2.2.2 = MiddleGaugeTableRAM.table (m + a) f
  he : bp.2.1.1 = (m + a) * f

theorem bank_value_at {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (odd : Odd m)
    (bp : (BPlan Pl).T) (U : Data) (s1 s2 s3 : (St C A).T) (hpl : PlanOK m a f bp)
    (hr : PassRows a f hm bp U s1 s2 s3) (l : ℕ) (hl : l < U.len) (r : ℕ) (hrm : r < 2 ^ m)
    (y : Binary.Bits (2 * (m + a) * f)) :
    cell (bankOut bp U s3) l r ((Binary.bits (2 * (m + a) * f)).loc y) =
      (Matrix.mulVec (Binary.wal (Fin (2 * (m + a) * f)))
        (fun y => cell U l r ((Binary.bits (2 * (m + a) * f)).loc y))) y := by
  obtain ⟨S, rfl⟩ := mask_surj r hrm
  have := bank_value a f hm odd bp U s1 s2 s3 hpl.hP hpl.hPc hpl.hpar hpl.hG hpl.he hr.hl1 hr.hl2 hr.hl3
    hr.h1 hr.h2 hr.h3 l hl S ((axes m a f).symm y)
  rw [Equiv.apply_symm_apply] at this
  have ha : (address m a f ((axes m a f).symm y)).val = (Binary.bits (2 * (m + a) * f)).loc y := by
    change ((Binary.bits (2 * (m + a) * f)).index (axes m a f ((axes m a f).symm y))).val = _
    rw [Equiv.apply_symm_apply]; rfl
  rw [ha] at this
  exact this

/-- The per-bank contract in the packed Walsh form (`Cube.TopLevel.BankWalsh`): every label
`l < W` and every grade row `r < 2^m` of the output is the low-bit Walsh transform of the same
row of the input. -/
theorem bank_walsh {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (odd : Odd m)
    (bp : (BPlan Pl).T) (U : Data) (s1 s2 s3 : (St C A).T) (hpl : PlanOK m a f bp)
    (hr : PassRows a f hm bp U s1 s2 s3)
    (hU : ∀ l < U.len, ∀ r < 2 ^ m, ((U.look l (Tape.empty _)).look r (Tape.empty _)).len =
      2 ^ (2 * (m + a) * f))
    (l : ℕ) (hl : l < U.len) (r : ℕ) (hrm : r < 2 ^ m)
    (u : AdaptiveLinearCover.Bits (Fin (2 * (m + a) * f))) :
    MiddleBankPackingRAM.value (bankOut bp U s3) l r (FlatLabelConvolutionRAM.pack (2 * (m + a) * f) u) =
      AdaptiveLinearCover.walsh (fun v => MiddleBankPackingRAM.value U l r
        (FlatLabelConvolutionRAM.pack (2 * (m + a) * f) v)) u := by
  let rowU := (U.look l (Tape.empty _)).look r (Tape.empty _)
  let rowY := ((bankOut bp U s3).look l (Tape.empty _)).look r (Tape.empty _)
  have ht : rowU.len = 2 ^ (2 * (m + a) * f) := hU l hl r hrm
  have hY : rowY = AdaptiveSignedRoutingRAM.Butterfly.iterLayers 1 rowU (2 * (m + a) * f) := by
    rw [RectangleCallbackLedgerRAM.tape_decode (2 * (m + a) * f) rowU ht, FlatMiddleCanonicalRAM.direct_canonical]
    apply Layout.verify _ _ (0 : ℂ)
    · have hml : l < (mergeV U.len s3.1).len := by rw [mergeV_len]; exact hl
      have hrP : r < bp.2.2.1.len := hpl.hP ▸ hrm
      simp only [rowY, bankOut, MiddleGaugeReadoutRAM.image, Tape.look_tab, if_pos hml, if_pos hrP,
        Tape.len_tab, hpl.hG, MiddleGaugeTableRAM.table_len]
      rfl
    · intro y
      exact bank_value_at a f hm odd bp U s1 s2 s3 hpl hr l hl r hrm y
  have := FlatLabelConvolutionRAM.flat_walsh (2 * (m + a) * f) 1 rowU (by rw [mul_one]; exact ht) 0 (by decide) u
  simp only [mul_one, add_zero] at this
  have e : MiddleBankPackingRAM.value (bankOut bp U s3) l r = fun x => rowY.look x 0 := rfl
  rw [e]
  dsimp only
  rw [hY]
  exact this

/-! ## The whole bank: bill and value -/

open Cube.LoopProofs (Lens cst passW pass_cube pass_runRows)
open Cube.DelayedProofs (Closed)

/-- The bill of one pass over `es` (`LoopProofs.pass_cube`). -/
def passBill {m : ℕ} (wPrep wMix wAdd wFin : ℕ) (es : List (Cube.Algebra.Edge (Fin m))) : ℕ :=
  5 + (1 + (1 + ∑ i ∈ range es.length, (passW wPrep wMix wAdd wFin es i + 1))) + 1

theorem signV_look (V : ℕ) (par : Tape ℕ) (R : Tape Data) (k : ℕ) (hk : k < R.len) :
    (signV V par R).look k (Tape.empty _) =
      if par.look k 0 = 0 then R.look k (Tape.empty _) else negV V (R.look k (Tape.empty _)) := by
  unfold signV; rw [Tape.look_tab, if_pos hk]

theorem lens_signSt {m : ℕ} (bp : (BPlan Pl).T) (s : (St C A).T) (hs : Lens (2 ^ m) s) :
    Lens (2 ^ m) (signSt bp s) :=
  ⟨by rw [signSt, signV_len]; exact hs.1, hs.2.1, hs.2.2⟩

theorem pr_signSt {m : ℕ} (PR : RowBank.T → Prop) (bp : (BPlan Pl).T) (s : (St C A).T)
    (hs : s.1.len = 2 ^ m) (hneg : ∀ r, PR r → PR (negV bp.2.2.2.len r))
    (hR : ∀ S : Finset (Fin m), PR (s.1.look (Cube.Schedule.mask m S) (Tape.empty _))) :
    ∀ S : Finset (Fin m), PR ((signSt bp s).1.look (Cube.Schedule.mask m S) (Tape.empty _)) := by
  intro S
  rw [signSt, signV_look _ _ _ _ (hs ▸ mask_lt S)]
  split_ifs
  · exact hR S
  · exact hneg _ (hR S)

theorem width_of {m : ℕ} (PR : RowBank.T → Prop) (W : ℕ) (hPRw : ∀ r, PR r → r.len = W)
    (s : (St C A).T) (hs : s.1.len = 2 ^ m)
    (hR : ∀ S : Finset (Fin m), PR (s.1.look (Cube.Schedule.mask m S) (Tape.empty _))) :
    ∀ k < s.1.len, (s.1.look k (Tape.empty _)).len = W := by
  intro k hk
  obtain ⟨S, rfl⟩ := mask_surj (m := m) k (hs ▸ hk)
  exact hPRw _ (hR S)

/-- `LoopProofs.pass_runRows` with the weight-one action `apply j = Q_j •` (stated generically so
that the integer action is the group's own). -/
theorem pass_rows_gen {m : ℕ} {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (Q : Fin m → R) (dR : RowBank.T → M) (es : List (Cube.Algebra.Edge (Fin m))) (s0 v : (St C A).T)
    (hv : ∀ S, dR (v.1.look (Cube.Schedule.mask m S) RowBank.blank) =
        (Cube.Delayed.ofEvents id (Cube.Schedule.events es)).foldl (Cube.Delayed.seqStep fun j r => Q j • r)
          (fun S => dR (s0.1.look (Cube.Schedule.mask m S) RowBank.blank)) S) (S : Finset (Fin m)) :
    dR (v.1.look (Cube.Schedule.mask m S) RowBank.blank) =
      Cube.Algebra.runRows Q 1 es (fun S => dR (s0.1.look (Cube.Schedule.mask m S) RowBank.blank)) S := by
  have e : (fun j (r : M) => Q j • r) = fun j r => (1 : ℤ) • (Q j • r) := by
    funext j r; rw [one_smul]
  rw [e] at hv
  exact pass_runRows Q 1 dR es s0 v hv S

section Run
variable (prep : Program (p Pl RowBank) C) (mix : Program (p (p Pl w) C) A)
    (add : Program (p A A) A) (fin : Program (p Pl (p RowBank A)) RowBank)
    (prepV : Pl.T → RowBank.T → C.T) (mixV : Pl.T → ℕ → C.T → A.T)
    (addV : A.T → A.T → A.T) (finV : Pl.T → RowBank.T → A.T → RowBank.T)
    (h : Handler ChildPort)

/-- One cube bank, end to end: the bank program is OK on `(plan, U)` with the bill
`bankWork + 2 · (up-pass bill) + (down-pass bill)`, and its output is the low-bit Walsh transform
of every row (`Cube.TopLevel.BankWalsh` form), given
* the plan facts (`PlanOK`: complement table, parity tape, gauge table, exponent) and the two
  event tables;
* the pass algebra (`Closed`, from the stage values), with `apply j = Q_j •`;
* shape facts: a row predicate `PR` holding on the split rows, kept by negation, fixing the
  label count;
* the four stage contracts at the plan (as in `LoopProofs.pass_cube`). -/
theorem bank_run {t m : ℕ} (a f : ℕ) (hm : 2 * t = m + 1) (odd : Odd m)
    (bp : (BPlan Pl).T) (U : Data) (cap wPrep wMix wAdd wFin : ℕ) (hpl : PlanOK m a f bp)
    (hT1 : bp.1.2.1 = Cube.Design.table (Cube.Schedule.upEdges m))
    (hT2 : bp.1.2.2 = Cube.Design.table (Cube.Schedule.downEdges m))
    (fA : A.T → LRow (2 ^ (2 * (m + a) * f))) (PR : RowBank.T → Prop) (PA : A.T → Prop)
    (hc : Closed (cst prepV mixV addV finV m bp.1.1) (dR (2 ^ (2 * (m + a) * f))) fA
      (fun j r => Cube.Design.cubeQuery a f hm j • r) PR PA)
    (hPR0 : ∀ S : Finset (Fin m), PR ((splitV bp.2.2.1.len
      (MiddleGaugeReadoutRAM.image 0 1 bp.2.2.1 bp.2.2.2 U)).look (Cube.Schedule.mask m S) (Tape.empty _)))
    (hneg : ∀ r, PR r → PR (negV bp.2.2.2.len r)) (hPRw : ∀ r, PR r → r.len = U.len)
    (hU : ∀ l < U.len, ∀ r < 2 ^ m, ((U.look l (Tape.empty _)).look r (Tape.empty _)).len =
      2 ^ (2 * (m + a) * f))
    (hcapU : 4 * 2 ^ m + m + (Cube.Schedule.upEdges m).length + 16 ≤ cap)
    (hcapD : 4 * 2 ^ m + m + (Cube.Schedule.downEdges m).length + 16 ≤ cap)
    (hcap : U.len + 2 ^ m + 2 ^ (2 * (m + a) * f) + (m + a) * f + 3 ≤ cap)
    (hprep : ∀ r, PR r → (prep.run h (bp.1.1, r)).OK (prepV bp.1.1 r) wPrep cap)
    (hmix : ∀ j : Fin m, ∀ r, PR r →
      (mix.run h ((bp.1.1, j.val), prepV bp.1.1 r)).OK (mixV bp.1.1 j.val (prepV bp.1.1 r)) wMix cap)
    (hadd : ∀ u v, PA u → PA v → (add.run h (u, v)).OK (addV u v) wAdd cap)
    (hfin : ∀ r u, PR r → PA u → (fin.run h (bp.1.1, (r, u))).OK (finV bp.1.1 r u) wFin cap) :
    ∃ Y : Data,
      (∀ l < U.len, ∀ r < 2 ^ m, ∀ u : AdaptiveLinearCover.Bits (Fin (2 * (m + a) * f)),
        MiddleBankPackingRAM.value Y l r (FlatLabelConvolutionRAM.pack (2 * (m + a) * f) u) =
          AdaptiveLinearCover.walsh (fun v => MiddleBankPackingRAM.value U l r
            (FlatLabelConvolutionRAM.pack (2 * (m + a) * f) v)) u) ∧
      ((bank prep mix add fin).run h (bp, U)).OK Y
        (bankWork U.len (2 ^ m) (2 ^ (2 * (m + a) * f)) ((m + a) * f) (zeroWork C) (zeroWork A) +
          passBill wPrep wMix wAdd wFin (Cube.Schedule.upEdges m) +
          passBill wPrep wMix wAdd wFin (Cube.Schedule.downEdges m) +
          passBill wPrep wMix wAdd wFin (Cube.Schedule.upEdges m)) cap := by
  have hGl : bp.2.2.2.len = 2 ^ (2 * (m + a) * f) := by rw [hpl.hG]; exact MiddleGaugeTableRAM.table_len _ _
  -- the entry state
  set s0 := state0 (C := C) (A := A) bp U with hs0
  have hR0l : (splitV bp.2.2.1.len (MiddleGaugeReadoutRAM.image 0 1 bp.2.2.1 bp.2.2.2 U)).len = 2 ^ m := by
    rw [splitV_len, hpl.hP]
  have hL0 : Lens (2 ^ m) s0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [s0, state0, signV_len, Tape.len_tab, hR0l]
  have hP0 : ∀ S : Finset (Fin m), PR (s0.1.look (Cube.Schedule.mask m S) (Tape.empty _)) := by
    intro S
    simp only [s0, state0]
    rw [signV_look _ _ _ _ (hR0l ▸ mask_lt S)]
    split_ifs
    · exact hPR0 S
    · exact hneg _ (hPR0 S)
  -- pass 1
  obtain ⟨ok1, lens1, pr1, rows1⟩ := pass_cube prepV mixV addV finV prep mix add fin h _ fA _ PR PA
    bp.1.1 hc (Cube.Schedule.upEdges m) Cube.ScheduleProofs.upEdges_valid_proof s0 hL0 hP0 cap
    wPrep wMix wAdd wFin hcapU hprep hmix hadd hfin
  set s1 := Cube.LoopProofs.trace prepV mixV addV finV
    ((bp.1.1, Cube.Design.table (Cube.Schedule.upEdges m)), s0) (Cube.Schedule.upEdges m).length
  -- pass 2
  obtain ⟨ok2, lens2, pr2, rows2⟩ := pass_cube prepV mixV addV finV prep mix add fin h _ fA _ PR PA
    bp.1.1 hc (Cube.Schedule.downEdges m) Cube.ScheduleProofs.downEdges_valid_proof (signSt bp s1)
    (lens_signSt bp s1 lens1) (pr_signSt PR bp s1 lens1.1 hneg pr1) cap
    wPrep wMix wAdd wFin hcapD hprep hmix hadd hfin
  set s2 := Cube.LoopProofs.trace prepV mixV addV finV
    ((bp.1.1, Cube.Design.table (Cube.Schedule.downEdges m)), signSt bp s1) (Cube.Schedule.downEdges m).length
  -- pass 3
  obtain ⟨ok3, lens3, pr3, rows3⟩ := pass_cube prepV mixV addV finV prep mix add fin h _ fA _ PR PA
    bp.1.1 hc (Cube.Schedule.upEdges m) Cube.ScheduleProofs.upEdges_valid_proof (signSt bp s2)
    (lens_signSt bp s2 lens2) (pr_signSt PR bp s2 lens2.1 hneg pr2) cap
    wPrep wMix wAdd wFin hcapU hprep hmix hadd hfin
  set s3 := Cube.LoopProofs.trace prepV mixV addV finV
    ((bp.1.1, Cube.Design.table (Cube.Schedule.upEdges m)), signSt bp s2) (Cube.Schedule.upEdges m).length
  clear_value s3 s2 s1
  rw [← hT1] at ok1 ok3
  rw [← hT2] at ok2
  have hb := bank_ok prep mix add fin h bp U cap s1 s2 s3 _ _ _ ok1 ok2 ok3
    (by rw [lens1.1, hpl.hP]) (by rw [lens2.1, hpl.hP]) (by rw [lens3.1, hpl.hP])
    (width_of PR U.len hPRw s1 lens1.1 pr1) (width_of PR U.len hPRw s2 lens2.1 pr2)
    (by rw [hpl.hP, hGl, hpl.he]; omega)
  have hrows : PassRows a f hm bp U s1 s2 s3 :=
    ⟨lens1.1, lens2.1, lens3.1,
      funext fun S => pass_rows_gen (Cube.Design.cubeQuery a f hm) (dR _) _ s0 s1 rows1 S,
      funext fun S => pass_rows_gen (Cube.Design.cubeQuery a f hm) (dR _) _ _ s2 rows2 S,
      funext fun S => pass_rows_gen (Cube.Design.cubeQuery a f hm) (dR _) _ _ s3 rows3 S⟩
  refine ⟨bankOut bp U s3, fun l hl r hr u => bank_walsh a f hm odd bp U s1 s2 s3 hpl hrows hU l hl r hr u, ?_⟩
  rw [hpl.hP, hGl] at hb
  rw [show (m + a) * f = bp.2.1.1 from hpl.he.symm]
  exact hb

end Run

end
end Cube.BankSem


