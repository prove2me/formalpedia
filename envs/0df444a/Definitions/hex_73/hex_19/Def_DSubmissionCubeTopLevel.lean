-- Prove2me | Definitions.hex_73.hex_19.Def_DSubmissionCubeTopLevel
-- name    : DSubmissionCubeTopLevel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:30:24.952659+00:00
-- url     : https://prove2.me/theorems/7319574e-ed18-5f08-89ef-fc97c6003d0a
-- title:
--   D module Submission.Cube.TopLevel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_20.hex_a6.Def_DSubmissionCubeGenericStackStep
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_15.hex_f2.Def_DSubmissionCubeNumerics
import Definitions.hex_d2.hex_f5.Def_DSubmissionCubeDesign3
import Definitions.hex_02.hex_a3.Def_DSubmissionMultiscaleClosure3
import Definitions.hex_7d.hex_86.Def_DSubmissionAdaptiveEnvelopeLocalKernel
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_9e.hex_67.Def_DSubmissionAdaptiveNativePreparedRectangleInvoice
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM
import Definitions.hex_e0.hex_63.Def_DSubmissionCubeGenericStackBatch
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The closed full-cube Walsh native and its coefficient

End-to-end assembly of the cube step, mirroring `Multiscale/TopLevel.lean`, which itself
mirrors the leader's `AdaptiveRootFreeKernelRAM` (open step, `Ready`, `cutoff`, `body`,
`chargedLedger`, `local_step`) and `LinearMiddleOptimalEnvelope` (`normalized_for`,
`can_for`): credit to the original authors of those files.

The body is `guarded cutoff (Cube.GenericStepRAM.step bank prepare)`. At width `k` it runs
the planner once and then, for each of the `groups k` packed banks (`W` labels × `2^m` grade
rows × `2^low` coordinates, one chunk per bank), the bank program. The ledger is explicit:
the ordinary bill is the planner's work, the scheduler's own work and `groups k` copies of
the bank's ordinary work; the callback list is `groups k` copies of the bank's list.

The parts not proved here are bundled in `Inputs`: the planner with its OK theorem, the
bank program with its per-bank contract (value: the Walsh transform of every occupied row;
work: ordinary plus the price of its callback list; cap: polynomial), and four eventual
counting bounds in the forms of `WidthPlan.width_margin_f`, `Policy.weight_margin` and
`WidthPlan.ordinary_scale`. Everything else (the step, its semantics and resources, the
descent, the margins, the closure and the coefficient) is proved for every `I : Inputs`.
The intended bank call list is `Cube.Design.bankCalls nOut nEv nIn srcCalls edgeCalls dstCalls`. -/

namespace Cube.TopLevel
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.AdaptiveRootFreeDriver (Ledger scale entryToll cellRateFor normalized input output peak)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.FlatMiddleSchedulerRAM (chunks capacity RowWalsh)
open Cube.GenericBatchRAM (BankProgram)
open Cube.WidthPlan
noncomputable section

/-! ## The packing at width `k` -/

/-- The packed bank of block `b` at width `k`: `W` labels, all `2^m` grade slots, `2^low`
coordinates, starting at `b · capacity` and grade position `0`. -/
def packedAt (k : ℕ) (X : Tape ℂ) (b : ℕ) : Data :=
  MiddleBankPackingRAM.packed (W k) (slots k) (2 ^ low k) (slots k)
    (b * capacity (W k) (2 ^ low k) (slots k)) 0 X

/-- The value contract of one bank (`RowWalsh` at the single chunk): every label `l`, every
grade row `r < 2^m` of the output is the low-bit Walsh transform of the same row of the
packed input. -/
def BankWalsh (k : ℕ) (X : Tape ℂ) (b : ℕ) (Y : Data) : Prop :=
  ∀ l < W k, ∀ r < slots k, ∀ u : AdaptiveLinearCover.Bits (Fin (low k)),
    MiddleBankPackingRAM.value Y l r (FlatLabelConvolutionRAM.pack (low k) u) =
      AdaptiveLinearCover.walsh (fun v => MiddleBankPackingRAM.value (packedAt k X b) l r
        (FlatLabelConvolutionRAM.pack (low k) v)) u

/-- The planner output required at width `k` for the plan value `Q`. -/
def preparationAt {plan : Ty} (Q : plan.T) (k : ℕ) : (Cube.GenericStepRAM.Preparation plan).T :=
  Cube.GenericStepRAM.preparation (tail k) (W k) (slots k) (2 ^ low k) (slots k) Q

/-- The ordinary-bill form of `WidthPlan.ordinary_scale`:
`K · 2^k · m · 2^(D0·L) · poly^(c(d+1))`. -/
def ordinaryForm (K c k : ℕ) : ℝ :=
  (K : ℝ) * ((2 ^ k : ℕ) : ℝ) * m k * (2 : ℝ) ^ (Policy.D0 * Policy.L k) *
    ((Policy.poly k : ℕ) : ℝ) ^ (c * (Policy.d k + 1))

/-! ## The unproved inputs -/

/-- Everything the cube assembly takes as given. -/
structure Inputs where
  /-- The plan type and the plan value at every width. -/
  plan : Ty
  Q : ℕ → plan.T
  /-- The closed planner. -/
  prepare : Prog false w (Cube.GenericStepRAM.Preparation plan)
  prepareWork : ℕ → ℕ
  prepareDegree : ℕ
  /-- The planner computes the preparation, eventually, within a polynomial cap. -/
  prepare_ok : ∀ᶠ k : ℕ in atTop,
    (run prepare k).OK (preparationAt (Q k) k) (prepareWork k) ((2 ^ k + 2) ^ prepareDegree)
  /-- The bank program, its ordinary work and its callback list at width `k`. -/
  bank : BankProgram plan
  bankOrd : ℕ → ℕ
  bankCalls : ℕ → List ℕ
  bankDegree : ℕ
  /-- The per-bank contract: for every child handler meeting the callback contract and
  every cap above a polynomial, every packed bank is transformed row-wise by Walsh, at the
  ordinary work plus the price of the callback list. -/
  bank_ok : ∀ᶠ k : ℕ in atTop, ∀ (h : Handler ChildPort) (p : ℕ → ℕ) (cap : ℕ),
    (2 ^ k + 2) ^ bankDegree ≤ cap → (∀ u ∈ bankCalls k, AtWidth h u (p u) cap) →
    ∀ v : Binary.Bits k → ℂ, ∀ b < groups k, ∃ Y : Data,
      BankWalsh k ((Binary.bits k).tape v) b Y ∧
      (bank.run h (Q k, packedAt k ((Binary.bits k).tape v) b)).OK Y
        (bankOrd k + price p (bankCalls k)) cap
  widthConst : ℕ
  /-- Every callback width is at most `c·Q·f` (`width_margin_f`). -/
  width_le : ∀ᶠ k : ℕ in atTop, ∀ u ∈ bankCalls k, u ≤ widthConst * Policy.Q k * f k
  weightConst : ℕ
  /-- The normalized callback weight of the `groups` banks is `2^β` times a polynomial
  (`weight_margin`). -/
  weight_le : ∀ᶠ k : ℕ in atTop,
    (groups k : ℝ) * ((bankCalls k).map fun u => scale u / scale k).sum ≤
      ((Policy.poly k : ℕ) : ℝ) ^ (weightConst * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k
  prepareK : ℕ
  prepareC : ℕ
  /-- The planner's work in `ordinary_scale` form. -/
  prepare_work_le : ∀ᶠ k : ℕ in atTop, (prepareWork k : ℝ) ≤ ordinaryForm prepareK prepareC k
  bankK : ℕ
  bankC : ℕ
  /-- The ordinary work of all `groups` banks in `ordinary_scale` form. -/
  bank_work_le : ∀ᶠ k : ℕ in atTop, ((groups k * bankOrd k : ℕ) : ℝ) ≤ ordinaryForm bankK bankC k

/-! ## Bookkeeping -/

/-- All callbacks of the step: one bank list per packed bank. -/
def calls (I : Inputs) (k : ℕ) : List ℕ := (List.replicate (groups k) (I.bankCalls k)).flatten

/-- The scheduler's own work (outside the planner and the banks). -/
def schedWork (k : ℕ) : ℕ := 9000 * (2 ^ k + 1) + 96 * (2 ^ k + 1) * (tail k + 1) + 80

/-- The ordinary bill of the step. -/
def ordinaryOf (I : Inputs) (k : ℕ) : ℕ := I.prepareWork k + schedWork k + groups k * I.bankOrd k

theorem price_append (p : ℕ → ℕ) (x y : List ℕ) :
    price p (x ++ y) = price p x + price p y := by simp [price]

theorem price_flatten_replicate (p : ℕ → ℕ) (n : ℕ) (l : List ℕ) :
    price p (List.replicate n l).flatten = n * price p l := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, price_append, ih]; ring

theorem price_calls (I : Inputs) (p : ℕ → ℕ) (k : ℕ) :
    price p (calls I k) = groups k * price p (I.bankCalls k) :=
  price_flatten_replicate _ _ _

theorem groups_pos (k : ℕ) : 0 < groups k := Nat.two_pow_pos _

theorem mem_calls (I : Inputs) {k u : ℕ} : u ∈ calls I k ↔ u ∈ I.bankCalls k := by
  unfold calls
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hu⟩
    rw [(List.mem_replicate.mp hl).2] at hu
    exact hu
  · intro hu
    exact ⟨I.bankCalls k, List.mem_replicate.mpr ⟨(groups_pos k).ne', rfl⟩, hu⟩

theorem sum_map_flatten_replicate (g : ℕ → ℝ) (n : ℕ) (l : List ℕ) :
    (((List.replicate n l).flatten).map g).sum = (n : ℝ) * (l.map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
    push_cast; ring

theorem sum_getD (l : List ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range l.length, g (l.getD i 0) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

/-- `BankWalsh` for every block is the scheduler's `RowWalsh` at one chunk per bank. -/
theorem rowWalsh_of_banks (k : ℕ) (X : Tape ℂ) (Y : ℕ → Data)
    (hY : ∀ b < groups k, BankWalsh k X b (Y b)) :
    RowWalsh (low k) (W k) (slots k) (slots k) (groups k) X (fun b _ => Y b) := by
  intro b hb j hj l hl r hr u
  have hc : chunks (slots k) (slots k) = 1 := chunks_one k
  have hj0 : j = 0 := by rw [hc] at hj; omega
  subst hj0
  have hr' : r < slots k := by
    simp only [zero_mul, MiddleBankPackingRAM.count, Nat.sub_zero, min_self] at hr; exact hr
  simp only [zero_mul]
  exact hY b hb l hl r hr' u

/-! ## The open step -/

/-- The open cube step. -/
def step (I : Inputs) : AdaptiveRootFreeDriver.OpenWalsh :=
  Cube.GenericStepRAM.step I.bank I.prepare

/-- The cube scheduler computes Walsh on every complex input and pays the ordinary
estimate plus the price of the emitted callback list. -/
theorem open_ok (I : Inputs) (k cap : ℕ) (v : Binary.Bits k → ℂ) (h : Handler ChildPort)
    (p : ℕ → ℕ) (hf : 0 < f k)
    (hprep : (run I.prepare k).OK (preparationAt (I.Q k) k) (I.prepareWork k) cap)
    (hbank : ∀ b < groups k, ∃ Y : Data, BankWalsh k ((Binary.bits k).tape v) b Y ∧
      (I.bank.run h (I.Q k, packedAt k ((Binary.bits k).tape v) b)).OK Y
        (I.bankOrd k + price p (I.bankCalls k)) cap)
    (hsmall : 12 * 2 ^ k + 20 ≤ cap) :
    ((step I).run h (input k v)).OK (output k v) (ordinaryOf I k + price p (calls I k)) cap := by
  set X := (Binary.bits k).tape v
  have hex : ∀ b, ∃ Y : Data, b < groups k → BankWalsh k X b Y ∧
      (I.bank.run h (I.Q k, packedAt k X b)).OK Y (I.bankOrd k + price p (I.bankCalls k)) cap := by
    intro b
    by_cases hb : b < groups k
    · obtain ⟨Y, hY⟩ := hbank b hb
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨packedAt k X b, fun h' => absurd h' hb⟩
  choose Y hY using hex
  have hstep := Cube.GenericStepRAM.step_ok_full I.bank I.prepare h k (low k) (tail k) (W k)
    (slots k) (groups k) cap (I.prepareWork k) (split k) (I.Q k) v Y
    (fun _ => I.bankOrd k + price p (I.bankCalls k)) hprep (W_pos k) (slots_pos k) (fill k hf)
    ((peak_le k hf).trans hsmall) ((final_le k).trans hsmall)
    (fun b hb => (hY b hb).2) (rowWalsh_of_banks k X Y (fun b hb => (hY b hb).1))
  refine hstep.mono (le_of_eq ?_) le_rfl
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, price_calls]
  unfold ordinaryOf schedWork
  ring

/-! ## Readiness, cutoff and the charged ledger -/

/-- All facts the open step needs at width `k`. -/
def Ready (I : Inputs) (k : ℕ) : Prop :=
  4 ≤ k ∧ 0 < f k ∧
    (run I.prepare k).OK (preparationAt (I.Q k) k) (I.prepareWork k)
      ((2 ^ k + 2) ^ I.prepareDegree) ∧
    (∀ (h : Handler ChildPort) (p : ℕ → ℕ) (cap : ℕ),
      (2 ^ k + 2) ^ I.bankDegree ≤ cap → (∀ u ∈ I.bankCalls k, AtWidth h u (p u) cap) →
      ∀ v : Binary.Bits k → ℂ, ∀ b < groups k, ∃ Y : Data,
        BankWalsh k ((Binary.bits k).tape v) b Y ∧
        (I.bank.run h (I.Q k, packedAt k ((Binary.bits k).tape v) b)).OK Y
          (I.bankOrd k + price p (I.bankCalls k)) cap) ∧
    ∀ u ∈ I.bankCalls k, u < k

theorem logWidth_pos {k : ℕ} (hk : 1 ≤ k) : 0 < logWidth k := by
  unfold logWidth
  apply Real.log_pos
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem logWidth_mono {j k : ℕ} (h : j ≤ k) : logWidth j ≤ logWidth k := by
  unfold logWidth
  apply Real.log_le_log (by positivity)
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  linarith

/-- Every callback of a late width descends. -/
theorem eventually_descends (I : Inputs) : ∀ᶠ k : ℕ in atTop, ∀ u ∈ I.bankCalls k, u < k := by
  filter_upwards [I.width_le, width_margin_f I.widthConst (show (1 / 2 : ℝ) < 3 / 4 by norm_num),
    eventually_ge_atTop 1] with k hw hm hk u hu
  have h1 := hm u (hw u hu)
  have h2 := logWidth_pos hk
  by_contra hcon
  have h3 := logWidth_mono (show k ≤ u by omega)
  linarith

theorem eventually_ready (I : Inputs) : ∀ᶠ k : ℕ in atTop, Ready I k := by
  filter_upwards [eventually_ge_atTop 4, eventually_f_pos, I.prepare_ok, I.bank_ok,
    eventually_descends I] with k h4 hf hp hb hd
  exact ⟨h4, hf, hp, hb, hd⟩

def cutoff (I : Inputs) : ℕ := (eventually_atTop.1 (eventually_ready I)).choose

theorem cutoff_ready (I : Inputs) (k : ℕ) (hk : cutoff I ≤ k) : Ready I k :=
  (eventually_atTop.1 (eventually_ready I)).choose_spec k hk

/-- The emitted callback list, empty below the cutoff. -/
def widths (I : Inputs) (k : ℕ) : List ℕ := if cutoff I ≤ k then calls I k else []

theorem widths_lt (I : Inputs) (k u : ℕ) (hu : u ∈ widths I k) : u < k := by
  unfold widths at hu
  split_ifs at hu with hk
  · exact (cutoff_ready I k hk).2.2.2.2 u ((mem_calls I).mp hu)
  · simp at hu

def ledger (I : Inputs) : Ledger :=
  PreparedRectangleInvoice.driverLedger (ordinaryOf I) (widths I) (widths_lt I)

def degree (I : Inputs) : ℕ := max (max 2 I.prepareDegree) (max I.bankDegree (cutoff I))

def body (I : Inputs) : AdaptiveRootFreeDriver.OpenWalsh :=
  AdaptiveRootFreeDriver.guarded (cutoff I) (step I)

def chargedLedger (I : Inputs) : Ledger := (ledger I).withCutoff (cutoff I)

theorem degree_ge (I : Inputs) : 2 ≤ degree I := (le_max_left _ _).trans (le_max_left _ _)

theorem pow_le_peak (I : Inputs) (k n : ℕ) (hn : n ≤ degree I) :
    (2 ^ k + 2) ^ n ≤ peak (degree I) k :=
  Nat.pow_le_pow_right (by positivity) hn

theorem local_step (I : Inputs) :
    AdaptiveRootFreeDriver.LocalStep (body I) (chargedLedger I) (degree I) := by
  have hCutoff : cutoff I ≤ peak (degree I) 0 := by
    change cutoff I ≤ 3 ^ degree I
    exact (Nat.lt_two_pow_self (n := cutoff I)).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) ((le_max_right _ _).trans (le_max_right _ _))))
  apply AdaptiveRootFreeDriver.guarded_ok (cutoff I) (step I) (ledger I) (degree I) (degree_ge I)
    hCutoff
  intro k hk v h p cap hCap hChild
  obtain ⟨h4, hf, hprep, hbank, _⟩ := cutoff_ready I k hk
  have hW : widths I k = calls I k := if_pos hk
  have use : ∀ u ∈ I.bankCalls k, AtWidth h u (p u) cap := by
    intro u hu
    have hu' : u ∈ widths I k := hW ▸ (mem_calls I).mpr hu
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hu'
    have hh := hChild i hi
    have hw : (ledger I).width k i = u := by
      change (widths I k).getD i 0 = u
      rw [List.getD_eq_getElem _ _ hi]; exact hEq
    rw [hw] at hh
    exact hh
  have hP := (pow_le_peak I k _ ((le_max_right _ _).trans (le_max_left _ _))).trans hCap
  have hB := (pow_le_peak I k _ ((le_max_left _ _).trans (le_max_right _ _))).trans hCap
  have hsmall := (small_le_peak k (degree I) h4 (degree_ge I)).trans hCap
  rw [ledger, PreparedRectangleInvoice.driver_charge, hW]
  exact open_ok I k cap v h p hf (hprep.mono le_rfl hP) (hbank h p cap hB use v) hsmall

/-! ## Margins and the closure -/

theorem tail_le (k : ℕ) : tail k ≤ reserve k + labelBits k + 2 * (m k + a k) := by
  have hD : 0 < 2 * (m k + a k) := by have := m_pos k; omega
  have hq := Nat.lt_mul_div_succ (k - (reserve k + labelBits k)) hD
  rw [Nat.mul_add, mul_one] at hq
  have hl : low k = 2 * (m k + a k) * ((k - (reserve k + labelBits k)) / (2 * (m k + a k))) := rfl
  unfold tail
  rw [hl]
  generalize 2 * (m k + a k) * ((k - (reserve k + labelBits k)) / (2 * (m k + a k))) = Z at hq ⊢
  omega

/-- The scheduler's work, the cutoff guard and the entry toll: `≤ 860000 · 2^k · m · 2^(D0·L)`. -/
theorem sched_toll_le (k : ℕ) :
    schedWork k + 6 + entryToll k ≤ 860000 * 2 ^ k * m k * 2 ^ (Policy.D0 * Policy.L k) := by
  have hT := (tail_le k).trans (demand_le k)
  have h8 := Policy.eight_pow_le k
  have h64 : 64 ^ Policy.L k ≤ 2 ^ (Policy.D0 * Policy.L k) := by
    rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold Policy.D0; omega)
  set N := 2 ^ k with hN
  set M := m k
  set E := 2 ^ (Policy.D0 * Policy.L k)
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hM1 : 1 ≤ M := m_pos k
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have hME : M ≤ M * E := Nat.le_mul_of_pos_right _ hE1
  have hEM : E ≤ M * E := Nat.le_mul_of_pos_left _ hM1
  have ht1 : tail k + 1 ≤ 4378 * (M * E) := by omega
  have hNt : (N + 1) * (tail k + 1) ≤ (2 * N) * (4378 * (M * E)) :=
    Nat.mul_le_mul (by omega) ht1
  have hNP : N ≤ N * (M * E) := Nat.le_mul_of_pos_right _ (by positivity)
  have e1 : 860000 * N * M * E = 860000 * (N * (M * E)) := by ring
  have e2 : 2 * N * (4378 * (M * E)) = 8756 * (N * (M * E)) := by ring
  have e3 : 96 * (N + 1) * (tail k + 1) = 96 * ((N + 1) * (tail k + 1)) := by ring
  unfold schedWork entryToll
  rw [← hN, e1, e3]
  rw [e2] at hNt
  omega

theorem poly_ge (k : ℕ) : (1 : ℝ) ≤ ((Policy.poly k : ℕ) : ℝ) := by
  have : 1 ≤ Policy.poly k := by unfold Policy.poly; omega
  exact_mod_cast this

theorem ordinaryForm_mono (K K' c c' k : ℕ) (hK : K ≤ K') (hc : c ≤ c') :
    ordinaryForm K c k ≤ ordinaryForm K' c' k := by
  unfold ordinaryForm
  have hP := poly_ge k
  have h1 : ((Policy.poly k : ℕ) : ℝ) ^ (c * (Policy.d k + 1)) ≤
      ((Policy.poly k : ℕ) : ℝ) ^ (c' * (Policy.d k + 1)) :=
    pow_le_pow_right₀ hP (Nat.mul_le_mul_right _ hc)
  have h2 : (K : ℝ) ≤ K' := by exact_mod_cast hK
  have h0 : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (m k : ℝ) * (2 : ℝ) ^ (Policy.D0 * Policy.L k) := by
    positivity
  have h3 : (0 : ℝ) ≤ ((Policy.poly k : ℕ) : ℝ) ^ (c * (Policy.d k + 1)) := by positivity
  calc (K : ℝ) * ((2 ^ k : ℕ) : ℝ) * (m k : ℝ) * (2 : ℝ) ^ (Policy.D0 * Policy.L k) *
        ((Policy.poly k : ℕ) : ℝ) ^ (c * (Policy.d k + 1))
      = (K : ℝ) * (((2 ^ k : ℕ) : ℝ) * (m k : ℝ) * (2 : ℝ) ^ (Policy.D0 * Policy.L k)) *
        ((Policy.poly k : ℕ) : ℝ) ^ (c * (Policy.d k + 1)) := by ring
    _ ≤ (K' : ℝ) * (((2 ^ k : ℕ) : ℝ) * (m k : ℝ) * (2 : ℝ) ^ (Policy.D0 * Policy.L k)) *
        ((Policy.poly k : ℕ) : ℝ) ^ (c' * (Policy.d k + 1)) := by gcongr
    _ = _ := by ring

theorem ordinaryForm_add (K K' c k : ℕ) :
    ordinaryForm K c k + ordinaryForm K' c k = ordinaryForm (K + K') c k := by
  unfold ordinaryForm; push_cast; ring

def ordinaryK (I : Inputs) : ℕ := I.prepareK + I.bankK + 860000
def ordinaryC (I : Inputs) : ℕ := I.prepareC + I.bankC

/-- The whole ordinary bill (with the guard and the entry toll) is in `ordinary_scale` form. -/
theorem ordinary_le (I : Inputs) : ∀ᶠ k : ℕ in atTop,
    ((ordinaryOf I k + 6 + entryToll k : ℕ) : ℝ) ≤ ordinaryForm (ordinaryK I) (ordinaryC I) k := by
  filter_upwards [I.prepare_work_le, I.bank_work_le] with k h1 h2
  have h3 : ((schedWork k + 6 + entryToll k : ℕ) : ℝ) ≤ ordinaryForm 860000 0 k := by
    have := sched_toll_le k
    unfold ordinaryForm
    simp only [zero_mul, pow_zero, mul_one]
    exact_mod_cast this
  have h1' := h1.trans (ordinaryForm_mono _ _ _ (ordinaryC I) k le_rfl (by unfold ordinaryC; omega))
  have h2' := h2.trans (ordinaryForm_mono _ _ _ (ordinaryC I) k le_rfl (by unfold ordinaryC; omega))
  have h3' := h3.trans (ordinaryForm_mono _ _ _ (ordinaryC I) k le_rfl (Nat.zero_le _))
  have e : ((ordinaryOf I k + 6 + entryToll k : ℕ) : ℝ) = (I.prepareWork k : ℝ) +
      ((groups k * I.bankOrd k : ℕ) : ℝ) + ((schedWork k + 6 + entryToll k : ℕ) : ℝ) := by
    unfold ordinaryOf; push_cast; ring
  rw [e, ordinaryK, ← ordinaryForm_add, ← ordinaryForm_add]
  linarith

/-- The three eventual margins of `Multiscale.Closure.normalized_bound_gen`, with setup
coefficient `0`, contraction `ρ > 1/2` and axis coefficient `a > axisLimit`. -/
theorem margins (I : Inputs) {ρ a' : ℝ} (hρ : 1 / 2 < ρ)
    (ha : Real.sqrt (1 / (4 * Multiscale.Policy.Finf)) < a') :
    ∀ᶠ k : ℕ in atTop,
      (((chargedLedger I).ordinary k + entryToll k : ℕ) : ℝ) ≤
          scale k * squareRootEnvelope 0 k ∧
        (∀ i < (chargedLedger I).count k,
          logWidth ((chargedLedger I).width k i) ≤ ρ * logWidth k) ∧
        (∑ i ∈ range ((chargedLedger I).count k), (chargedLedger I).weight k i) ≤
          squareRootEnvelope a' k := by
  have ha' : Policy.axisLimit < a' := ha
  filter_upwards [ordinary_le I, ordinary_scale (ordinaryK I) (ordinaryC I) (le_refl (0 : ℝ)),
    I.width_le, width_margin_f I.widthConst hρ, I.weight_le,
    Policy.weight_margin I.weightConst ha', eventually_ge_atTop (cutoff I)]
    with k hOrd hSc hw hwm hwt hwtm hk
  have hnk : ¬ k < cutoff I := by omega
  have hW : widths I k = calls I k := if_pos hk
  refine ⟨?_, ?_, ?_⟩
  · have := hOrd.trans hSc
    simpa only [chargedLedger, AdaptiveRootFreeDriver.Ledger.withCutoff, hnk, ite_false, ledger,
      PreparedRectangleInvoice.driverLedger] using this
  · intro i hi
    have hi' : i < (calls I k).length := by
      simpa only [chargedLedger, AdaptiveRootFreeDriver.Ledger.withCutoff, hnk, ite_false, ledger,
        PreparedRectangleInvoice.driverLedger, hW] using hi
    have hmem : (calls I k).getD i 0 ∈ I.bankCalls k := by
      rw [List.getD_eq_getElem _ _ hi']; exact (mem_calls I).mp (List.getElem_mem hi')
    simpa only [chargedLedger, AdaptiveRootFreeDriver.Ledger.withCutoff, ledger,
      PreparedRectangleInvoice.driverLedger, hW] using hwm _ (hw _ hmem)
  · have hsum : (∑ i ∈ range ((chargedLedger I).count k), (chargedLedger I).weight k i) =
        ((calls I k).map fun u => scale u / scale k).sum := by
      simp only [chargedLedger, AdaptiveRootFreeDriver.Ledger.withCutoff, hnk, ite_false, ledger,
        PreparedRectangleInvoice.driverLedger, hW, AdaptiveRootFreeDriver.Ledger.weight]
      exact sum_getD (calls I k) (fun u => scale u / scale k)
    rw [hsum, calls, sum_map_flatten_replicate]
    exact hwt.trans hwtm

theorem pos_of_gt {C : ℝ} (hC : Cube.Numerics.cubeC < C) : 0 < C := by
  obtain ⟨a', ρ, ha, _, hρ1, hm⟩ := Cube.Numerics.cube_margins_of_gt hC
  have hs0 : 0 ≤ Real.sqrt (1 / (4 * Multiscale.Policy.Finf)) := Real.sqrt_nonneg _
  have hr : Real.sqrt ρ < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hr0 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  by_contra hneg
  have hneg : C ≤ 0 := le_of_not_gt hneg
  have : C ≤ C * Real.sqrt ρ := by nlinarith
  linarith

/-- The cube assembly as a `Cube.Design.Deliverable` at a coefficient above `cubeC`. -/
def deliverable (I : Inputs) (C : ℝ) (hC : Cube.Numerics.cubeC < C) : Cube.Design.Deliverable :=
  let hm := Cube.Numerics.cube_margins_of_gt hC
  { body := body I
    ledger := chargedLedger I
    degree := degree I
    local_step := local_step I
    rho := hm.choose_spec.choose
    setup := 0
    weight := hm.choose
    C := C
    hrho := by linarith [hm.choose_spec.choose_spec.2.1]
    hC := (pos_of_gt hC).le
    hSetup := pos_of_gt hC
    hMargin := hm.choose_spec.choose_spec.2.2.2
    margins := margins I hm.choose_spec.choose_spec.2.1 hm.choose_spec.choose_spec.1 }

/-- The normalized bound at every coefficient above `cubeC`. -/
theorem normalized_cube (I : Inputs) (C : ℝ) (hC : Cube.Numerics.cubeC < C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized (chargedLedger I) k ≤ M * squareRootEnvelope C k :=
  (deliverable I C hC).bound

/-- The closed cube program at every coefficient above `cubeC`. -/
theorem can_for (I : Inputs) (C : ℝ) (hC : Cube.Numerics.cubeC < C)
    (cl : Paint) (mode : Bool) {ι : Type} (k : ι → ℕ) (v : ∀ i, Binary.Bits (k i) → ℂ) :
    Can mode (fun i => 2 ^ k i) (p w (a (c cl))) (a (c cl))
      (fun i => (k i, (Binary.bits (k i)).tape (v i)))
      (fun i => output (k i) (v i)) (fun i => 2 ^ k i * cellRateFor C (k i)) := by
  obtain ⟨A, hA⟩ :=
    AdaptiveRootFreeDriver.charged_bound_for (chargedLedger I) (normalized_cube I C hC)
  have hDegree : 1 ≤ degree I := (by decide : 1 ≤ 2).trans (degree_ge I)
  apply RootFreePaintRAM.signal_can (k := k) cl mode
  refine ⟨AdaptiveRootFreeDriver.close (body I), A, degree I, fun i => ?_⟩
  simpa [AdaptiveRootFreeDriver.input, AdaptiveRootFreeDriver.peak, Bank.cap, Bank.closed] using
    ((AdaptiveRootFreeDriver.close_ok (body I) (chargedLedger I) (degree I) hDegree (local_step I)
      (k i) (v i)).mono (hA (k i)) le_rfl)

/-- The cube root-free kernel at every coefficient above `cubeC`. -/
theorem rootFreeKernel_cube (C : ℝ) (hC : Cube.Numerics.cubeC < C) (I : Inputs) :
    AdaptiveEnvelope.RootFreeKernel (AdaptiveEnvelope.coverRate C (pos_of_gt hC).le) :=
  fun cl mode _ k v => can_for I C hC cl mode k v

/-- The race statement at `cubeUpper`, the closest 40-digit rational above `cubeC`. -/
theorem race_bound_cube (I : Inputs) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((9409002501120211902568056984452382989669 : ℝ) /
            4262110802794192620739628339405243827532) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  have hq : ((Cube.Numerics.cubeUpper : ℚ) : ℝ) = (9409002501120211902568056984452382989669 : ℝ) /
      4262110802794192620739628339405243827532 := by
    unfold Cube.Numerics.cubeUpper; push_cast; ring
  have hlt := Cube.Numerics.cubeC_lt_cubeUpper
  rw [hq] at hlt
  obtain ⟨C, hC, hCq⟩ := exists_between hlt
  obtain ⟨planner, solve, W, hprogram, hwork, _⟩ :=
    AdaptiveEnvelope.dft_of_root_free_walsh_margins (pos_of_gt hC).le (rootFreeKernel_cube C hC I)
  exact ⟨planner, solve, W, hprogram, hwork _ hCq⟩

end
end Cube.TopLevel


