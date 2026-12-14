-- Prove2me | Definitions.hex_89.hex_54.Def_DSubmissionMultiscaleTopLevel
-- name    : DSubmissionMultiscaleTopLevel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:43:25.150044+00:00
-- url     : https://prove2.me/theorems/8954d543-fe56-5c4c-b1ca-7fbd6e714868
-- title:
--   D module Submission.Multiscale.TopLevel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
import Definitions.hex_52.hex_97.Def_DSubmissionMultiscaleBank
import Definitions.hex_70.hex_15.Def_DSubmissionMultiscaleGenericStepRAM
import Definitions.hex_02.hex_a3.Def_DSubmissionMultiscaleClosure3
import Definitions.hex_7e.hex_d2.Def_DSubmissionMultiscaleNumerics
import Definitions.hex_f5.hex_4f.Def_DSubmissionAdaptiveNativePreparedPhysicalWalsh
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
import Definitions.hex_68.hex_23.Def_DSubmissionAdaptiveEnvelopeCompiler
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The closed multiscale Walsh native and its coefficient

End-to-end assembly of the multiscale step, mirroring the leader's
`AdaptiveRootFreeKernelRAM` (open step, `Ready`, `cutoff`, `body`,
`chargedLedger`, `local_step`) and `LinearMiddleOptimalEnvelope`
(`normalized_for`, `can_for`): credit to the original authors of those files.

The body is `guarded cutoff (GenericStepRAM.step BoundaryRAM.execute prepare)`.
At width `k` it runs the planner once and then, for each of the
`groups k · chunks` packed banks, the normalized middle traversal whose grade
boundaries are dispatched to `BoundaryRAM.execute` on `boundaryPlans`.
The ledger is explicit: the ordinary bill is `AdaptivePreparedStepRAM.ordinary`
with the planner's `prepareWork` and the traversal sum of the boundary
ordinary works; the callback list is `groups·chunks` copies of the traversal's
callback list.

The parts not proved here are bundled in `Inputs`: the planner program with its
OK theorem, the cap of one boundary, and three eventual counting bounds that
feed `Policy.ordinary_margin`, `Policy.width_margin` and `Policy.weight_margin`.
Everything else (the step, its semantics and resources, the descent, the
margins, the closure and the coefficient) is proved for every `I : Inputs`. -/

namespace Multiscale.TopLevel
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open AdaptiveDFT
open AdaptiveDFT.AdaptiveAxisPassRAM (ChildPort)
open AdaptiveDFT.AdaptiveRootFreeDriver (Ledger scale entryToll cellRateFor normalized input output peak)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open AdaptiveDFT.MiddleGradeInjectionRAM (Data Rectangular)
open AdaptiveDFT.RectangleCallbackLedgerRAM (AtWidth)
open AdaptiveDFT.PreparedRectangleInvoice (price)
open AdaptiveDFT.FlatMiddleSchedulerRAM (chunks capacity RowWalsh)
open Multiscale.WidthPlan
noncomputable section

/-! ## The concrete traversal of width `k` -/

/-- Boundary plans of every grade pair. -/
def plans (k : ℕ) : (GradeBoundaryLinkRAM.Plans BoundaryRAM.Plan).T :=
  (shape k).boundaryPlans (banks k) (m k) (f k) (t k) (hL k)

def complementTape (k : ℕ) : Tape ℕ := PreparedPhysicalWalsh.complement (t k)
def gaugeTable (k : ℕ) : Tape (ℕ × ℕ) := MiddleGaugeTableRAM.table (m k + a k) (f k)

/-- Gauge parameters `((t, e), P, G)`. -/
def params (k : ℕ) : MiddleGaugeReadoutRAM.Params.T :=
  ((t k, e k), complementTape k, gaugeTable k)

def traversal (k : ℕ) : (GenericBatchRAM.Traversal BoundaryRAM.Plan).T := (plans k, params k)

/-- The planner output required at width `k`. -/
def preparationAt (k : ℕ) : (GenericStepRAM.Preparation BoundaryRAM.Plan).T :=
  GenericStepRAM.preparation (tail k) (W k) (R k) (2 ^ low k) (slots k) (traversal k)

/-- Callbacks of one bank traversal: down boundaries then up boundaries. -/
def travCalls (k : ℕ) : List ℕ :=
  (List.range (t k)).flatMap fun i =>
    Shape.boundaryCallbacks (banks k) (m k) (f k) (t k) (t k - i) (t k - i - 1) ++
      Shape.boundaryCallbacks (banks k) (m k) (f k) (t k) i (i + 1)

/-- All callbacks of the step: one traversal per packed bank. -/
def calls (k : ℕ) : List ℕ :=
  (List.replicate (groups k * chunks (R k) (slots k)) (travCalls k)).flatten

def blankData (k : ℕ) : Data := Tape.tab (W k) fun _ => Tape.empty _

/-- The normalized traversal overhead of one bank (17 times the link overhead). -/
def bankOverhead (k : ℕ) : ℕ :=
  17 * GradeBoundaryLinkRAM.overhead (t k) (W k) (2 ^ low k) (e k) (complementTape k)
    (gaugeTable k) (blankData k) (blankData k)

/-- Ordinary (non-callback) work of one bank traversal. -/
def bankOrd (k : ℕ) : ℕ :=
  bankOverhead k + ∑ i ∈ range (t k),
    (Shape.boundaryWork (banks k) (m k) (f k) (t k) (t k - i) (t k - i - 1) + 22 +
      (Shape.boundaryWork (banks k) (m k) (f k) (t k) i (i + 1) + 22))

/-- The ordinary bill of the step, given the planner's work. -/
def ordinaryOf (prepareWork : ℕ → ℕ) (k : ℕ) : ℕ :=
  AdaptivePreparedStepRAM.ordinary (prepareWork k) k (tail k) (R k) (slots k) (groups k)
    (fun _ _ => bankOrd k)

/-- The polynomial base of the policy margins. -/
def poly (k : ℕ) : ℝ := ((Policy.L k + 2 * Policy.beta k + 4 : ℕ) : ℝ)

/-! ## The unproved inputs -/

/-- Everything the assembly takes as given. -/
structure Inputs where
  /-- The closed planner. -/
  prepare : Prog false w (GenericStepRAM.Preparation BoundaryRAM.Plan)
  prepareWork : ℕ → ℕ
  prepareDegree : ℕ
  /-- The planner computes the preparation, eventually, within a polynomial cap. -/
  prepare_ok : ∀ᶠ k : ℕ in atTop,
    (run prepare k).OK (preparationAt k) (prepareWork k) ((2 ^ k + 2) ^ prepareDegree)
  capDegree : ℕ
  /-- The word cap of every adjacent boundary is polynomial in `2^k`. -/
  boundary_cap : ∀ᶠ k : ℕ in atTop, ∀ src dst, src ≤ t k → dst ≤ t k →
    (src + 1 = dst ∨ dst + 1 = src) →
    Shape.boundaryCap (banks k) (m k) (f k) (t k) src dst ≤ (2 ^ k + 2) ^ capDegree
  widthConst : ℕ
  /-- Every callback width is at most `c·Q·f` (`c·Q` axes of `f` bits). -/
  width_le : ∀ᶠ k : ℕ in atTop, ∀ u ∈ travCalls k, u ≤ widthConst * Policy.Q k * f k
  weightConst : ℕ
  /-- The normalized callback weight is `2^β` times a polynomial (`weight_margin`). -/
  weight_le : ∀ᶠ k : ℕ in atTop,
    ((calls k).map fun u => scale u / scale k).sum ≤
      poly k ^ (weightConst * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k
  prepareConst : ℕ
  /-- The planner's work is `2^k √(k+1) · 64^L` times a polynomial (`ordinary_margin`). -/
  prepare_work_le : ∀ᶠ k : ℕ in atTop,
    (prepareWork k : ℝ) ≤
      scale k * ((64 : ℝ) ^ Policy.L k * poly k ^ (prepareConst * (Policy.d k + 1)))
  bankConst : ℕ
  /-- The ordinary work of all `groups·chunks` bank traversals is
  `2^k √(k+1) · 64^L` times a polynomial (`ordinary_margin`). -/
  bank_work_le : ∀ᶠ k : ℕ in atTop,
    ((groups k * chunks (R k) (slots k) * bankOrd k : ℕ) : ℝ) ≤
      scale k * ((64 : ℝ) ^ Policy.L k * poly k ^ (bankConst * (Policy.d k + 1)))

/-! ## Bookkeeping -/

theorem price_append (p : ℕ → ℕ) (x y : List ℕ) :
    price p (x ++ y) = price p x + price p y := by simp [price]

theorem price_flatMap_range (p : ℕ → ℕ) (g : ℕ → List ℕ) (n : ℕ) :
    price p ((List.range n).flatMap g) = ∑ j ∈ range n, price p (g j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, price_append, ih, sum_range_succ]; simp [price]

theorem price_flatten_replicate (p : ℕ → ℕ) (n : ℕ) (l : List ℕ) :
    price p (List.replicate n l).flatten = n * price p l := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, price_append, ih]; ring

theorem price_calls (p : ℕ → ℕ) (k : ℕ) :
    price p (calls k) = groups k * chunks (R k) (slots k) * price p (travCalls k) :=
  price_flatten_replicate _ _ _

theorem price_trav (p : ℕ → ℕ) (k : ℕ) :
    price p (travCalls k) = ∑ i ∈ range (t k),
      (price p (Shape.boundaryCallbacks (banks k) (m k) (f k) (t k) (t k - i) (t k - i - 1)) +
        price p (Shape.boundaryCallbacks (banks k) (m k) (f k) (t k) i (i + 1))) := by
  unfold travCalls
  rw [price_flatMap_range]
  simp only [price_append]

theorem groups_pos (k : ℕ) : 0 < groups k * chunks (R k) (slots k) :=
  Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)

theorem mem_calls {k u : ℕ} : u ∈ calls k ↔ u ∈ travCalls k := by
  unfold calls
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hu⟩
    rw [(List.mem_replicate.mp hl).2] at hu
    exact hu
  · intro hu
    exact ⟨travCalls k, List.mem_replicate.mpr ⟨(groups_pos k).ne', rfl⟩, hu⟩

theorem mem_trav {k src dst u : ℕ} (hs : src ≤ t k) (hd : dst ≤ t k)
    (adj : src + 1 = dst ∨ dst + 1 = src)
    (hu : u ∈ Shape.boundaryCallbacks (banks k) (m k) (f k) (t k) src dst) : u ∈ travCalls k := by
  unfold travCalls
  rw [List.mem_flatMap]
  rcases adj with h | h
  · exact ⟨src, List.mem_range.mpr (by omega), List.mem_append_right _ (h ▸ hu)⟩
  · refine ⟨t k - src, List.mem_range.mpr (by omega), List.mem_append_left _ ?_⟩
    have e1 : t k - (t k - src) = src := by omega
    rw [e1, show src - 1 = dst by omega]; exact hu

theorem ordinary_split (pw k tl B S K x y : ℕ) :
    AdaptivePreparedStepRAM.ordinary pw k tl B S K (fun _ _ => x + y) =
      AdaptivePreparedStepRAM.ordinary pw k tl B S K (fun _ _ => x) + K * chunks B S * y := by
  unfold AdaptivePreparedStepRAM.ordinary
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem overhead_congr (t W V e : ℕ) (P : Tape ℕ) (G : Tape (ℕ × ℕ)) (U Y U' Y' : Data)
    (hU : U.len = U'.len) (hY : Y.len = Y'.len) :
    GradeBoundaryLinkRAM.overhead t W V e P G U Y = GradeBoundaryLinkRAM.overhead t W V e P G U' Y' := by
  unfold GradeBoundaryLinkRAM.overhead; rw [hU, hY]

theorem bill_eq (ov n : ℕ) (a b c d : ℕ → ℕ) (x : ℕ) :
    ov + ∑ i ∈ range n, (a i + c i + x + (b i + d i + x)) =
      ov + ∑ i ∈ range n, (a i + x + (b i + x)) + ∑ i ∈ range n, (c i + d i) := by
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem sum_getD (l : List ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range l.length, g (l.getD i 0) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

theorem parts_le (k : ℕ) (hf : 0 < f k) :
    W k ≤ 2 ^ k ∧ slots k ≤ 2 ^ k ∧ 2 ^ low k ≤ 2 ^ k := by
  have hc := W_le k hf
  have hW := W_pos k
  have hS : 0 < slots k := Nat.two_pow_pos _
  have hV : 0 < 2 ^ low k := Nat.two_pow_pos _
  have hWS : W k * slots k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_right _ hV) hc
  exact ⟨le_trans (Nat.le_mul_of_pos_right _ hS) hWS, le_trans (Nat.le_mul_of_pos_left _ hW) hWS,
    le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hW hS)) hc⟩

/-! ## The open step -/

/-- The open multiscale step. -/
def step (I : Inputs) : AdaptiveRootFreeDriver.OpenWalsh :=
  GenericStepRAM.step BoundaryRAM.execute I.prepare

set_option maxHeartbeats 8000000 in
/-- The multiscale scheduler computes Walsh on every complex input and pays the
ordinary estimate plus the price of the emitted callback list. -/
theorem open_ok (I : Inputs) (k cap : ℕ) (v : Binary.Bits k → ℂ) (h : Handler ChildPort)
    (p : ℕ → ℕ) (hf : 0 < f k) (hz : 1 ≤ Policy.z k)
    (hprep : (run I.prepare k).OK (preparationAt k) (I.prepareWork k) cap)
    (hbcap : ∀ src dst, src ≤ t k → dst ≤ t k → (src + 1 = dst ∨ dst + 1 = src) →
      Shape.boundaryCap (banks k) (m k) (f k) (t k) src dst ≤ cap)
    (hsmall : 12 * 2 ^ k + 20 ≤ cap)
    (use : ∀ u ∈ travCalls k, AtWidth h u (p u) cap) :
    ((step I).run h (input k v)).OK (output k v) (ordinaryOf I.prepareWork k + price p (calls k))
      cap := by
  have hm := twice_t k hz
  have hOdd := m_odd k hz
  have hS : Shape.WidthSetup (shape k) (banks k) (m k) (f k) (t k) :=
    ⟨hf, m_pos k, hm, banks_cover k⟩
  have hc : Shape.AdjacentContracts (banks k) (m k) (f k) (t k) h p cap :=
    fun src dst hs hd adj => ⟨hbcap src dst hs hd adj, fun u hu => use u (mem_trav hs hd adj hu)⟩
  let route := Shape.msRoute (banks k) (m k) (f k) (t k) (hL k) h
  have hroute := Shape.ms_adjacent (banks k) (m k) (f k) (t k) (hL k) h hS p cap hc
  let X := (Binary.bits k).tape v
  let packed (b j : ℕ) := MiddleBankPackingRAM.packed (W k) (R k) (2 ^ low k) (slots k)
    (b * capacity (W k) (2 ^ low k) (slots k)) (j * R k) X
  let Y (b j : ℕ) := PreparedPhysicalWalsh.result route (t k) (m k) (a k) (f k) (packed b j)
  have hY : RowWalsh (low k) (W k) (R k) (slots k) (groups k) X Y :=
    PreparedPhysicalWalsh.scheduler_rows (a k) (f k) (slots k) (groups k) hm hOdd route hroute X Y
      (fun _ _ _ _ => rfl)
  obtain ⟨hWk, hSk, hVk⟩ := parts_le k hf
  have hRS := R_le_slots k
  have hk2 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  have htl := t_le_low k hf
  have hlk := low_le_k k
  have hel := e_le k
  have hP : (complementTape k).len = R k := SparseMiddleGradesRAM.grade_len _ _
  have hG : (gaugeTable k).len = 2 ^ low k := MiddleGaugeTableRAM.table_len ..
  have hBank (b j : ℕ) :
      ((GradeBoundaryLinkRAM.normalized BoundaryRAM.execute).run h
        ((traversal k).1, (traversal k).2, packed b j)).OK (Y b j)
        (bankOrd k + price p (travCalls k)) cap := by
    have hU : (packed b j).len = W k := (MiddleBankPackingRAM.packed_rectangular ..).1
    have hX : Rectangular (W k) (R k) (2 ^ low k)
        (MiddleGaugeReadoutRAM.image 0 1 (complementTape k) (gaugeTable k) (packed b j)) :=
      PackedMiddleSemantics.gauge_shape 0 1 _ _ _ _ _ _ hU hP hG
    have hUp := (PackedMiddleSemantics.up_spec (PackedWalshGauge.physicalQuery (a k) (f k) hm)
      (PackedWalshGauge.physical_comm (a k) (f k) hm) route hroute _ hX (t k) le_rfl).1.1
    have hchoose : ∀ r < t k, (2 * t k).choose (r + 1) ≤ 2 ^ k := fun r _ =>
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hb := Shape.ms_bank_ok (banks k) (m k) (f k) (t k) (hL k) h hS p cap hc (e k)
      (complementTape k) (gaugeTable k) (packed b j) hX
      (by rw [hU, hP, hG]; omega) (by omega) (by omega)
      (fun r hr => by have := hchoose r hr; change _ + _ + W k + _ + 2 ^ low k + 2 ≤ cap; omega)
      (by rw [hP, hG]; change W k + _ + _ + 2 ≤ cap; omega)
    refine hb.mono (le_of_eq ?_) le_rfl
    unfold bankOrd bankOverhead
    rw [price_trav, overhead_congr _ _ _ _ _ _ _ _ (blankData k) (blankData k)
      (by rw [hU]; exact (Tape.len_tab ..).symm) (by rw [hUp]; exact (Tape.len_tab ..).symm)]
    unfold Shape.boundaryBill
    exact bill_eq _ _ _ _ _ _ _
  have hstep := GenericStepRAM.step_ok_at BoundaryRAM.execute I.prepare h k (low k) (tail k) (W k)
    (R k) (slots k) (groups k) cap (I.prepareWork k) (split k) (traversal k) v Y
    (fun _ _ => bankOrd k + price p (travCalls k)) hprep (W_pos k) (R_pos k) hRS (fill k hf)
    ((peak_le k hf).trans hsmall) ((final_le k).trans hsmall) (fun b _ j _ => hBank b j) hY
  refine hstep.mono (le_of_eq ?_) le_rfl
  unfold ordinaryOf
  rw [ordinary_split, price_calls]

/-! ## Readiness, cutoff and the charged ledger -/

/-- All facts the open step needs at width `k`. -/
def Ready (I : Inputs) (k : ℕ) : Prop :=
  4 ≤ k ∧ 1 ≤ Policy.z k ∧ 0 < f k ∧
    (run I.prepare k).OK (preparationAt k) (I.prepareWork k) ((2 ^ k + 2) ^ I.prepareDegree) ∧
    (∀ src dst, src ≤ t k → dst ≤ t k → (src + 1 = dst ∨ dst + 1 = src) →
      Shape.boundaryCap (banks k) (m k) (f k) (t k) src dst ≤ (2 ^ k + 2) ^ I.capDegree) ∧
    ∀ u ∈ travCalls k, u < k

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
theorem eventually_descends (I : Inputs) : ∀ᶠ k : ℕ in atTop, ∀ u ∈ travCalls k, u < k := by
  filter_upwards [I.width_le, Policy.width_margin I.widthConst (show (2 / 3 : ℝ) < 3 / 4 by norm_num),
    eventually_ge_atTop 1] with k hw hm hk u hu
  have hle : u ≤ I.widthConst * Policy.Q k * (k / Policy.m k) :=
    (hw u hu).trans (Nat.mul_le_mul_left _ (f_le k))
  have h1 := hm u hle
  have h2 := logWidth_pos hk
  by_contra hcon
  have h3 := logWidth_mono (show k ≤ u by omega)
  linarith

theorem eventually_ready (I : Inputs) : ∀ᶠ k : ℕ in atTop, Ready I k := by
  filter_upwards [eventually_ge_atTop 4, eventually_z, eventually_f_pos, I.prepare_ok,
    I.boundary_cap, eventually_descends I] with k h4 hz hf hp hb hd
  exact ⟨h4, by omega, hf, hp, hb, hd⟩

def cutoff (I : Inputs) : ℕ := (eventually_atTop.1 (eventually_ready I)).choose

theorem cutoff_ready (I : Inputs) (k : ℕ) (hk : cutoff I ≤ k) : Ready I k :=
  (eventually_atTop.1 (eventually_ready I)).choose_spec k hk

/-- The emitted callback list, empty below the cutoff. -/
def widths (I : Inputs) (k : ℕ) : List ℕ := if cutoff I ≤ k then calls k else []

theorem widths_lt (I : Inputs) (k u : ℕ) (hu : u ∈ widths I k) : u < k := by
  unfold widths at hu
  split_ifs at hu with hk
  · exact (cutoff_ready I k hk).2.2.2.2.2 u (mem_calls.mp hu)
  · simp at hu

def ledger (I : Inputs) : Ledger :=
  PreparedRectangleInvoice.driverLedger (ordinaryOf I.prepareWork) (widths I) (widths_lt I)

def degree (I : Inputs) : ℕ := max (max 2 I.prepareDegree) (max I.capDegree (cutoff I))

def body (I : Inputs) : AdaptiveRootFreeDriver.OpenWalsh :=
  AdaptiveRootFreeDriver.guarded (cutoff I) (step I)

def chargedLedger (I : Inputs) : Ledger := (ledger I).withCutoff (cutoff I)

theorem degree_ge (I : Inputs) : 2 ≤ degree I := (le_max_left _ _).trans (le_max_left _ _)

theorem pow_le_peak (I : Inputs) (k n : ℕ) (hn : n ≤ degree I) :
    (2 ^ k + 2) ^ n ≤ peak (degree I) k :=
  Nat.pow_le_pow_right (by positivity) hn

theorem local_step (I : Inputs) : AdaptiveRootFreeDriver.LocalStep (body I) (chargedLedger I) (degree I) := by
  have hCutoff : cutoff I ≤ peak (degree I) 0 := by
    change cutoff I ≤ 3 ^ degree I
    exact (Nat.lt_two_pow_self (n := cutoff I)).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
        (Nat.pow_le_pow_right (by decide : 0 < 3) ((le_max_right _ _).trans (le_max_right _ _))))
  apply AdaptiveRootFreeDriver.guarded_ok (cutoff I) (step I) (ledger I) (degree I) (degree_ge I) hCutoff
  intro k hk v h p cap hCap hChild
  obtain ⟨h4, hz, hf, hprep, hbcap, _⟩ := cutoff_ready I k hk
  have hW : widths I k = calls k := if_pos hk
  have use : ∀ u ∈ travCalls k, AtWidth h u (p u) cap := by
    intro u hu
    have hu' : u ∈ widths I k := hW ▸ mem_calls.mpr hu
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
  exact open_ok I k cap v h p hf hz (hprep.mono le_rfl hP)
    (fun src dst hs hd adj => (hbcap src dst hs hd adj).trans hB) hsmall use

/-! ## Margins and the closure -/

theorem poly_ge (k : ℕ) : (4 : ℝ) ≤ poly k := by
  unfold poly; push_cast; linarith [(Nat.cast_nonneg (Policy.L k) : (0:ℝ) ≤ _),
    (Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]

/-! ### The scheduler's own ordinary work -/

theorem two_pow_beta_lt (k : ℕ) : 2 ^ Policy.beta k < 3 ^ (Policy.L k + 2) := by
  have h1 := Nat.lt_pow_succ_log_self (b := 3) (by norm_num) (2 ^ Policy.beta k)
  have h2 : Nat.log 3 (2 ^ Policy.beta k) ≤ Policy.L k + 1 := by
    unfold Policy.L Policy.oddL; dsimp only; split_ifs <;> omega
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem eight_pow_le (k : ℕ) : 8 ^ Policy.beta k ≤ 729 * 64 ^ Policy.L k := by
  have h3 : (2 ^ Policy.beta k) ^ 3 ≤ (3 ^ (Policy.L k + 2)) ^ 3 :=
    Nat.pow_le_pow_left (two_pow_beta_lt k).le 3
  have e1 : (2 ^ Policy.beta k) ^ 3 = 8 ^ Policy.beta k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (3 ^ (Policy.L k + 2)) ^ 3 = 27 ^ Policy.L k * 729 := by
    rw [← pow_mul, mul_comm, pow_mul, pow_add]; norm_num
  have h27 : 27 ^ Policy.L k ≤ 64 ^ Policy.L k := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem tail_le (k : ℕ) : tail k ≤ reserve k + labelBits k + 2 * (m k + a k) := by
  have hD : 0 < 2 * (m k + a k) := by have := m_pos k; omega
  have hq := Nat.lt_mul_div_succ (k - (reserve k + labelBits k)) hD
  rw [Nat.mul_add, mul_one] at hq
  have hl : low k = 2 * (m k + a k) * ((k - (reserve k + labelBits k)) / (2 * (m k + a k))) := rfl
  unfold tail
  rw [hl]
  generalize 2 * (m k + a k) * ((k - (reserve k + labelBits k)) / (2 * (m k + a k))) = Z at hq ⊢
  omega

theorem zpow_le_sqrt (k : ℕ) : ((2 : ℝ) ^ Policy.z k) ≤ Real.sqrt ((k : ℝ) + 1) := by
  have h3 : 2 * Policy.z k ≤ Policy.u k := by unfold Policy.z; omega
  have hk : 2 ^ (2 * Policy.z k) ≤ k + 1 :=
    (Nat.pow_le_pow_right (by norm_num) h3).trans (Nat.pow_log_le_self 2 (by omega))
  have hr : ((2 : ℝ) ^ Policy.z k) ^ 2 ≤ (k : ℝ) + 1 := by
    rw [← pow_mul, mul_comm]; exact_mod_cast hk
  calc (2 : ℝ) ^ Policy.z k = Real.sqrt (((2 : ℝ) ^ Policy.z k) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt hr

/-- The scheduler's own work (outside the planner and the banks). -/
theorem sched_le (k : ℕ) :
    ((9000 * (2 ^ k + 1) + 96 * (2 ^ k + 1) * (tail k + 1) + 80 : ℕ) : ℝ) ≤
      scale k * ((64 : ℝ) ^ Policy.L k * 859424) := by
  have hT : tail k + 1 ≤ 3 * (2 ^ Policy.z k) + 5 + 6 * 8 ^ Policy.beta k := by
    have := tail_le k; have := demand_le k
    have hm : m k = 2 ^ Policy.z k + 1 := rfl
    omega
  have h8 := eight_pow_le k
  set N : ℝ := ((2 ^ k : ℕ) : ℝ)
  set s := Real.sqrt ((k : ℝ) + 1)
  set E : ℝ := (64 : ℝ) ^ Policy.L k
  set x : ℝ := (2 : ℝ) ^ Policy.z k
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hs : 1 ≤ s := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ s := Real.sqrt_le_sqrt (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  have hE : 1 ≤ E := one_le_pow₀ (by norm_num)
  have hx : x ≤ s := zpow_le_sqrt k
  have hTr : ((tail k + 1 : ℕ) : ℝ) ≤ 4382 * (s * E) := by
    have h1 : ((tail k + 1 : ℕ) : ℝ) ≤ 3 * x + 5 + 6 * (729 * E) := by
      have : ((tail k + 1 : ℕ) : ℝ) ≤ ((3 * (2 ^ Policy.z k) + 5 + 6 * (729 * 64 ^ Policy.L k) : ℕ) : ℝ) := by
        exact_mod_cast hT.trans (by omega)
      simpa [x, E] using this
    have hsE : 1 ≤ s * E := one_le_mul_of_one_le_of_one_le hs hE
    have hxE : x ≤ s * E := hx.trans (le_mul_of_one_le_right (by linarith) hE)
    have hEs : E ≤ s * E := le_mul_of_one_le_left (by linarith) hs
    linarith
  have hscale : scale k = N * s := rfl
  rw [hscale]
  have hsE : 1 ≤ s * E := one_le_mul_of_one_le_of_one_le hs hE
  have hNsE : N ≤ N * (s * E) := le_mul_of_one_le_right (by linarith) hsE
  have e : ((9000 * (2 ^ k + 1) + 96 * (2 ^ k + 1) * (tail k + 1) + 80 : ℕ) : ℝ) =
      9000 * (N + 1) + 96 * (N + 1) * ((tail k + 1 : ℕ) : ℝ) + 80 := by
    simp only [N]; push_cast; ring
  rw [e]
  have hT0 : (0 : ℝ) ≤ ((tail k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : 96 * (N + 1) * ((tail k + 1 : ℕ) : ℝ) ≤ 192 * N * (4382 * (s * E)) := by
    have : 96 * (N + 1) ≤ 192 * N := by linarith
    calc 96 * (N + 1) * ((tail k + 1 : ℕ) : ℝ) ≤ 192 * N * ((tail k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right this hT0
      _ ≤ 192 * N * (4382 * (s * E)) := mul_le_mul_of_nonneg_left hTr (by linarith)
  nlinarith

theorem ordinary_split_eq (pw : ℕ → ℕ) (k : ℕ) :
    ordinaryOf pw k = pw k + (9000 * (2 ^ k + 1) + 96 * (2 ^ k + 1) * (tail k + 1) + 80) +
      groups k * chunks (R k) (slots k) * bankOrd k := by
  unfold ordinaryOf AdaptivePreparedStepRAM.ordinary
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

def ordinaryConst (I : Inputs) : ℕ := I.prepareConst + I.bankConst + 10

theorem ordinary_le (I : Inputs) : ∀ᶠ k : ℕ in atTop,
    (ordinaryOf I.prepareWork k : ℝ) ≤
      scale k * ((64 : ℝ) ^ Policy.L k * poly k ^ (ordinaryConst I * (Policy.d k + 1))) := by
  filter_upwards [I.prepare_work_le, I.bank_work_le] with k h1 h2
  have h3 := sched_le k
  rw [ordinary_split_eq]
  push_cast at h1 h2 h3 ⊢
  set P := poly k
  set E : ℝ := (64 : ℝ) ^ Policy.L k
  set n := Policy.d k + 1
  have hP := poly_ge k
  have hE : 1 ≤ E := one_le_pow₀ (by norm_num)
  have hsc : 0 ≤ scale k := (AdaptiveDFT.AdaptiveRootFreeDriver.scale_pos k).le
  set Q1 := P ^ (I.prepareConst * n)
  set Q2 := P ^ (I.bankConst * n)
  have hQ1 : 1 ≤ Q1 := one_le_pow₀ (by linarith)
  have hQ2 : 1 ≤ Q2 := one_le_pow₀ (by linarith)
  have hQ3 : (1048576 : ℝ) ≤ P ^ (10 * n) := by
    calc (1048576 : ℝ) = 4 ^ 10 := by norm_num
      _ ≤ P ^ 10 := pow_le_pow_left₀ (by norm_num) hP 10
      _ ≤ P ^ (10 * n) := pow_le_pow_right₀ (by linarith) (by omega)
  have hsplit : P ^ (ordinaryConst I * n) = Q1 * Q2 * P ^ (10 * n) := by
    simp only [Q1, Q2, ordinaryConst]; rw [add_mul, add_mul, pow_add, pow_add]
  rw [hsplit]
  have hQ12 : 1 ≤ Q1 * Q2 := one_le_mul_of_one_le_of_one_le hQ1 hQ2
  have key : Q1 + 859424 + Q2 ≤ Q1 * Q2 * P ^ (10 * n) := by nlinarith
  have hsE : 0 ≤ scale k * E := mul_nonneg hsc (by linarith)
  have := mul_le_mul_of_nonneg_left key hsE
  nlinarith

theorem ordinary_absorb (I : Inputs) : ∀ᶠ k : ℕ in atTop,
    ((ordinaryOf I.prepareWork k + 6 + entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope 3 k := by
  filter_upwards [ordinary_le I, Policy.ordinary_margin (ordinaryConst I + 4)] with k h1 h2
  set c := ordinaryConst I
  set P := poly k
  set A := (64 : ℝ) ^ Policy.L k * P ^ (c * (Policy.d k + 1))
  have hP := poly_ge k
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by linarith))
  have hsc : ((2 ^ k : ℕ) : ℝ) ≤ scale k := by
    unfold scale
    have : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((k : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    have h0 : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hpow : (130 : ℝ) ≤ P ^ (4 * (Policy.d k + 1)) := by
    calc (130 : ℝ) ≤ 4 ^ 4 := by norm_num
      _ ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num) hP 4
      _ ≤ P ^ (4 * (Policy.d k + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
  have hE : ((6 + entryToll k : ℕ) : ℝ) ≤ 129 * ((2 ^ k : ℕ) : ℝ) := by
    unfold entryToll
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h' : 6 + (60 * (2 ^ k + 1) + 3) ≤ 129 * 2 ^ k := by omega
    exact_mod_cast h'
  have hsc0 : 0 ≤ scale k := (AdaptiveDFT.AdaptiveRootFreeDriver.scale_pos k).le
  have hsplit : (64 : ℝ) ^ Policy.L k * P ^ ((c + 4) * (Policy.d k + 1)) =
      A * P ^ (4 * (Policy.d k + 1)) := by
    simp only [A]; rw [add_mul, pow_add]; ring
  have key : ((ordinaryOf I.prepareWork k + 6 + entryToll k : ℕ) : ℝ) ≤
      scale k * ((64 : ℝ) ^ Policy.L k * P ^ ((c + 4) * (Policy.d k + 1))) := by
    rw [hsplit]
    have e1 : ((ordinaryOf I.prepareWork k + 6 + entryToll k : ℕ) : ℝ) =
        (ordinaryOf I.prepareWork k : ℝ) + ((6 + entryToll k : ℕ) : ℝ) := by push_cast; ring
    rw [e1]
    have : scale k * A + 129 * scale k ≤ scale k * (A * P ^ (4 * (Policy.d k + 1))) := by
      have : A + 129 ≤ A * P ^ (4 * (Policy.d k + 1)) := by nlinarith
      nlinarith
    nlinarith
  exact key.trans (mul_le_mul_of_nonneg_left h2 hsc0)

theorem normalized_ms (I : Inputs) (C : ℝ) (hC : Policy.Cinf < C) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized (chargedLedger I) k ≤ M * squareRootEnvelope C k := by
  obtain ⟨a', ρ, ha, hρ, _, hmargin⟩ := Policy.margins_of_gt hC
  have h3 : 3 < C := Policy.three_lt_Cinf.trans hC
  apply Multiscale.Closure.normalized_bound_gen (chargedLedger I) (rho := ρ) (a := a') (s := 3)
    (by linarith) (by linarith) h3 hmargin
  filter_upwards [ordinary_absorb I, I.width_le, Policy.width_margin I.widthConst hρ, I.weight_le,
    Policy.weight_margin I.weightConst ha, eventually_ge_atTop (cutoff I)]
    with k hOrd hw hwm hwt hwtm hk
  have hnk : ¬ k < cutoff I := by omega
  have hW : widths I k = calls k := if_pos hk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [chargedLedger, Ledger.withCutoff, hnk, ite_false, ledger,
      PreparedRectangleInvoice.driverLedger] using hOrd
  · intro i hi
    have hi' : i < (calls k).length := by
      simpa only [chargedLedger, Ledger.withCutoff, hnk, ite_false, ledger,
        PreparedRectangleInvoice.driverLedger, hW] using hi
    have hmem : (calls k).getD i 0 ∈ travCalls k := by
      rw [List.getD_eq_getElem _ _ hi']; exact mem_calls.mp (List.getElem_mem hi')
    have hle := (hw _ hmem).trans (Nat.mul_le_mul_left _ (f_le k))
    simpa only [chargedLedger, Ledger.withCutoff, ledger, PreparedRectangleInvoice.driverLedger, hW]
      using hwm _ hle
  · have hsum : (∑ i ∈ range ((chargedLedger I).count k), (chargedLedger I).weight k i) =
        ((calls k).map fun u => scale u / scale k).sum := by
      simp only [chargedLedger, Ledger.withCutoff, hnk, ite_false, ledger,
        PreparedRectangleInvoice.driverLedger, hW, Ledger.weight]
      exact sum_getD (calls k) (fun u => scale u / scale k)
    rw [hsum]
    exact hwt.trans hwtm

/-- The closed multiscale program at every coefficient above `C_∞`. -/
theorem can_for (I : Inputs) (C : ℝ) (hC : Policy.Cinf < C)
    (cl : Paint) (mode : Bool) {ι : Type} (k : ι → ℕ) (v : ∀ i, Binary.Bits (k i) → ℂ) :
    Can mode (fun i => 2 ^ k i) (p w (a (c cl))) (a (c cl))
      (fun i => (k i, (Binary.bits (k i)).tape (v i)))
      (fun i => output (k i) (v i)) (fun i => 2 ^ k i * cellRateFor C (k i)) := by
  obtain ⟨A, hA⟩ := AdaptiveRootFreeDriver.charged_bound_for (chargedLedger I) (normalized_ms I C hC)
  have hDegree : 1 ≤ degree I := (by decide : 1 ≤ 2).trans (degree_ge I)
  apply RootFreePaintRAM.signal_can (k := k) cl mode
  refine ⟨AdaptiveRootFreeDriver.close (body I), A, degree I, fun i => ?_⟩
  simpa [AdaptiveRootFreeDriver.input, AdaptiveRootFreeDriver.peak, Bank.cap, Bank.closed] using
    ((AdaptiveRootFreeDriver.close_ok (body I) (chargedLedger I) (degree I) hDegree (local_step I)
      (k i) (v i)).mono (hA (k i)) le_rfl)

theorem Cinf_nonneg_of_lt {C : ℝ} (hC : Policy.Cinf < C) : 0 ≤ C := by
  have := Policy.three_lt_Cinf; linarith

/-- The multiscale root-free kernel at every coefficient above `C_∞`. -/
theorem rootFreeKernel_ms (C : ℝ) (hC : Policy.Cinf < C) (I : Inputs) :
    AdaptiveEnvelope.RootFreeKernel (AdaptiveEnvelope.coverRate C (Cinf_nonneg_of_lt hC)) :=
  fun cl mode _ k v => can_for I C hC cl mode k v

/-- The race statement at the closest 40-digit rational above `C_∞`. -/
theorem race_bound_ms (I : Inputs) :
    ∃ order solve W, DFTProgram order solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.exp (((5747397821829407349129986177289644492824 : ℝ) /
            1412595721169261224777716812444570711015) *
              Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨C, hC, hCq⟩ := exists_between Multiscale.Numerics.Cinf_lt_msUpper
  obtain ⟨planner, solve, W, hprogram, hwork, _⟩ :=
    AdaptiveEnvelope.dft_of_root_free_walsh_margins (Cinf_nonneg_of_lt hC) (rootFreeKernel_ms C hC I)
  exact ⟨planner, solve, W, hprogram, hwork _ hCq⟩

end
end Multiscale.TopLevel


