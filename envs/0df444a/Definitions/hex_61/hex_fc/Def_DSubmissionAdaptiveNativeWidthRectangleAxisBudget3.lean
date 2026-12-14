-- Prove2me | Definitions.hex_61.hex_fc.Def_DSubmissionAdaptiveNativeWidthRectangleAxisBudget3
-- name    : DSubmissionAdaptiveNativeWidthRectangleAxisBudget3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:26:35.448674+00:00
-- url     : https://prove2.me/theorems/61fcd098-ce5a-5919-82a1-0cf230aa1e42
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleAxisBudget
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6c.hex_5d.Def_DSubmissionAdaptiveNativeWidthRectangleDescent2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The normalized axis budget for the emitted plan table -/

namespace AdaptiveDFT.WidthRectangleAxisBudget
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Filter
open LinearMiddleWidthPlanRAM (m L b q W d f t B slots groups volume reserve)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthRectangleLedger (callbacks freeIncidences)
open PreparedRectangleInvoice (price)
open RectangleAxisEnvelope (incidence coverFactor weight)
noncomputable section

theorem alphabet_value__m98aeb7 (k : ℕ) : alpha k+2=q k := by
  have hq : 2≤q k := by
    by_contra! h
    have hm : 3 ≤ m k := le_max_left _ _
    have hcover : m k≤q k^(L k-L k/2) :=
      AdaptiveWalshRecurrence.linearAlphabet_covers (m k) (WidthRectangleCacheRAM.queries_pos k)
    have hw := (Nat.pow_le_pow_left (show q k≤1 by omega) (L k-L k/2)).trans_eq (one_pow _)
    omega
  exact Nat.sub_add_cancel hq

theorem free_bound__m98aeb7 (k : ℕ) : freeIncidences k≤W k*incidence (m k) := by
  have hq := WidthRectangleCacheRAM.alphabet k
  have hW := WidthRectangleCacheRAM.labels k
  have hb : colorBits k+1=b k := by
    have hp : (2:ℕ)^(colorBits k+1)=2^b k := hq.symm.trans (alphabet_value__m98aeb7 k)
    exact (Nat.pow_right_injective (by decide : 1<(2:ℕ))) hp
  have h := LinearFreeDescriptorsRAM.total_incidence (L k) (colorBits k)
  rw [←hq,hW,hb] at h
  have hread (u : ℕ) (hu : u<LinearFreeDescriptorsRAM.oddCount (L k)) :
      (FreePlanFragmentsRAM.atLayer (WidthRectangleCacheRAM.free k) u).len =
        (LinearFreeDescriptorsRAM.layer (L k) (colorBits k) (2*u+1)).len := by
    simp only [FreePlanFragmentsRAM.atLayer,WidthRectangleCacheRAM.free,FreePlanBankRAM.bank,Tape.look_tab,
      if_pos hu,Tape.len_tab,FreePlanBankRAM.rowCount]
  unfold freeIncidences
  change (∑ u ∈ range (LinearFreeDescriptorsRAM.oddCount (L k)),
    (FreePlanFragmentsRAM.atLayer (WidthRectangleCacheRAM.free k) u).len*2^((2*u+1)*colorBits k))≤_
  calc
    _ = ∑ u ∈ range (LinearFreeDescriptorsRAM.oddCount (L k)),
        (LinearFreeDescriptorsRAM.layer (L k) (colorBits k) (2*u+1)).len*2^((2*u+1)*colorBits k) :=
      sum_congr rfl fun u hu => by rw [hread u (mem_range.mp hu)]
    _ ≤ _ := h.trans_eq (by
      change (3:ℕ)^L k*(L k*b k+1)*W k=W k*(3^L k*(1+L k*b k))
      ring)

theorem charged_bound__m98aeb7 (k : ℕ) :
    ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k≤W k*2^L k := by
  have hq' := alphabet_value__m98aeb7 k
  have hW : q k^L k=W k := hq' ▸ WidthRectangleCacheRAM.labels k
  have hcover : m k≤q k^(L k-L k/2) :=
    AdaptiveWalshRecurrence.linearAlphabet_covers (m k) (WidthRectangleCacheRAM.queries_pos k)
  have hc : ChargedPlanFragmentsRAM.count (L k) (alpha k)=AdaptiveRectangleLedger.chargedKeyCount (q k) (L k) := by
    rw [←hq']
    rfl
  rw [hc]
  calc
    _ ≤ (2^L k*q k^(L k/2))*q k^(L k-L k/2) := Nat.mul_le_mul
      (AdaptiveRectangleLedger.chargedKeyCount_le _ _ (Nat.two_pow_pos _)) hcover
    _ = _ := by
      rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (Nat.div_le_self ..),hW,Nat.mul_comm]

theorem grade_budget__m98aeb7 (k : ℕ) :
    (2:ℝ)^(2*t k)≤4*Real.sqrt (m k)*B k := by
  let T := t k
  let M := m k
  have he := LinearMiddleWidthPlanRAM.twice_t k
  have hM : 3≤M := le_max_left _ _
  have hT : 0<T := by dsimp only [T,M] at *; omega
  have hTM : T≤M := by dsimp only [T,M] at *; omega
  have hc := MiddleLayer.paddedRows_le T hT
  have hp : (MiddleLayer.paddedRows T:ℝ)+2=(4:ℝ)^T+Nat.centralBinom T := by
    exact_mod_cast MiddleLayer.paddedRows_eq T
  have h1 : 1≤Real.sqrt T :=
    (Real.sqrt_le_sqrt (show (1:ℝ)≤T by exact_mod_cast hT)).trans_eq' Real.sqrt_one
  have h2 : Real.sqrt T≤Real.sqrt M := Real.sqrt_le_sqrt (by exact_mod_cast hTM)
  have hB : (1:ℝ)≤Nat.centralBinom T := by exact_mod_cast Nat.centralBinom_pos T
  have hTB := mul_le_mul h1 hB (by norm_num : (0:ℝ)≤1) (Real.sqrt_nonneg _)
  have hC := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) (Nat.centralBinom T))
  change (2:ℝ)^(2*T)≤4*Real.sqrt M*B k
  rw [show B k=Nat.centralBinom T from LinearMiddleWidthPlanRAM.middle_size k,pow_mul]
  norm_num
  nlinarith only [hp,hc,hTB,hC]

theorem cells__m98aeb7 (k : ℕ) (hf : 0 < f k) :
    price (fun u => 2^u) (callbacks k)≤
      groups k * FlatMiddleSchedulerRAM.chunks (B k) (slots k) *
        (W k*2^(2*t k)*coverFactor (m k)*volume k) := by
  have hL : 0 < L k := (by decide : 0 < 2).trans_le (le_max_left _ _)
  have ht : 0 < t k := by have := LinearMiddleWidthPlanRAM.twice_t k; omega
  have hc :
      ChargedPlanFragmentsRAM.count (L k) (alpha k)*m k*2^(2*t k-1)≤W k*2^(2*t k)*2^(L k-1) := by
    calc
      _ ≤ W k*2^L k*2^(2*t k-1) := Nat.mul_le_mul_right _ (charged_bound__m98aeb7 k)
      _ = _ := by
        conv_lhs => rw [show L k=L k-1+1 by omega,pow_succ]
        conv_rhs => rw [show 2*t k=2*t k-1+1 by omega,pow_succ]
        ring
  have hF : (2*freeIncidences k)*(2^(2*t k)-1)≤W k*2^(2*t k)*(2*incidence (m k)) := by
    calc
      _ ≤ (2*(W k*incidence (m k)))*2^(2*t k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (free_bound__m98aeb7 k)) (Nat.sub_le ..)
      _ = _ := by ring
  rw [WidthRectangleLedger.callback_volume k hf]
  apply Nat.mul_le_mul_left
  exact (Nat.mul_le_mul_right _ (Nat.add_le_add hc hF)).trans_eq (by
    change _=W k*2^(2*t k)*(2^(L k-1)+2*incidence (m k))*volume k
    ring)

theorem real_cells__m98aeb7 (k : ℕ) (hf : 0 < f k) :
    (∑ i ∈ range (callbacks k).length,(2:ℝ)^((callbacks k).getD i 0))≤
      (2:ℝ)^k * ((8*(coverFactor (m k):ℝ))*Real.sqrt (m k)) := by
  let J := FlatMiddleSchedulerRAM.chunks (B k) (slots k)
  let F := (coverFactor (m k):ℝ)
  have hB : 0 < B k := by rw [LinearMiddleWidthPlanRAM.middle_size]; exact Nat.centralBinom_pos _
  have hp : J*B k≤2*slots k :=
    (Nat.mul_le_mul_right _ (FlatMiddleSchedulerRAM.chunks_le_two hB (LinearMiddleWidthPlanRAM.slots_fit k).2)).trans
      (Nat.mul_le_mul_left _ (LinearMiddleWidthPlanRAM.slots_fit k).1)
  have halloc : (2:ℝ)^k=groups k*W k*slots k*volume k := by
    have h := (LinearMiddleWidthPlanRAM.scheduled_split k hf).1
    rw [FlatMiddleSchedulerRAM.capacity,←Nat.mul_assoc,←Nat.mul_assoc] at h
    exact_mod_cast h
  have hh := cells__m98aeb7 k hf
  unfold price at hh
  rw [PreparedRectangleInvoice.price_indexed] at hh
  have hreal : ((∑ i ∈ range (callbacks k).length,(2:ℕ)^((callbacks k).getD i 0):ℕ):ℝ)≤
      ((groups k * J * (W k*2^(2*t k)*coverFactor (m k)*volume k):ℕ):ℝ) := Nat.cast_le.mpr hh
  push_cast at hreal
  calc
    _ ≤ (groups k:ℝ)*J*(W k*(2:ℝ)^(2*t k)*F*volume k) := hreal
    _ ≤ (groups k:ℝ)*J*(W k*(4*Real.sqrt (m k)*B k)*F*volume k) := by
      gcongr
      exact grade_budget__m98aeb7 k
    _ = (groups k:ℝ)*W k*volume k*((J:ℝ)*B k)*(4*F*Real.sqrt (m k)) := by ring
    _ ≤ (groups k:ℝ)*W k*volume k*(2*slots k)*(4*F*Real.sqrt (m k)) := by
      have hp' : (J:ℝ)*B k≤2*slots k := by exact_mod_cast hp
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' (by positivity)) (by positivity)
    _ = _ := by rw [halloc]; ring

/-- Normalize the actual callback list, with a common cutoff for active
widths, descent and the pinned exponential bound. -/
theorem eventually_weight :
    ∀ᶠ k : ℕ in atTop, (∑ i ∈ range (callbacks k).length, weight k ((callbacks k).getD i 0)) ≤
      AdaptiveWalshRecurrence.squareRootEnvelope (39/32) k := by
  filter_upwards [RectangleAxisEnvelope.covering_axis_envelope,eventually_ge_atTop 10800] with k hk hs
  have hf : 0 < f k := (LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hs) |>.2
  have hd : 0 < d k := by rw [WidthRectangleCacheRAM.dim]; omega
  have hwidth (i : ℕ) (hi : i ∈ range (callbacks k).length) : (callbacks k).getD i 0≤2*d k*f k := by
    rw [Nat.mul_comm]
    apply WidthRectangleDescent.width_bound
    have hb := mem_range.mp hi
    rw [List.getD_eq_getElem _ _ hb]
    exact List.getElem_mem hb
  exact (LinearBundleLedger.bundled_axis_sum_le (fun i => (callbacks k).getD i 0) hf hd
    (RectangleAxisEnvelope.policy_pack k (reserve k)) hwidth (by positivity) (real_cells__m98aeb7 k hf)).trans (by
      simpa only [m,d] using hk)

open AdaptiveRootFreeDriver (Ledger Margins scale entryToll)
open AdaptiveWalshRecurrence (logWidth squareRootEnvelope)

/-- A finite cutoff witnessing descent of the actual callback list. The
small-width branch uses the existing direct butterfly program. -/
def cutoff : ℕ := (eventually_atTop.1 WidthRectangleDescent.eventually_contract).choose

def widths (k : ℕ) : List ℕ := if cutoff≤k then callbacks k else []

theorem descends (k u : ℕ) (hu : u ∈ widths k) : u < k := by
  by_cases h : cutoff≤k
  · rw [widths,if_pos h] at hu
    exact ((eventually_atTop.1 WidthRectangleDescent.eventually_contract).choose_spec k h u hu).1
  · rw [widths,if_neg h] at hu
    exact (List.not_mem_nil hu).elim

def ledger (ordinary : ℕ → ℕ) : Ledger :=
  PreparedRectangleInvoice.driverLedger ordinary widths descends

theorem charge (ordinary p : ℕ → ℕ) (k : ℕ) (hk : cutoff≤k) :
    (ledger ordinary).charge p k=ordinary k+price p (callbacks k) := by
  unfold ledger
  rw [PreparedRectangleInvoice.driver_charge,widths,if_pos hk]

theorem recursive_margins (ordinary : ℕ → ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (∀ i < (ledger ordinary).count k, logWidth ((ledger ordinary).width k i)≤(67/100)*logWidth k) ∧
      (∑ i ∈ range ((ledger ordinary).count k), (ledger ordinary).weight k i) ≤ squareRootEnvelope (39/32) k := by
  filter_upwards [eventually_weight,eventually_ge_atTop cutoff] with k hw hk
  have hcut := (eventually_atTop.1 WidthRectangleDescent.eventually_contract).choose_spec k hk
  constructor
  · intro i hi
    simp only [ledger,PreparedRectangleInvoice.driverLedger,widths,if_pos hk] at hi ⊢
    rw [List.getD_eq_getElem _ _ hi]
    exact (hcut _ (List.getElem_mem hi)).2
  · simpa only [Ledger.weight,scale,ledger,PreparedRectangleInvoice.driverLedger,widths,if_pos hk,
      Nat.cast_pow,Nat.cast_ofNat,weight] using hw

/-- The remaining asymptotic input to the driver ledger is the ordinary
RAM bill, with the dispatch and entry toll included. -/
theorem margins (ordinary : ℕ → ℕ) (K : ℕ)
    (hwork : ∀ᶠ k : ℕ in atTop, ((ordinary k+6+entryToll k:ℕ):ℝ)≤
      scale k*squareRootEnvelope (5/8) k) : Margins ((ledger ordinary).withCutoff K) := by
  apply AdaptiveRootFreeDriver.cutoff_margins
  filter_upwards [hwork,recursive_margins ordinary] with k hwork' hr
  exact ⟨hwork',hr⟩

end
end AdaptiveDFT.WidthRectangleAxisBudget


