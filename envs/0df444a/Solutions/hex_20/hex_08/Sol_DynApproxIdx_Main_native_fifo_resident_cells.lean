-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_resident_cells
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:05:03.228711+00:00
-- url     : https://prove2.me/submissions/226af574-cb01-4c1e-b8f1-f28075d7e3b7

import Theorems.hex_fe.hex_11.Thm_DynApproxIdx_Main_native_fifo_regular_operation_bounds
import Theorems.hex_c4.hex_d3.Thm_DynApproxIdx_Main_native_fifo_intercoin_trace
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_3e.hex_bf.Thm_DynApproxIdx_Main_native_fifo_boot_resident_charge
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
private theorem chooseCase {P Q : Prop} (j : ℕ) (zero : j=0 → P) (regular : 0<j → Q) : P ∨ Q := by
  by_cases z:j=0
  · exact Or.inl (zero z)
  · exact Or.inr (regular (by omega))
private theorem nPositive (k : ℕ) (σ : List Op) (i : ℕ) : 1≤nAt k σ i := by
  cases i with
  | zero=>exact Nat.one_le_pow _ _ (by decide)
  | succ i=>exact (Nat.one_le_pow _ _ (by decide)).trans (le_max_right _ _)
private theorem workPositive (c : ℝ) (hc:1<c) (e k s : ℕ) (hs:1 ≤ s) : 0 ≤ scaleWork c e k s := by
  have pos:0≤Real.logb 2 s:=Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
  unfold scaleWork;positivity
theorem solution (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap)
    (linked : LinkedProgramSpec) (refines : LaneRefinement c e cap) (jobs : StreamingJobRunSpec)
    (queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) : ResidentCharge c e cap := by
  have source:StreamingJobStepSpec:=(bank_streaming_source_job (banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1)).1
  have init:=native_fifo_boot_resident_charge c e cap linked native_fifo_intercoin_trace source jobs
  have remainder:=(native_fifo_regular_operation_bounds c e cap hc flush linked refines jobs queue frozen sweep).2
  intro K d R hk limit
  obtain ⟨D0,H0,w0,d0,g0,h0⟩:=init K d R hk limit
  obtain ⟨D1,H1,w1,d1,g1,h1⟩:=remainder K d R hk limit
  refine ⟨max D0 D1,max H0 H1,max w0 w1,d0.trans (le_max_left _ _),g0.trans (le_max_left _ _),?_⟩
  intro k hk1 σ valid w fit j hj current a b s t scale q r L ω v paired finish m
  have w0fit: w0*widthReq k σ≤w:=(Nat.mul_le_mul_right _ (le_max_left _ _)).trans fit
  have w1fit: w1*widthReq k σ≤w:=(Nat.mul_le_mul_right _ (le_max_right _ _)).trans fit
  have p:=chooseCase j (fun z=>h0 k hk1 σ valid w w0fit j hj z current ω v paired finish) (fun z=>h1 k hk1 σ valid w w1fit j hj z current ω v paired finish)
  have allPos (x : ℕ) (hx:1≤x) : 0≤1+(x:ℝ)+K*x*scaleWork c e k x := by have h:=workPositive c hc e k x hx;positivity
  have scalePos:1 ≤ scale:=(Nat.one_le_pow k 2 (by decide)).trans (le_max_right _ _)
  have monotone (D H : ℝ) (dh:D ≤ max D0 D1) (hh:H ≤ max H0 H1)
    (tr : BankTrace L ω [k] (σ.map Op.words) j (fun i z=>(z:ℝ)≤H*(1+(nAt k σ i:ℝ)+K*(nAt k σ i:ℝ)*scaleWork c e k (nAt k σ i))))
    (ret:(m:ℝ)≤H*(1+scale+K*scale*scaleWork c e k scale))
    (endBound:∀ S T:ℝ,SourceJobCells R (laneWords a.tag v) k s a.history S → SourceJobCells R (laneWords b.tag v) k t b.history T → ∀st,
      bankStart L ω [k] (σ.map Op.words) j=some st → ∀l,(∀u<l,¬BankCompleted L (bankRun L ω st u)) →
      ((bankRun L ω st l).cells.support.card:ℝ)≤D*(1+(nAt k σ j:ℝ))+S+T+((m-sweptSlots m q r:ℕ):ℝ)) :
    BankTrace L ω [k] (σ.map Op.words) j (fun i z=>(z:ℝ) ≤ max H0 H1*(1+(nAt k σ i:ℝ)+K*(nAt k σ i:ℝ)*scaleWork c e k (nAt k σ i))) ∧ (m:ℝ) ≤ max H0 H1*(1+scale+K*scale*scaleWork c e k scale) ∧ ∀ S T:ℝ,SourceJobCells R (laneWords a.tag v) k s a.history S → SourceJobCells R (laneWords b.tag v) k t b.history T → ∀st,
      bankStart L ω [k] (σ.map Op.words) j=some st → ∀l,(∀u<l,¬BankCompleted L (bankRun L ω st u)) →
      ((bankRun L ω st l).cells.support.card:ℝ) ≤ max D0 D1*(1+(nAt k σ j:ℝ))+S+T+((m-sweptSlots m q r:ℕ):ℝ) := by
    refine And.intro ?_ (And.intro (ret.trans (mul_le_mul_of_nonneg_right hh (allPos scale scalePos))) ?_)
    · exact (show BankTrace L ω [k] (σ.map Op.words) j (fun i z=>(z:ℝ) ≤ max H0 H1*(1+(nAt k σ i:ℝ)+K*(nAt k σ i:ℝ)*scaleWork c e k (nAt k σ i))) from
        fun i hi st hs l stop=>(tr i hi st hs l stop).trans (mul_le_mul_of_nonneg_right hh (allPos _ (nPositive k σ i))))
    · exact (show ∀ S T:ℝ,SourceJobCells R (laneWords a.tag v) k s a.history S → SourceJobCells R (laneWords b.tag v) k t b.history T → ∀ st,
        bankStart L ω [k] (σ.map Op.words) j=some st → ∀l,(∀u<l,¬BankCompleted L (bankRun L ω st u)) →
        ((bankRun L ω st l).cells.support.card:ℝ) ≤ max D0 D1*(1+(nAt k σ j:ℝ))+S+T+((m-sweptSlots m q r:ℕ):ℝ) from
        fun S T s0 t0 st hs l stop=>(endBound S T s0 t0 st hs l stop).trans (by have p:=mul_le_mul_of_nonneg_right dh (show 0≤1+(nAt k σ j:ℝ) by positivity);linarith))
  rcases p with ⟨tr,ret,final⟩|⟨tr,ret,final⟩
  · exact monotone D0 H0 (le_max_left _ _) (le_max_left _ _) tr ret final
  · exact monotone D1 H1 (le_max_right _ _) (le_max_right _ _) tr ret final
