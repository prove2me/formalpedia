-- Prove2me | solution 1 for DynApproxIdx.Main.fifo_banked_driver
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:14:26.020986+00:00
-- url     : https://prove2.me/submissions/77b2a070-5a81-4ea8-972a-b8e779bfc66f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_76.Thm_DynApproxIdx_Main_native_fifo_blocks_linked
import Theorems.hex_c4.hex_d3.Thm_DynApproxIdx_Main_native_fifo_intercoin_trace
import Theorems.hex_b4.hex_92.Thm_DynApproxIdx_Main_native_fifo_lane_refinement
import Theorems.hex_e4.hex_f1.Thm_DynApproxIdx_Main_native_fifo_instruction_count
import Theorems.hex_20.hex_08.Thm_DynApproxIdx_Main_native_fifo_resident_cells
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_82.hex_20.Thm_DynApproxIdx_Main_snapshot_merge_arrays_ram
import Theorems.hex_03.hex_20.Thm_DynApproxIdx_Main_snapshot_merge_record_ram
import Theorems.hex_70.hex_27.Thm_DynApproxIdx_Main_snapshot_tree_levels_ram
import Theorems.hex_a8.hex_52.Thm_DynApproxIdx_Main_frozen_snapshot_worker_before_service
import Theorems.hex_ff.hex_4d.Thm_DynApproxIdx_Main_materialize_phase_edit_log
import Theorems.hex_45.hex_b7.Thm_DynApproxIdx_Main_bank_streaming_replay_ingress
import Theorems.hex_5b.hex_fb.Thm_DynApproxIdx_Main_bank_phase_clock
import Theorems.hex_b3.hex_9f.Thm_DynBrooks_queue_bank_kernel
import Theorems.hex_ce.hex_d3.Thm_DynApproxIdx_Main_bank_retirement_round
import Theorems.hex_59.hex_5b.Thm_DynBrooks_chronological_lane_coupling

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

private theorem logBound (k : ℕ) (hk : 1 ≤ k) (σ : List Op) (j : ℕ) :
    1 ≤ logN k σ j ∧ (Nat.clog 2 (nAt k σ j):ℝ) ≤ 2*logN k σ j := by
  have floor : 2 ≤ 2^k :=
    calc 2=2^(1:ℕ):=by norm_num
         _ ≤ _:=Nat.pow_le_pow_right (by decide) hk
  have nn : 2 ≤ nAt k σ j := by cases j with | zero=>exact floor | succ j=>exact floor.trans (le_max_right _ _)
  have nR : (2:ℝ) ≤ nAt k σ j:=by exact_mod_cast nn
  have lo : 1 ≤ logN k σ j:=by
    unfold logN; simpa using Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ) < 2) nR
  have hC : Nat.clog 2 (nAt k σ j) ≤ Nat.log 2 (nAt k σ j)+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have cast : (Nat.clog 2 (nAt k σ j):ℝ) ≤ (Nat.log 2 (nAt k σ j):ℝ)+1:=by exact_mod_cast hC
  have floorLog : (Nat.log 2 (nAt k σ j):ℝ) ≤ logN k σ j:=by simpa [logN] using Real.natLog_le_logb (nAt k σ j) 2
  exact ⟨lo,by linarith⟩
private theorem timeScale (D C L I X : ℝ) (hd:0 ≤ D) (dc:3*D ≤ C) (hL:1 ≤ L) (hI:I ≤ 2*L) (xx:0 ≤ X) :
    D*(1+I+X) ≤ C*L*(1+X) := calc
  _ ≤ D*(3*L*(1+X)) := mul_le_mul_of_nonneg_left (by nlinarith only [hI,hL,xx,mul_nonneg (sub_nonneg.mpr hL) xx]) hd
  _ = (3*D)*L*(1+X) := by ring
  _ ≤ _ := by gcongr
private theorem spaceScale (D C X Y : ℝ) (dc:D ≤ C) (c1:1 ≤ C) (xx:0 ≤ X) (yy:0 ≤ Y) :
    D*X+Y ≤ C*(X+Y) := calc
  _ ≤ C*X+C*Y := add_le_add (mul_le_mul_of_nonneg_right dc xx) (le_mul_of_one_le_left yy c1)
  _ = _ := by ring

private theorem jobSpaceNonneg {R : Program} {w k s : ℕ} {η : ℕ → BitVec w} {τ : List Op}
    {I J S : ℝ} (h : ReplayJobBounds R η k s τ I J S) : 0 ≤ S := by
  obtain ⟨m,_,hm⟩ := h.2.2 0 (Nat.zero_le _) (initConfig w [k,s]) rfl 0 (by simp)
  exact (Nat.cast_nonneg _).trans hm


theorem solution (c₀ : ℝ) (e₀ cap : ℕ) (hc₀ : 1 < c₀)
    (hdata : DynBrooks.BankDataBlockSpec)
    (hflush : ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ → ∀ u ≤ σ.length,
      let q := phaseLength (prefixSize k σ u)
      replayQueues k σ u cap q = (copyScript k σ u (u+q) q,[])) :
    ∃ p : ℕ, ∀ (K : ℝ) (d : ℕ) (R : DynBrooks.Program), 0 < K →
    (∀ k : ℕ, 1 ≤ k → ∀ s τ, RestrictedSeq k s τ → ∀ v : ℕ,
      d * Nat.clog 2 (s + maxLen k τ + maxWord τ + 3) ≤ v →
      ∀ (η : ℕ → BitVec v) (i : ℕ), i ≤ τ.length → ∀ state,
      opStart R η [k,s] (τ.map Op.words) i = some state → ∀ a : ℕ,
      (a : ℕ∞) ≤ DynBrooks.time R η state →
      LeReal (usedCells (DynBrooks.run R η state a)) (K * s * scaleWork c₀ e₀ k s)) →
    ∃ (L : DynBrooks.BankProgram) (C H : ℝ) (cw : ℕ), L.direct ∧ 0 ≤ C ∧ 0 ≤ H ∧
      ∀ k : ℕ, 1 ≤ k → ∀ σ : List Op, ValidSeq σ →
      ∀ w : ℕ, cw * widthReq k σ ≤ w → ∀ j ≤ σ.length,
      let A := liveScript k σ j
      let B := backgroundScript k σ j
      let s := prefixSize k σ A.start
      let t := prefixSize k σ B.start
      let b := retiringScale k σ B.start
      let q := phaseLength t
      let round := j-1-B.start
      ScriptAdmissible k σ d w (j-1) A → ScriptAdmissible k σ d w (j-1) B →
      ∃ g : DynBrooks.CoinDemand w, DynBrooks.FreshDemand g ∧
        ∀ ω v, DynBrooks.DemandMatches g ω v →
          (∀ i κ pat out, j = i+1 → σ[i]? = some (.qry κ pat) →
            DynBrooks.bankOutput L ω [k] (σ.map Op.words) j = some out →
            opOutput R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length = some out) ∧
          (lanesFinish R k d w v →
            (∃ n, DynBrooks.demandAt g ω n = none) ∧
            DynBrooks.BankTrace L ω [k] (σ.map Op.words) j (fun i z =>
              (z : ℝ) ≤ H*(1+(nAt k σ i : ℝ)+K*(nAt k σ i : ℝ)*scaleWork c₀ e₀ k (nAt k σ i))) ∧
            ∃ m : ℕ, (m : ℝ) ≤ H*(1+b+K*b*scaleWork c₀ e₀ k b) ∧
            ∀ U V Q S T : ℝ, K ≤ U → K ≤ V → 0 ≤ Q →
              ReplayJobBounds R (laneWords A.tag v) k s A.history (K*s) U S →
              ReplayJobBounds R (laneWords B.tag v) k t B.history (K*t) V T →
              (∀ i κ pat, j = i+1 → σ[i]? = some (.qry κ pat) →
                LeReal (opTime R (laneWords A.tag v) [k,s] (A.history.map Op.words) A.history.length) (U+Q)) →
              DynBrooks.BankWithin L ω [k] (σ.map Op.words) j
                (C * logN k σ j ^ p * (1 + (if j=0 then (2:ℝ)^k else 1)*(U+V) + Q +
                  ((sweptSlots m q (round+1) - sweptSlots m q round : ℕ) : ℝ)))
                (C * (1 + (nAt k σ j : ℝ) + S + T + ((m-sweptSlots m q round : ℕ) : ℝ)))) := by
  have stepSpec: BankSourceStepSpec := (banked_source_instruction_step hdata).1
  have coroutine:=banked_source_coroutine stepSpec
  have jobs:=bank_streaming_source_job coroutine
  have linked:=native_fifo_blocks_linked coroutine jobs.1
  have arrays:=(snapshot_merge_arrays_ram snapshot_merge_record_ram).2
  have tree:=snapshot_tree_levels_ram arrays
  have frozen:=frozen_snapshot_worker_before_service tree.2 tree.1 (by
    intro T ops
    have result:=materialize_phase_edit_log T ops
    exact ⟨result.1,result.2.2.2.2⟩)
  have lanes:=native_fifo_lane_refinement c₀ e₀ cap hc₀ hflush linked native_fifo_intercoin_trace jobs.1
    bank_streaming_replay_ingress bank_phase_clock queue_bank_kernel frozen bank_retirement_round
  have metered:=native_fifo_instruction_count c₀ e₀ cap hc₀ hflush linked lanes jobs.2
    bank_phase_clock queue_bank_kernel frozen bank_retirement_round
  have occupied:=native_fifo_resident_cells c₀ e₀ cap hc₀ hflush linked lanes jobs.2 queue_bank_kernel frozen bank_retirement_round
  refine ⟨1,?_⟩
  intro K d R hK hlimit
  obtain ⟨wa,sem⟩:=lanes K d R hK hlimit
  obtain ⟨Ct,wt,hCt,ht⟩:=metered K d R hK hlimit
  obtain ⟨Cs,H,ws,hCs,hH,hspace⟩:=occupied K d R hK hlimit
  let L:=NativeFIFO.program R cap (initialSteps K)
  let C:=3*Ct+Cs+1
  have Ctime : 3*Ct ≤ C:=by dsimp [C]; linarith
  have Cspace : Cs ≤ C:=by dsimp [C]; linarith
  have Cpositive : 1 ≤ C:=by dsimp [C]; linarith
  refine ⟨L,C,H,wa+wt+ws,(linked R cap (initialSteps K)).1,by linarith,hH,?_⟩
  intro k hk σ hvalid w hwidth j hj
  dsimp only
  intro hA hB
  have width (v : ℕ) (hv:v ≤ wa+wt+ws) : v*widthReq k σ ≤ w :=
    (Nat.mul_le_mul_right _ hv).trans hwidth
  have ok:CurrentCopies k σ d w j:=⟨hA,hB⟩
  let ask:=oracle R cap (initialSteps K) k σ j w
  let start:=initialCursor w k
  let g:=pairedLaneDemand ask start
  have coupling:=chronological_lane_coupling ask start
  refine ⟨g,coupling.1,?_⟩
  intro ω v hmatch
  obtain ⟨answer,endOracle⟩:=sem k hk σ hvalid w (width wa (by omega)) j hj ok ω v hmatch
  refine ⟨answer,?_⟩
  intro finish
  obtain ⟨r,hstop⟩:=endOracle finish
  obtain ⟨allTicks,retiredBound,cells⟩:=hspace k hk σ hvalid w (width ws (by omega)) j hj ok ω v hmatch finish
  let B:=backgroundScript k σ j
  let m:=retiredCells L ω k σ B.start
  refine ⟨⟨r,((coupling.2 ω v hmatch).2 r).mpr hstop⟩,allTicks,m,retiredBound,?_⟩
  intro U V Q S T ku kv qpos liveJobs backJobs query
  obtain ⟨st,count,started,completed,first,budget⟩:=ht k hk σ hvalid w (width wt (by omega)) j hj ok ω v hmatch finish
    U V Q ku kv qpos ⟨liveJobs.1,liveJobs.2.1⟩ ⟨backJobs.1,backJobs.2.1⟩ query
  let q:=phaseLength (prefixSize k σ B.start)
  let r:=j-1-B.start
  let n:=nAt k σ j
  let mult:ℝ:=if j=0 then (2:ℝ)^k else 1
  let serve:ℕ:=sweptSlots m q (r+1)-sweptSlots m q r
  let left:ℕ:=m-sweptSlots m q r
  let X:=mult*(U+V)+Q+(serve:ℝ)
  let Y:=S+T+(left:ℝ)
  have mulNN : 0 ≤ mult:=by dsimp [mult]; split <;> positivity
  have Xnn : 0 ≤ X:=by
    have p:=mul_nonneg mulNN (add_nonneg (hK.le.trans ku) (hK.le.trans kv))
    exact add_nonneg (add_nonneg p qpos) (Nat.cast_nonneg _)
  have Ynn : 0 ≤ Y:=add_nonneg (add_nonneg (jobSpaceNonneg liveJobs) (jobSpaceNonneg backJobs)) (Nat.cast_nonneg _)
  have size := logBound k hk σ j
  refine ⟨st,count,started,completed,first,?_,?_⟩
  · have cv:=timeScale Ct C (logN k σ j) (Nat.clog 2 n : ℝ) X hCt Ctime size.1 size.2 Xnn
    change (count:ℝ) ≤ Ct*(1+(Nat.clog 2 n:ℝ)+mult*(U+V)+Q+(serve:ℝ)) at budget
    calc
      _ ≤ Ct*(1+(Nat.clog 2 n:ℝ)+mult*(U+V)+Q+(serve:ℝ)):=budget
      _ = Ct*(1+(Nat.clog 2 n:ℝ)+X):=by dsimp [X]; ring
      _ ≤ C*logN k σ j*(1+X):=cv
      _ = _:=by dsimp only [X,mult,serve,m,q,r,B,L]; rw [pow_one]; ring
  · intro a ha
    have occupiedNow:=cells S T liveJobs.2.2 backJobs.2.2 st started a (fun i hi=>first i (hi.trans_le ha))
    have cv:=spaceScale Cs C (1+(n:ℝ)) Y Cspace Cpositive (by positivity) Ynn
    change ((bankRun L ω st a).cells.support.card:ℝ) ≤ Cs*(1+(n:ℝ))+S+T+(left:ℝ) at occupiedNow
    calc
      _ ≤ Cs*(1+(n:ℝ))+S+T+(left:ℝ):=occupiedNow
      _ = Cs*(1+(n:ℝ))+Y:=by dsimp [Y]; ring
      _ ≤ C*((1+(n:ℝ))+Y):=cv
      _ = _:=by dsimp only [Y,left,m,q,r,B,n,L]; ring
