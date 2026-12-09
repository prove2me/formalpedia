-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_boot_instruction_charge
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:00:13.429788+00:00
-- url     : https://prove2.me/submissions/d2afc392-a4c0-4278-91d4-a5b1c5f674e3

import Theorems.hex_79.hex_b6.Thm_DynApproxIdx_Main_native_fifo_quantitative_boot
import Theorems.hex_5c.hex_7b.Thm_DynApproxIdx_Main_phase_history_bounds
import Definitions.hex_b1.hex_11.Def_DynApproxIdx_Main_PhaseOperationCharges
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000

private theorem scale0 (k : ℕ) (σ : List Op) : prefixSize k σ 0=2^k := by simp [prefixSize,textAt]
private theorem script0 (k : ℕ) (σ : List Op) : liveScript k σ 0=⟨0,0,snapshotScript k [],0⟩:=by simp [liveScript,phaseStarts,copyScript,textAt]
private theorem startCeil {R w η k s τ P V} (h : @SourceJobTimes R w η k s τ P V) :
    SourceJobTimes R η k s τ (⌈P⌉₊:ℕ) (⌈V⌉₊:ℕ) := by
  obtain ⟨⟨a,ha,pa⟩,ed⟩:=h
  refine ⟨⟨a,ha,pa.trans (Nat.le_ceil _)⟩,?_⟩
  intro i o eq keep;obtain ⟨b,hb,pb⟩:=ed i o eq keep;exact ⟨b,hb,pb.trans (Nat.le_ceil _)⟩
private theorem roundSpace {R w η k s τ W} (h : @SourceJobCells R w η k s τ W) : SourceJobCells R η k s τ (⌊W⌋₊:ℕ) := by
  intro j hj st start n hn;obtain ⟨m,hm,mb⟩:=h j hj st start n hn
  exact ⟨m,hm,by exact_mod_cast Nat.le_floor mb⟩
private theorem money (D A k s I E n : ℕ) (K U V Q f : ℝ) (positiveK:0<K) (u:K≤U) (v:K≤V) (hq:0≤Q) (hf:0≤f)
    (init:I=⌈K*s⌉₊) (edit:E=⌈U⌉₊) (cost:n≤D+A*((I+1)+2*s*(E+1))+5*k) :
    (n:ℝ)≤((D:ℝ)+5+A*(5+4/K))*(1+k+s*(U+V)+Q+f) := by
  have hn : (n:ℝ)≤D+A*((I+1)+2*(s:ℝ)*(E+1))+5*k := by exact_mod_cast cost
  have i : (I:ℝ) ≤ K*s+1:=by rw [init];exact (Nat.ceil_lt_add_one (by positivity)).le
  have e : (E:ℝ) ≤ U+1:=by rw [edit];exact (Nat.ceil_lt_add_one (by linarith)).le
  let B:=1+(k:ℝ)+(s:ℝ)*(U+V)+Q+f
  have su : 0≤(s:ℝ)*U := mul_nonneg (by positivity) (by linarith)
  have sv : 0≤(s:ℝ)*V := mul_nonneg (by positivity) (by linarith)
  have b1:1≤B:=by dsimp [B];nlinarith [show 0≤(k:ℝ) by positivity]
  have bk:(k:ℝ)≤B:=by dsimp [B];nlinarith
  have bu:(s:ℝ)*U≤B:=by dsimp [B];nlinarith [show 0≤(k:ℝ) by positivity]
  have sk:(s:ℝ)*K ≤ s*U:=mul_le_mul_of_nonneg_left u (by positivity)
  have sB:(s:ℝ)≤B/K:=(le_div_iff₀ positiveK).mpr (sk.trans bu)
  have eS:(s:ℝ)*(E:ℝ) ≤ s*(U+1):=mul_le_mul_of_nonneg_left e (by positivity)
  have inner : ((I:ℝ)+1)+2*(s:ℝ)*(E+1)≤(5+4/K)*B:=by
    rw [add_mul,div_mul_eq_mul_div];nlinarith [show B/K*4=4*B/K by ring]
  have core:=mul_le_mul_of_nonneg_left inner (show 0≤(A:ℝ) by positivity)
  have fixed:=mul_le_mul_of_nonneg_left b1 (show 0≤(D:ℝ) by positivity)
  change (n:ℝ)≤(_)*B
  nlinarith
theorem solution (c : ℝ) (e cap : ℕ) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (source : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) : InstructionChargeOn c e cap (fun j=>j=0) := by
  intro K d R hk limit
  let slice:=initialSteps K
  let loc:=address R cap slice
  let D:=(block R cap slice loc .start).length+416+R.length
  let A:=R.length+50
  let C:ℝ:=(D:ℝ)+5+A*(5+4/K)
  refine ⟨C,8,by dsimp [C];positivity,?_⟩
  intro k hk1 σ valid w width j small zero copies a b s t q r L ω v matchC good m U V Q hu hv hq liveTime bgTime queryTime
  subst j
  have hist: a=⟨0,0,snapshotScript k [],0⟩:=script0 k σ
  have ss:s=2^k:=by dsimp only [s];rw [hist];exact scale0 k σ
  have liveC:=copies.1
  have restriction:RestrictedSeq k s a.history:=(phase_history_bounds k hk1 σ a.history a.start a.pivot 0 liveC.schedule liveC.activeFrom liveC.activeUntil).1
  have cellBound:SourceJobCells R (laneWords a.tag v) k s a.history (K*s*scaleWork c e k s):=limit k hk1 s a.history restriction w liveC.width _
  let W:=K*(2^k:ℕ)*scaleWork c e k (2^k)
  have budget:SourceJobTimes R (laneWords 0 v) k (2^k) (snapshotScript k []) (K*(2^k:ℕ)) U := by simpa only [hist,ss] using liveTime
  have space:SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) W:=by simpa only [W,hist,ss] using cellBound
  obtain ⟨n,done,early,time,_⟩:=native_fifo_quantitative_boot linked scan source jobs R cap slice k σ 0 ω v matchC width _ _ _ (startCeil budget) (roundSpace space)
  refine ⟨bankInit w [k],n,rfl,done,early,?_⟩
  let f:ℕ:=sweptSlots m q (r+1)-sweptSlots m q r
  change (n:ℝ)≤C*(1+(Nat.clog 2 (2^k):ℝ)+(2:ℝ)^k*(U+V)+Q+f)
  rw [Nat.clog_pow 2 k (by decide : 1<2)]
  have price:=money D A k (2^k) _ _ n K U V Q f hk hu hv hq (by positivity) rfl rfl (by dsimp [D,A,loc];omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using price
