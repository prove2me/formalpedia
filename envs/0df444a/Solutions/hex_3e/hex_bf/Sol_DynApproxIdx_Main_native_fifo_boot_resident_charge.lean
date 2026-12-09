-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_boot_resident_charge
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:00:15.542023+00:00
-- url     : https://prove2.me/submissions/42d3cdcf-e516-4f8f-9c3f-f90edff0069b

import Theorems.hex_8a.hex_ff.Thm_DynApproxIdx_Main_native_fifo_initial_snapshot_and_retirement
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
private theorem finiteCosts {w} (R : Program) (η : ℕ→BitVec w) (k s : ℕ) (τ : List Op)
    (allFin:∀i≤τ.length,opTime R η [k,s] (τ.map Op.words) i≠⊤) :
    ∃ B:ℕ,SourceJobTimes R η k s τ B B := by
  let f:=fun j=>(opTime R η [k,s] (τ.map Op.words) j).toNat
  let B:=(Finset.range (τ.length+1)).sup f
  have bound (j : ℕ) (hj:j≤τ.length) : LeReal (opTime R η [k,s] (τ.map Op.words) j) B := by
    refine ⟨f j,(ENat.natCast_toNat (allFin j hj)).symm,?_⟩
    exact_mod_cast (Finset.le_sup (f:=f) (Finset.mem_range.mpr (by omega : j<τ.length+1)))
  exact ⟨B,bound 0 (Nat.zero_le _),fun i o hit _=>bound (i+1) (List.getElem?_eq_some_iff.mp hit).1⟩
private theorem nonnegative {w} {R : Program} {η : ℕ→BitVec w} {k s : ℕ} {τ : List Op} {T:ℝ}
    (mem : SourceJobCells R η k s τ T) : 0≤T := by
  obtain ⟨m,_,bound⟩:=mem 0 (Nat.zero_le _) _ rfl 0 (by simp)
  exact (by positivity : 0≤(m:ℝ)).trans bound
private theorem bootPeak (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec) (jobs : StreamingJobRunSpec)
    (R : Program) (cap slice k w : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:8*widthReq k σ≤w)
    (F : ℕ) (S : ℝ) (times : SourceJobTimes R (laneWords 0 v) k (2^k) (snapshotScript k []) F F)
    (cells:SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) S) :
    let L:=program R cap slice;let init:=bankInit w [k]
    ∀a,(∀i<a,¬BankCompleted L (bankRun L ω init i)) → ((bankRun L ω init a).cells.support.card:ℝ)≤S+31 := by
  intro L init a safe
  obtain ⟨n,nd,_,_,peak⟩:=native_fifo_quantitative_boot linked scan source jobs R cap slice k σ last ω v paired width F F _ times (roundSpace cells)
  have le : a≤n := by by_contra! h; exact safe n h nd
  have h : ((bankRun L ω init a).cells.support.card:ℝ)≤(⌊S⌋₊:ℕ)+31 := by exact_mod_cast peak a le
  exact h.trans (add_le_add (Nat.floor_le (nonnegative cells)) le_rfl)
private theorem zeroRet (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec)
    (R : Program) (cap slice k w : ℕ) (σ : List Op) (last : ℕ) (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (width:8*widthReq k σ≤w) :
    retiredCells (program R cap slice) ω k σ 0=0 := by
  let L:=program R cap slice
  cases h:bankComplete L ω (bankInit w [k]) with
  | none=>change (bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take 0)).elim 0 _=0;simp [h,List.take_zero,bankStateFrom]
  | some d=>
    have h0:=native_fifo_initial_snapshot_and_retirement linked scan source R cap slice k σ last w ω v paired width d h
    obtain ⟨_,_,_,_,_,_,card,_,fixed,_⟩:=h0
    have retired:d.cpu.mem Reg.retired=BitVec.ofNat w 2:=fixed _ _ (by simp [SnapshotArenas.initialFixed,Reg.retired])
    have fit : 2<2^w := by
      have pos:1≤widthReq k σ := by
        unfold widthReq;by_contra! bad;have hp:=Nat.le_pow_clog (by decide : 1<2) (maxLen k σ+maxWord σ+3)
        rw [show Nat.clog 2 (maxLen k σ+maxWord σ+3)=0 by omega] at hp;simp at hp
      have power:=Nat.pow_le_pow_right (by decide:0<2) (by omega : 2≤w)
      omega
    change (bankStateFrom L ω (bankComplete L ω (bankInit w [k])) ((σ.map Op.words).take 0)).elim 0 _=0
    simp only [List.take_zero,h,bankStateFrom,Option.elim_some,retired,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit];exact card

theorem solution (c : ℝ) (e cap : ℕ) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (source : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) : ResidentChargeOn c e cap (fun j=>j=0) := by
  intro K d R hk limit
  refine ⟨31,32,8,by norm_num,by norm_num,?_⟩
  intro k hk1 σ valid w width j small zero copies a b s t bScale q r L ω v paired good m
  subst j
  have hist: a=⟨0,0,snapshotScript k [],0⟩:=script0 k σ
  have hib: b=⟨0,0,snapshotScript k [],1⟩:=by simp [b,backgroundScript,phaseStarts,copyScript,textAt]
  have ss:s=2^k:=by dsimp only [s];rw [hist];exact scale0 k σ
  have bs:bScale=2^k:=by change prefixSize k σ (liveScript k σ b.start).start=2^k;rw [hib];exact scale0 k σ
  have liveC:=copies.1
  have restriction:RestrictedSeq k s a.history:=(phase_history_bounds k hk1 σ a.history a.start a.pivot 0 liveC.schedule liveC.activeFrom liveC.activeUntil).1
  let W:=K*(2^k:ℕ)*scaleWork c e k (2^k)
  have rawC : SourceJobCells R (laneWords a.tag v) k s a.history (K*s*scaleWork c e k s) :=limit k hk1 s a.history restriction w liveC.width (laneWords a.tag v)
  have bounded : SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) W:=by simpa only [W,hist,ss] using rawC
  have finite:=good a.tag s a.history restriction liveC.width
  have f':∀i≤(snapshotScript k []).length,opTime R (laneWords 0 v) [k,2^k] ((snapshotScript k []).map Op.words) i≠⊤:=by simpa only [hist,ss] using finite
  obtain ⟨B,time⟩:=finiteCosts _ _ _ _ _ f'
  have nz:m=0:=by dsimp only [m];rw [hib];exact zeroRet linked scan source R cap (initialSteps K) k w σ 0 ω v paired width
  have sign:=nonnegative bounded
  have first:=bootPeak linked scan source jobs R cap (initialSteps K) k w σ 0 ω v paired width B W time bounded
  have scalePos:0≤((2^k:ℕ):ℝ):=by positivity
  refine ⟨?_,?_,?_⟩
  · intro i hi st hs n noEarlier
    obtain rfl:i=0:=by omega
    cases hs
    have used:=first n noEarlier
    change _≤32*(1+((2^k:ℕ):ℝ)+W)
    linarith
  · rw [nz,bs,Nat.cast_zero];change (0:ℝ)≤32*(1+((2^k:ℕ):ℝ)+W);linarith
  · intro S T memS memT st hs n noEarlier;cases hs
    have mem':SourceJobCells R (laneWords 0 v) k (2^k) (snapshotScript k []) S:=by simpa only [hist,ss] using memS
    have peak:=bootPeak linked scan source jobs R cap (initialSteps K) k w σ 0 ω v paired width B S time mem' n noEarlier
    have tpos:=nonnegative memT
    have nonneg : 0≤((m-sweptSlots m q r:ℕ):ℝ):=by positivity
    change _≤31*(1+((2^k:ℕ):ℝ))+S+T+((m-sweptSlots m q r:ℕ):ℝ)
    linarith
