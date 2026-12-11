-- Prove2me | solution 1 for DynApproxIdx.Main.native_fixed_scale_bridged_publication_plan
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:17:58.254958+00:00
-- url     : https://prove2.me/submissions/3374719b-7ae5-4033-b800-cd32980bd2c8

import Definitions.hex_73.hex_ac.Def_DynApproxIdx_Main_NativeBridgedPublishPlan
import Theorems.hex_72.hex_69.Thm_DynApproxIdx_Main_fixed_scale_query_arena_geometry
import Theorems.hex_15.hex_33.Thm_DynApproxIdx_Main_native_bind_separated_query_side_planes

open DynApproxIdx.Main DynApproxIdx.Main.NativeBridgedPublishPlan DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleQueryArena
open DynApproxIdx.Main.NativeBindBridgedQueryLayout (high buffers rawEnd)
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (turn)
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.OrderedNameTable (Table count)
open DynApproxIdx.Main.NativeReplacementTree (namedRows)
open DynApproxIdx.Main.FixedScaleController (rowAddress)
set_option maxHeartbeats 3200000

private theorem highReg (i : ℕ) (lo : 128 ≤ i) : i∉NativeInternedParsePass.registers := by
  simp [NativeInternedParsePass.registers,NativeNumericBatch.fillRegs,SignatureArena.internRegs,
    SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
  omega

theorem solution : NativeBridgedPublishPlan.Spec := by
  intro σ B U H N j depth lo journalAt mode width side xs t L s big volume jLive fFit radixFit depthFit slots inputFit
    rs ids a p b len idLen idRange topLo journalLo journalHi enough frameAt companionAt relayAt widthImage
  obtain ⟨pLayout,wLo,wHi,packetHi,journalSafe,cacheHi,arenaFit,jobsFit,rowFit,widthFit,ping,pong⟩:=
    fixed_scale_query_arena_geometry (cap σ) B U H N depth j (j/2) big volume (by omega) (by omega) fFit radixFit depthFit
  obtain ⟨hLo,hHi,packLo⟩:=native_bind_separated_query_side_planes.2.2 U H N j big volume (by omega)
  let V:=limit U H
  let f:=frame U H
  let q:=rawEnd U H mode-6*rs.length
  let drow:=rowAddress b.D b.row
  have vU : U ≤ V := by unfold V limit;omega
  have vLo : 256 ≤ V := by omega
  have nLe : N≤U := by
    have mul := Nat.mul_le_mul_right N (by omega : 1 ≤ 16*(H+1))
    simpa using mul.trans volume
  have trueA : a.limit=V ∧ a.jobs=70*V := ⟨rfl,rfl⟩
  have cFloor : 128 ≤ a.C := (arenaFit (turn mode)).2.1.trans ((arenaFit (turn mode)).2.2.1)
  have fVal : f=80*V := rfl
  have bb : b.widthBase=74*V := rfl
  have drowVal : drow=72*V+5*(j+1) := rfl
  have drowFit : drow+5≤74*V := by
    have rr : 72*V+5*(H+1)≤74*V := rowFit
    omega
  have htLo : FixedScaleQueryArena.top U H ≤ V := by unfold V limit FixedScaleQueryArena.top;omega
  have tFloor : 128 ≤ FixedScaleQueryArena.top U H := by unfold FixedScaleQueryArena.top;omega
  have mLen : 6*rs.length≤U := by omega
  have twoBands : (rawEnd U H mode=76*V+U ∧ b.nextSource=78*V ∧ b.nextLimit=78*V+U) ∨
      (rawEnd U H mode=78*V+U ∧ b.nextSource=76*V ∧ b.nextLimit=76*V+U) := by
    cases mode
    · exact .inl ⟨rfl,rfl,rfl⟩
    · exact .inr ⟨rfl,rfl,rfl⟩
  have places : 76*V ≤ q ∧ rawEnd U H mode ≤ f ∧ 76*V ≤ b.nextSource ∧ b.nextLimit ≤ f ∧
      q+6*rs.length=rawEnd U H mode ∧ b.nextSource+3*rs.length ≤ b.nextLimit ∧
      NativePatchRelay.sep q (6*rs.length) b.nextSource (3*rs.length) := by
    unfold q NativePatchRelay.sep
    rcases twoBands with ⟨e,g,h⟩|⟨e,g,h⟩ <;> omega
  have capEnd : lo+wordCharge (count t+xs.length)*xs.length ≤ V := by
    have h := enough (fun _=>false)
    change lo+wordCharge (count t+xs.length)*xs.length+_≤V at h
    omega
  have wTop : high U H N j+N ≤ 72*V := hHi
  have wl : 71*V ≤ high U H N j := by
    have old : 70*V+V ≤ high U H N j := hLo
    omega
  have placement : a.jobs+a.limit=71*V := by change 70*V+V=71*V;omega
  have wf : work U N j+N ≤ packets U N H := wHi
  have layoutP : TemporarySideJournal.Layout (cap σ) N (journal U H) p := pLayout
  have cacheCeil : p.persistentSide+N ≤ FixedScaleQueryArena.top U H ∧ p.persistentFlag+N ≤ FixedScaleQueryArena.top U H ∧
      p.querySide+N ≤ FixedScaleQueryArena.top U H ∧ p.queryFlag+N ≤ FixedScaleQueryArena.top U H := cacheHi
  have compEnd : a.C+32*V+32 ≤ a.jobs := (arenaFit (turn mode)).2.2.2.1
  have jFit : a.jobs+V+1 < cap σ := (arenaFit (turn mode)).2.2.2.2.1
  have floors : 128 ≤ p.persistentSide ∧ 128 ≤ p.persistentFlag ∧ 128 ≤ p.querySide ∧
      128 ≤ p.queryFlag ∧ 128 ≤ journalAt :=
    ⟨layoutP.floor,by have := layoutP.floor;have := layoutP.pside;omega,
      by have := layoutP.floor;have := layoutP.pside;have := layoutP.pflag;omega,
      by have := layoutP.floor;have := layoutP.pside;have := layoutP.pflag;have := layoutP.qside;omega,
      by have := layoutP.floor;have := layoutP.pside;have := layoutP.pflag;have := layoutP.qside;have := layoutP.qflag;omega⟩
  have workLow : work U N j+N ≤ lo := by
    have pe : packets U N H+3*N ≤ p.persistentSide := packetHi
    have h : p.persistentSide+N ≤ FixedScaleQueryArena.top U H := cacheHi.1
    omega
  have pcLow : packets U N H+3*ids.length ≤ lo := by
    have pe : packets U N H+3*N ≤ p.persistentSide := packetHi
    have h : p.persistentSide+N ≤ FixedScaleQueryArena.top U H := cacheHi.1
    omega
  have sources (i : ℕ) (part : (p.persistentSide ≤ i ∧ i < p.persistentSide+N) ∨
      (p.persistentFlag ≤ i ∧ i < p.persistentFlag+N) ∨ (p.querySide ≤ i ∧ i < p.querySide+N) ∨
      (p.queryFlag ≤ i ∧ i < p.queryFlag+N) ∨ (journalAt ≤ i ∧ i < journalAt+2*ids.length)) :
      128 ≤ i ∧ i < lo := by
    rcases cacheCeil with ⟨p1,p2,p3,p4⟩
    obtain ⟨f1,f2,f3,f4,jF⟩:=floors
    rcases part with h|h|h|h|h <;> omega
  have relayRoom : NativePatchRelay.Layout (cap σ) q b.nextSource b.widthBase (high U H N j) rs.length (L.length+xs.length) := by
    obtain ⟨qLo,lastLo,dstLo,dstHi,desc,dstEnd,apart⟩:=places
    refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,apart,?_,?_,?_,?_⟩
    · exact .inr (by omega)
    · exact .inr (by omega)
    · exact .inr (by omega)
    · exact .inr (by omega)
  have widthSafe (i : ℕ) (bound : i<L.length) : 128 ≤ b.widthBase+i ∧
      a.jobs+a.limit ≤ b.widthBase+i ∧ b.widthBase+i<q ∧
      high U H N j+N ≤ b.widthBase+i ∧ b.widthBase+i<f := by
    have qLo:=places.1
    omega
  have qBefore : q≤rawEnd U H mode := Nat.sub_le _ _
  refine ⟨?_,?_,by change 70*V≤74*V;omega,?_⟩
  · have cF := cacheHi
    have pF := pLayout
    refine ⟨⟨arenaFit _,tFloor.trans topLo,by omega⟩,
      ⟨?_,places.2.1,?_,?_⟩,⟨pcLow,workLow,journalHi.trans topLo,
        cacheHi.1.trans topLo,cacheHi.2.1.trans topLo,cacheHi.2.2.1.trans topLo,cacheHi.2.2.2.trans topLo⟩,?_⟩
    · change a.jobs+a.limit ≤ q;rw [placement];have := places.1;omega
    · rw [placement];exact wl
    · have := places.1;omega
    · exact floors
  · obtain ⟨qLo,lastLo,dstLo,dstHi,desc,dstEnd,apart⟩:=places
    refine ⟨rfl,⟨by omega,by omega,by omega,by omega,by omega,?_⟩,relayRoom,⟨frameAt,companionAt,relayAt⟩,
      ⟨by omega,by omega,by change a.jobs+a.limit ≤ drow;rw [placement];omega⟩,?_,?_,widthImage,?_,?_,?_⟩
    · omega
    · have separation : drow+5 ≤ min q b.nextSource ∧ drow+5 ≤ f ∧
          b.nextSource+3*rs.length ≤ f ∧ b.widthBase+L.length+xs.length ≤ f ∧
          (drow+5 ≤ b.widthBase ∨ b.widthBase+L.length+xs.length ≤ drow) ∧
          (drow+5 ≤ high U H N j ∨ high U H N j+L.length+xs.length ≤ drow) := by
        exact ⟨le_min (by omega) (by omega),by omega,dstEnd.trans dstHi,by omega,.inl (by omega),.inr (by omega)⟩
      exact separation
    · intro nextSide
      exact (enough nextSide).trans (le_min (by omega) (by omega))
    · intro i iFit nameWords nameFit
      obtain ⟨floor,space,inFront,hiGap,fBelow⟩:=widthSafe i iFit
      have allTop := capEnd
      change NativeRetainSeparatedQueryLayer.Protected lo nameWords q (rawEnd U H mode) f N
        (packets U N H) (high U H N j) journalAt a p ids.length (b.widthBase+i)
      refine ⟨floor,.inr (by omega),.inl inFront,.inr (by omega),.inr hiGap,.inr (by omega),
        .inr (by have a:=cacheCeil.2.2.1;omega),.inr (by have a:=cacheCeil.2.2.2;omega),.inl (by omega),.inr (by omega)⟩
    · have length : 6*rs.length ≤ rawEnd U H mode ∧ rs.length < cap σ := by omega
      exact length
    · intro _ i part
      have location : (128 ≤ i ∧ i < lo) ∨ i=f+16 := by
        rcases part with h|h|h|h|h|h
        · exact .inl (sources i (.inl h))
        · exact .inl (sources i (.inr (.inl h)))
        · exact .inl (sources i (.inr (.inr (.inl h))))
        · exact .inl (sources i (.inr (.inr (.inr (.inl h)))))
        · exact .inl (sources i (.inr (.inr (.inr (.inr h)))))
        · exact .inr h
      rcases location with ⟨floor,h⟩|rfl
      · exact ⟨by simp [NativeContinueSeparatedQueryFrame.regs];omega,by simp [NativePatchRelay.regs];omega,
          .inl (by omega),.inl (by omega),fun _ _=>by omega⟩
      · refine ⟨by simp [NativeContinueSeparatedQueryFrame.regs];omega,by simp [NativePatchRelay.regs];omega,
          .inr (by omega),.inr (by change b.nextSource+3*rs.length≤f+16;omega),?_⟩
        intro id mem
        have h := idRange id mem
        omega
  · intro trace logSites logSize i iFit names nFit nodes endFit
    obtain ⟨floor,space,inFront,hiGap,fBelow⟩:=widthSafe i iFit
    have front : b.widthBase+i<q := inFront
    have gone : b.widthBase+i∉trace.log := by
      intro h
      obtain ⟨id,bound,e|e⟩:=logSites _ h
      · have a:=cacheCeil.2.2.1;omega
      · have a:=cacheCeil.2.2.2;omega
    have off : ∀id∈ids,b.widthBase+i≠high U H N j+id := fun id mem=>by
      have h := idRange id mem
      omega
    refine ⟨⟨.inr floor,highReg _ floor,.inr (by omega),.inl front⟩,
      ⟨floor,.inr (by omega),fun id mem=>by have h:=idRange id mem;omega,
        .inr (by omega),gone,.inl (by omega),by omega⟩,
      ⟨.inr floor,by simp [NativeBridgeQuerySidePlane.regs];omega,off⟩,by omega,?_⟩
    obtain ⟨_,_,_,comp,_,_⟩:=arenaFit (turn mode)
    unfold MeasuredSpliceCompanion.base at comp
    simp [NativeCompiledParseEdit.changed,NativeMeasuredSplice.touched,NativeMeasuredSplice.registers,
      NativeReplacementTree.regs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs,
      MeasuredSpliceCompanion.base]
    omega
