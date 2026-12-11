-- Prove2me | solution 1 for DynApproxIdx.Main.native_retain_scoped_query_layer_words
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T07:57:34.088799+00:00
-- url     : https://prove2.me/submissions/5c1c71ae-b7d0-4fea-8fad-459dca834d2d

import Definitions.hex_f7.hex_9d.Def_DynApproxIdx_Main_NativeRetainScopedQueryLayer
import Theorems.hex_6d.hex_24.Thm_DynApproxIdx_Main_native_run_scoped_query_layer
import Theorems.hex_17.hex_dc.Thm_DynApproxIdx_Main_native_compose_query_side_visits

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRetainScopedQueryLayer DynApproxIdx.Main.NativeRetainFramedQueryLayer
open DynApproxIdx.Main.NativeRunFramedQueryLayer (InternKept BridgeKept sample)
open DynApproxIdx.Main.NativeMaterializeLayerSide (Unchanged updates)
open DynApproxIdx.Main.NativeInternedParsePass (After)
open DynApproxIdx.Main.NativeNumericBatch (named wordCharge)
open DynApproxIdx.Main.NativeReplacementTree (namedRows)
open DynApproxIdx.Main.NativeNumericFormation (items wordsAt)
open DynApproxIdx.Main.NumericParsePass (pack Item)
open DynApproxIdx.Main.OrderedNameTable (Table count)
open DynApproxIdx.Main.SignatureArena (observe)
open DynApproxIdx.Main.NativeLazyParseSide (cached cell)
set_option maxHeartbeats 3200000

private theorem keptRegister (j : ℕ) (lo : 128 ≤ j) : j∉NativeInternedParsePass.registers := by
  simp [NativeInternedParsePass.registers,NativeNumericBatch.fillRegs,SignatureArena.internRegs,
    SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
  omega
private theorem recordLength (width : ℕ→ℕ) (t : Table) (rs : List Item) :
    (named width t rs).length=6*rs.length := by
  have filledLen (x : Item) (id : ℕ) : (NativeNumericBatch.filled width x id).length=6 := by
    cases x with
    | keep id => rfl
    | make key => cases key <;> rfl
  induction rs generalizing t with
  | nil=>rfl
  | cons h rs ih=>
    simp only [named,List.length_append,filledLen,List.length_cons,ih]
    omega
private theorem registerIds (t : Table) (rs : List Item) :
    (namedRows t rs).map Prod.snd=(pack t rs).1 := by
  induction rs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]
private theorem copyCell {w : ℕ} {a f : ℕ} {m n : ℕ→BitVec w} (v : Option Bool)
    (side : n a=m a) (flag : n f=m f) (h : cell m a f v) : cell n a f v := by
  cases v <;> simpa [cell,side,flag] using h

theorem solution : NativeRetainScopedQueryLayer.Spec := by
  intro σ w top src last f N base cursor low high journal mode a width side L ss S xs t old p perm temp c P η pc
    ready rs ids bands bounds allCap entry placed trace nextSide tree
  obtain ⟨cost,names,nodes,u,g,v,done,L',rate,nameCap,nodeCap,oldKept,ext,len,model,spelled,spans,outAt,measured,frameAt,dict,
    coins,after,coinU,_origin,sampleResult,bits,keepU,keepV,keepD,inD,outD,early,peak⟩:=
    native_run_scoped_query_layer.1 σ w top src last f N base cursor low high journal mode a
      width side L ss S xs t old p perm temp c P η pc ready entry placed
  let d:=run P η c cost
  let q:=last-6*rs.length
  have from61 : (u.mem 61).toNat=q := by
    have eq:=after.2.2.1
    change (u.mem 61).toNat+6*rs.length=last at eq
    unfold q;omega
  have capEnd : top+names+nodes≤a.limit := (Nat.add_le_add (Nat.add_le_add_left nameCap _) nodeCap).trans (allCap nextSide)
  obtain ⟨arena,topLo,topFit⟩:=bands.arena
  obtain ⟨qLo,lastLo,hLo,hHi⟩:=bands.upper
  change a.jobs+a.limit ≤ q at qLo
  change high+N ≤ q at hHi
  have qBefore : q ≤ last := Nat.sub_le _ _
  obtain ⟨cLo,lLo,jLo,pLo,pfLo,tLo,tfLo⟩:=bands.lower
  obtain ⟨pFloor,pfFloor,tFloor,tfFloor,jFloor⟩:=bands.floor
  have buildKept (i : ℕ) (lo : 128 ≤ i) (apart : i < top ∨ a.jobs+a.limit ≤ i) :
      ¬NativeCompiledParseEdit.changed a (top+names) (top+names+nodes) i := by
    obtain ⟨_,_,compLo,compHi,_,_⟩:=arena
    simp [NativeCompiledParseEdit.changed,NativeMeasuredSplice.touched,NativeMeasuredSplice.registers,
      NativeReplacementTree.regs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs,
      MeasuredSpliceCompanion.base] at compHi ⊢
    omega
  have onlyCopy (i : ℕ) (lo : 128 ≤ i) (sep : ∀j∈ids,i≠high+j) : v.mem i=g.mem i :=
    keepV _ ⟨.inr lo,by simp [NativeBridgeQuerySidePlane.regs];omega,sep⟩
  unfold NativeMaterializeLayerSide.SampleImage at sampleResult
  rw [coinU] at sampleResult
  obtain ⟨coinG,frameG,cacheP,cacheQ,_,jAt,logAt,_,_,_,keepG⟩:=sampleResult
  have logFacts : trace.log.length ≤ 2*ids.length ∧ ∀i∈trace.log,∃j<N,i=p.querySide+j ∨ i=p.queryFlag+j := by
    cases m : mode with
    | runs =>
      have facts:=native_compose_query_side_visits w p perm temp η c.coinPos ids
      simp only [trace,updates,m,sample,if_true]
      exact ⟨facts.2.2.2.1,fun i hi=>by
        obtain ⟨j,hj,h⟩:=facts.2.2.2.2 i hi
        exact ⟨j,bounds _ hj,h⟩⟩
    | pairs => simp [trace,updates,m,sample]
  have logBound : journal+trace.log.length≤top :=
    Nat.le_trans (Nat.add_le_add_left logFacts.1 _) jLo
  have aboveSample (i : ℕ) (place : top ≤ i) (apart : i < f+6 ∨ f+10 ≤ i) (off : i≠f+16) :
      g.mem i=u.mem i := by
    have proof : Unchanged f cursor low journal ids trace i := by
      refine ⟨topLo.trans place,.inr (cLo.trans place),?_,.inr (logBound.trans place),?_,apart,off⟩
      · intro j h
        have := bounds j h
        omega
      · intro touched
        obtain ⟨j,small,y|y⟩:=logFacts.2 i touched <;> omega
    exact keepG _ proof
  have cacheKept (b : ℕ) (lo : 128 ≤ b) (hi : b+N ≤ top) (i : ℕ) (bound : i<N) : d.mem (b+i)=g.mem (b+i) := by
    have floor := arena.2.1
    refine (keepD _ (by omega) (by omega) (buildKept _ (by omega) (.inl (by omega)))).trans (onlyCopy _ (by omega) ?_)
    intro j hj
    omega
  have control (i : ℕ) (atField : f+17 ≤ i ∨ f ≤ i ∧ i < f+4) : d.mem i=c.mem i := by
    have min := arena.2.1
    have lowI : 128 ≤ i := by omega
    have bridgeKeep : v.mem i=g.mem i := onlyCopy _ lowI (fun j hj=>by have := bounds j hj;omega)
    have sampleKeep : g.mem i=u.mem i := aboveSample _ (by omega) (by omega) (by omega)
    have internKeep : u.mem i=c.mem i := keepU _ ⟨.inr lowI,keptRegister _ lowI,.inr (by omega),.inr (by omega)⟩
    exact (keepD _ lowI (by omega) (buildKept _ lowI (.inr (by omega)))).trans (bridgeKeep.trans (sampleKeep.trans internKeep))
  refine ⟨cost,names,nodes,done,L',rate,nameCap,nodeCap,oldKept,ext,len,model,spelled,spans,outAt,measured,frameAt,dict,coins,
    ?_,?_,?_,?_,?_,?_,fun i h=>control _ (.inr (by omega)),fun j h=>control _ (.inl h),?_,inD,outD,early,peak⟩
  · intro i hi
    exact copyCell (perm i) (cacheKept _ pFloor pLo _ hi) (cacheKept _ pfFloor pfLo _ hi) (cacheP i hi)
  · intro i hi
    exact copyCell (trace.cache i) (cacheKept _ tFloor tLo _ hi) (cacheKept _ tfFloor tfLo _ hi) (cacheQ i hi)
  · have fFit : 128 ≤ f := by have := arena.2.1;omega
    have safe : ∀j∈ids,f+16≠high+j := fun j hj=>by have := bounds j hj;omega
    exact (congrArg BitVec.toNat ((keepD _ (by omega) (by omega) (buildKept _ (by omega) (.inr (by omega)))).trans
      (onlyCopy _ (by omega) safe))).trans jAt
  · intro i h
    have bound : i<2*ids.length := h.trans_le logFacts.1
    have floor := arena.2.1
    have safe : ∀j∈ids,journal+i≠high+j := fun j hj=>by omega
    have same := (keepD _ (by omega) (by omega) (buildKept _ (by omega) (.inl (by omega)))).trans (onlyCopy _ (by omega) safe)
    exact (congrArg BitVec.toNat same).trans (logAt i h)
  · intro i hi
    have h : i<6*rs.length := by rwa [recordLength] at hi
    have min := arena.2.1
    have lo : 128 ≤ q+i := by omega
    have safe : ∀j∈ids,q+i≠high+j := fun j hj=>by have := bounds j hj;omega
    have same := (keepD (q+i) lo (by omega) (buildKept _ lo (.inr (by omega)))).trans
      ((onlyCopy _ lo safe).trans (aboveSample _ (by omega) (.inl (by omega)) (by omega)))
    have data := after.2.2.2.2 i hi
    change (u.mem ((u.mem 61).toNat+i)).toNat=(named width t rs)[i]! at data
    rw [from61] at data
    exact (congrArg BitVec.toNat same).trans data
  · intro r hr
    have haveID : r.2∈ids := by change r.2∈(pack t rs).1;rw [←registerIds];exact List.mem_map_of_mem hr
    have idBound := bounds _ haveID
    have min := arena.2.1
    have same := keepD (high+r.2) (by omega) (by omega) (buildKept _ (by omega) (.inr (by omega)))
    exact (congrArg BitVec.toNat same).trans (bits r hr)
  · intro i safe
    obtain ⟨orig,visit,bridge,off,area⟩:=safe
    have last := keepU i
    rw [from61] at last
    exact (keepD i visit.1 off area).trans ((keepV i bridge).trans ((keepG i visit).trans (last orig)))
