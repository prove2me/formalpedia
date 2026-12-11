-- Prove2me | solution 1 for DynApproxIdx.Main.native_walk_mature_dyadic_cover_row
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T00:29:40.614753+00:00
-- url     : https://prove2.me/submissions/3351c1fa-a57f-4491-80ef-18a566bb3f92

import Definitions.hex_4c.hex_52.Def_DynApproxIdx_Main_NativeWalkDyadicCoverRow
import Theorems.hex_b4.hex_29.Thm_DynApproxIdx_Main_native_compute_dyadic_level_clock

open DynApproxIdx.Main DynApproxIdx.Main.NativeWalkDyadicCoverRow DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeDyadicLevelClock (born mature coarse)

private theorem updateAway (s : NatState) (p j value : ℕ) (ne : j≠p) :
    (s.put p value).mem j=s.mem j := by simp [NatState.put,Function.update_of_ne ne]
private theorem updateAt (s : NatState) (p value : ℕ) :
    (s.put p value).mem p=value := by simp [NatState.put]

private theorem loopRun {R n l : ℕ} {s : NatState} {inspect : Cmd} {rate : ℕ → ℕ} {I : ℕ → NatState → Prop}
    (ready : Input R n l s inspect rate I) (i : ℕ) (u : NatState)
    (lo : coarse n (2^l) ≤ i) (hi : i ≤ mature n (2^l)) (inv : I i u)
    (nAt : u.mem 40=n) (wAt : u.mem 41=2^l) (lAt : u.mem 42=l)
    (endAt : u.mem 44=mature n (2^l)) (iAt : u.mem 45=i) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 1+((List.range' i (mature n (2^l)-i)).map (fun j=>rate j+2)).sum ∧
      BEval R (loop inspect) u cost d ∧ I (mature n (2^l)) d ∧
      d.mem 40=n ∧ d.mem 41=2^l ∧ d.mem 42=l ∧ d.mem 45=mature n (2^l) := by
  obtain ⟨floor,wFit,nFit⟩:=ready.fits
  have matureFit : mature n (2^l)<R := by
    have le := Nat.div_le_self n (2^l)
    unfold mature born
    omega
  have g : (reg 45).small R u.mem ∧ (reg 44).small R u.mem :=
    ⟨⟨.inl (by decide),iAt.symm ▸ (by omega : i<R)⟩,.inl (by decide),endAt.symm ▸ matureFit⟩
  by_cases hasNext : i < mature n (2^l)
  · obtain ⟨cost,v,rateFit,visit,next,nV,wV,lV,endV,iV⟩:=ready.inspectReady i u lo hasNext inv nAt wAt lAt endAt iAt
    let x:=v.put 45 (i+1)
    have step : BEval R (.set 45 (reg 45+1)) v 1 x := by
      have val : (reg 45+1).eval v.mem=i+1 := by change v.mem 45+1=i+1;rw [iV]
      change BEval R _ v 1 (v.put 45 (i+1))
      rw [←val]
      exact .set ⟨⟨.inl (by decide),iV.symm ▸ (by omega : i<R)⟩,by change 1<R;omega⟩
    obtain ⟨t,d,time,rest,done,doneN,doneW,doneL,doneI⟩:=loopRun ready (i+1) x (by omega) (by omega) next
      ((updateAway _ _ _ _ (by decide)).trans nV) ((updateAway _ _ _ _ (by decide)).trans wV)
      ((updateAway _ _ _ _ (by decide)).trans lV) ((updateAway _ _ _ _ (by decide)).trans endV) (updateAt _ _ _)
    have yes : (reg 45).eval u.mem < (reg 44).eval u.mem := by change u.mem 45<u.mem 44;omega
    refine ⟨1+(cost+1)+t,d,?_,.more g yes (.seq visit step) rest,done,doneN,doneW,doneL,doneI⟩
    rw [show mature n (2^l)-i=(mature n (2^l)-(i+1))+1 by omega,List.range'_succ,List.map_cons,List.sum_cons]
    omega
  · have eq : i=mature n (2^l) := by omega
    have no : (reg 44).eval u.mem ≤ (reg 45).eval u.mem := by change u.mem 44 ≤ u.mem 45;omega
    exact ⟨1,u,by simp [eq],.stop g no,eq ▸ inv,nAt,wAt,lAt,iAt.trans eq⟩
termination_by mature n (2^l)-i
decreasing_by omega

theorem solution : NativeWalkDyadicCoverRow.Spec := by
  constructor
  · intro R n l s inspect rate I ready
    obtain ⟨floor,wFit,nFit⟩:=ready.fits
    obtain ⟨nAt,wAt,lAt⟩:=ready.fields
    obtain ⟨u,prep,_,limitAt,cursor,_,ui,uo,heap⟩:=native_compute_dyadic_level_clock.1 R n (2^l) s floor (by positivity) wFit nFit nAt wAt
    have sound := (native_compute_dyadic_level_clock.2.2.2 n l).2.1
    obtain ⟨cost,d,cap,rest,done,nD,wD,lD,iD⟩:=loopRun ready (coarse n (2^l)) u le_rfl sound
      (ready.prepare _ ui uo heap)
      ((heap _ (by decide)).trans nAt) ((heap _ (by decide)).trans wAt) ((heap _ (by decide)).trans lAt) limitAt cursor
    refine ⟨4+cost,d,?_,.seq prep rest,done,nD,wD,lD,iD⟩
    unfold work indices
    omega
  · intro cmd room
    exact ⟨native_compute_dyadic_level_clock.2.1,⟨by dsimp [Expr.need];decide,room,by dsimp [Cmd.room,Expr.need];decide⟩⟩
