-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_weighted_errata_route_and_read_record
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:26:38.747811+00:00
-- url     : https://prove2.me/submissions/dcdd6685-7dcb-436e-a7db-521f660fb3d0

import Definitions.hex_db.hex_46.Def_DynApproxIdx_Main_NativeRunErrataRouteRecord
import Theorems.hex_ae.hex_bf.Thm_DynApproxIdx_Main_native_read_errata_route_record
import Theorems.hex_b3.hex_20.Thm_DynApproxIdx_Main_native_weighted_errata_route
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRunErrataRouteRecord
open DynApproxIdx.Main.NativeErrataRouteRecord (row slots)
open DynApproxIdx.Main.NativeErrataRouting (answer catalog image words)
open DynApproxIdx.Main.SignatureArena (observe)
set_option maxHeartbeats 2600000

private theorem leftAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P e A := by
  intro j hj;exact (h j (by simp;omega)).trans (List.getElem?_append_left hj)
private theorem afterAt {P A B : Program} {e : ℕ} (h : At P e (A++B)) : At P (e+A.length) B := by
  intro j hj;have where_:=h (A.length+j) (by simp;omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at where_
  simpa only [Nat.add_assoc] using where_
private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem recordCount (tr : WeightedGroups.Tree) {base : ℕ} : (image base tr).length=words tr := by
  induction tr generalizing base <;> simp [image,words,List.length_append, *] <;> omega
private theorem sizeDiv (tr : WeightedGroups.Tree) : words tr%4=0 := by
  induction tr <;> simp [words, *] <;> omega

private theorem answerRank (q base : ℕ) (tr : WeightedGroups.Tree) :
    ∃ rank,answer q base tr=base+4*rank ∧ 4*rank+4≤words tr := by
  induction tr generalizing base with
  | empty => exact ⟨0,rfl,by decide⟩
  | node l x r ihL ihR =>
    unfold answer
    split
    · obtain ⟨i,hi,fit⟩:=ihL (base+4)
      refine ⟨i+1,by omega,?_⟩
      simp only [words]
      omega
    · split
      · obtain ⟨i,hi,fit⟩:=ihR (base+4+words l)
        have eq : 4*(words l/4)=words l := by have := sizeDiv l;omega
        refine ⟨i+1+words l/4,by omega,?_⟩
        simp only [words]
        omega
      · exact ⟨0,rfl,by simp [words] <;> omega⟩

theorem solution : NativeRunErrataRouteRecord.Spec := by
  intro σ w base dir key pc xs records P η c ready entry placed
  obtain ⟨baseFloor,dirFloor,baseFit,dirFit,wideBase⟩:=ready.places
  obtain ⟨wide,keys,keyFit⟩:=ready.keys
  obtain ⟨startNode,startKey,baseAt,dirAt,frameFit⟩:=ready.arguments
  have main := leftAt placed
  have right := afterAt placed
  change At P (recordAt pc) (NativeErrataRouteRecord.program.emit.code (recordAt pc)) at right
  have routeFixed : ∀i<18,P[pc+i]?=(NativeErrataRouting.code 8 pc (recordAt pc))[i]? := by
    intro i hi
    exact main i hi
  obtain ⟨imageLength,t,tBound,pcMid,actual,cardAt,before,frame⟩:=native_weighted_errata_route P 8 pc (recordAt pc)
    routeFixed xs ready.weights base key w η c wide keys keyFit (by omega) wideBase entry startNode startKey ready.treeWords
  let m:=run P η c t
  obtain ⟨rank,answerAt,offset⟩:=answerRank key base (tree xs)
  have size := recordCount (base:=base) (tree xs)
  change (image base (tree xs)).length=8*xs.length+4 at imageLength
  have rankBound : rank<2*xs.length+1 := by omega
  have node : (m.mem 8).toNat=base+4*rank := by
    rw [actual,BitVec.toNat_ofNat]
    change answer key base (tree xs)%2^w=_
    rw [answerAt,Nat.mod_eq_of_lt (by omega)]
  have recordAddress : ((m.mem 8).toNat-base)/4=rank := by rw [node,Nat.add_comm base (4*rank),Nat.add_sub_cancel];simp
  have target := ready.layout rank (GroupRouting.route key (tree xs)) (by
    change ((catalog base id (tree xs)).map Prod.snd)[((m.mem 8).toNat-base)/4]?=some _ at cardAt
    rwa [recordAddress] at cardAt)
  have beforeRecord (i : ℕ) (lo : 128 ≤ i) : (observe m).mem i=(observe c).mem i :=
    congrArg BitVec.toNat ((frame t le_rfl).2.2.2 i (.inr (by omega)))
  have readData : NativeNumericFormation.wordsAt (observe m).mem (row dir rank) (records (GroupRouting.route key (tree xs))).words := by
    intro i hi
    exact (beforeRecord _ (by unfold row;omega)).trans (target.1 i hi)
  have baseMid : (m.mem 14).toNat=base :=
    (congrArg BitVec.toNat ((frame t le_rfl).2.2.2 14 (.inr (by decide)))).trans baseAt
  have dirMid : (m.mem 15).toNat=dir :=
    (congrArg BitVec.toNat ((frame t le_rfl).2.2.2 15 (.inr (by decide)))).trans dirAt
  have fMid : (m.mem 63).toNat<cap σ := by
    rw [(frame t le_rfl).2.2.2 63 (.inr (by decide))]
    exact frameFit
  obtain ⟨d,work,out,sameFrame,di,doo,regs⟩:=native_read_errata_route_record.1 (cap σ) base dir (2*xs.length+1) rank
    (observe m) (records (GroupRouting.route key (tree xs))) dirFloor baseFit dirFit rankBound node baseMid dirMid fMid readData target.2
  obtain ⟨k,kBound,pcEnd,agree,early₁,peak⟩:=native_command_link NativeErrataRouteRecord.program native_read_errata_route_record.2
    σ w ready.word (observe m) d 8 work P η (recordAt pc) m pcMid right ⟨fun _ _=>rfl,rfl,rfl⟩
  let u:=run P η m k
  have final : run P η c (t+k)=u := consecutive P η c t k
  refine ⟨t+k,Nat.add_le_add tBound kBound,final ▸ pcEnd,?_,?_,?_,?_,?_,?_⟩
  · rw [final,←out]
    apply List.map_congr_left
    intro i hi
    exact agree.mem i (.inl (by simp [slots] at hi;omega))
  · exact final ▸ (agree.input.trans (di.trans (frame t le_rfl).1))
  · exact final ▸ (agree.output.trans (doo.trans (frame t le_rfl).2.1))
  · rw [final]
    intro i hi
    exact (BitVec.eq_of_toNat_eq ((agree.mem i (.inr hi)).trans (regs i (by simp [NativeErrataRouteRecord.regs,slots];omega)))).trans
      ((frame t le_rfl).2.2.2 i (.inr (by omega)))
  · intro j hi
    by_cases h : j<t
    · exact before j h
    · rw [show j=t+(j-t) by omega,consecutive];exact (early₁ _ (by omega)).2.2
  · intro j hi
    by_cases h : j≤t
    · exact (frame j h).2.2.1
    · rw [show j=t+(j-t) by omega,consecutive]
      exact ((peak _ (by omega)).1).trans ((frame t le_rfl).2.2.1)
