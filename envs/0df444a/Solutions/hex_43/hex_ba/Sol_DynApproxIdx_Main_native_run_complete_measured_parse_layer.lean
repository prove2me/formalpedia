-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_complete_measured_parse_layer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:03:06.187996+00:00
-- url     : https://prove2.me/submissions/effda7fb-43c1-43a4-84dc-bd359a342f3c

import Definitions.hex_69.hex_71.Def_DynApproxIdx_Main_NativeWholeParseLayer
import Theorems.hex_33.hex_aa.Thm_DynApproxIdx_Main_native_interned_parse_pass
import Theorems.hex_d8.hex_e0.Thm_DynApproxIdx_Main_native_compiled_parse_replacement
import Theorems.hex_3e.hex_56.Thm_DynApproxIdx_Main_native_bind_whole_parse_tree_construction
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeWholeParseLayer DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (items wordsAt)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.NativeInternedParsePass (After registers)
open DynApproxIdx.Main.NativeReplacementTree (namedRows)
open DynApproxIdx.Main.SignatureArena (observe optionPlaced encode)
open DynApproxIdx.Main.OrderedNameTable (Table count)
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem splitCode {R pc a b} (code : At R pc ((Block.seq a b).code pc)) :
    At R pc (a.code pc) ∧ At R (pc+a.size) (b.code (pc+a.size)) := by
  have full : At R pc (a.code pc ++ b.code (pc+a.size)) := code
  refine ⟨?_,?_⟩
  · intro j jl
    rw [full j (by simp [lengthCode] at jl ⊢;omega),List.getElem?_append_left jl]
  · intro j jr
    have length := lengthCode a pc
    have h := full (a.size+j) (by simp [lengthCode] at jr ⊢;omega)
    rw [List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left,←Nat.add_assoc] at h
    exact h
private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem widen {σ bits : ℕ} (a : Cmd) (b : Cmd) (degree : a.degree ≤ b.degree)
    (wide : (8*(b.degree+1))*Nat.clog 2 (σ+3) ≤ bits) : (8*(a.degree+1))*Nat.clog 2 (σ+3) ≤ bits := by
  exact (Nat.mul_le_mul_right _ (by omega : 8*(a.degree+1)≤8*(b.degree+1))).trans wide
private theorem ptrFit {R B top : ℕ} {u : NatState} {r : ℕ} {t : Table}
    (fit : top < R) (shape : optionPlaced B R top u r t) : u.mem r < R := by
  cases t with
  | none => change u.mem r=0 at shape;omega
  | some x =>
    change SignatureArena.placed B R top u.mem (u.mem r) (encode x) at shape
    unfold SignatureArena.placed at shape
    have := shape.2.1
    omega
private theorem keptRegister (j : ℕ) (prior : j=63 ∨ 128 ≤ j) : j∉registers := by
  simp [registers,NativeNumericBatch.fillRegs,SignatureArena.internRegs,SignatureArena.spliceRegisters,
    SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
  omega

set_option maxHeartbeats 1500000 in
private theorem next_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) :
    usedCells (step P ω s) ≤ usedCells s+1 := by
  have one (i : ℕ) (v : BitVec w) :
      usedCells (s.assign i v) ≤ usedCells s+1 := by
    refine le_trans (Set.encard_le_encard (show {j : ℕ | (s.assign i v).mem j≠0} ⊆ insert i {j : ℕ | s.mem j≠0} from ?_)) (Set.encard_insert_le _ _)
    intro j h
    by_cases e : j=i
    · simp [e]
    · apply Set.mem_insert_of_mem;simpa [Config.assign,Function.update_of_ne e] using h
  have persist (t : Config w) (e : t.mem=s.mem) : usedCells t ≤ usedCells s+1 := by simp [usedCells,e]
  cases a : P[s.pc]? with
  | none => simpa [step,a] using persist s rfl
  | some op =>
    cases op <;> simp only [step,a]
    all_goals first | apply one | apply persist _ rfl | (split <;> first | apply one | exact persist _ rfl)

private theorem run_cells {w : ℕ} (P : Program) (ω : ℕ → BitVec w) (s : Config w) (i : ℕ) :
    usedCells (run P ω s i) ≤ usedCells s+i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [consecutive]
    change usedCells (step P ω _) ≤ _
    exact (next_cells P ω _).trans (by simpa only [Nat.cast_succ,←add_assoc] using add_le_add_left ih 1)
private theorem rows_length (ids : List ℕ) : (NumericParsePass.rows ids).length ≤ ids.length := by
  induction ids with
  | nil => rfl
  | cons x xs ih =>
    cases hr : NumericParsePass.rows xs with
    | nil => simp [NumericParsePass.rows,hr]
    | cons rr rs =>
      obtain ⟨y,n⟩ := rr
      rw [hr] at ih
      simp only [NumericParsePass.rows,hr]
      split <;> simp only [List.length_cons] at * <;> omega
private theorem half_length (side : ℕ → Bool) (ids : List ℕ) : (NumericParsePass.halfItems side ids).length ≤ ids.length := by
  induction ids using NumericParsePass.halfItems.induct side with
  | case1 => rfl
  | case2 x => rfl
  | case3 i j rest hit ih => rw [NumericParsePass.halfItems,if_pos hit];simp only [List.length_cons];omega
  | case4 i j rest fail ih => rw [NumericParsePass.halfItems,if_neg fail];simp only [List.length_cons] at *;omega

private theorem itemLen (mode : NativeNumericFormation.Pass) (side : ℕ→Bool) (xs : List ℕ) :
    (items mode side xs).length≤ xs.length := by
  cases mode with
  | runs => simpa [items,NumericParsePass.runItems] using rows_length xs
  | pairs => exact half_length side xs

private theorem rootFloor {R B top p : ℕ} {m : ℕ→ℕ} (x : SignatureArena.Bin)
    (placed : SignatureArena.placed B R top m p x) : ∀j∈SignatureProvenance.roots m p x,128 ≤ j := by
  induction x generalizing p with
  | tip k id =>
    intro j h
    change j∈({p} : Finset ℕ) at h
    exact (Finset.mem_singleton.mp h).symm ▸ placed.1
  | fork deg a b ha hb =>
    intro j h
    change j∈insert p (SignatureProvenance.roots m (m (p+5)) a ∪ SignatureProvenance.roots m (m (p+6)) b) at h
    rcases Finset.mem_insert.mp h with rfl|sub
    · exact placed.1
    · rcases Finset.mem_union.mp sub with aa|bb
      · exact ha placed.2.2.2.1 j aa
      · exact hb placed.2.2.2.2 j bb

theorem solution : NativeWholeParseLayer.Spec := by
  intro σ w top src last frame bit mode next a width side nextSide S xs word L t old c ready allWide P η pc entry installed rs tree
  let A:=NativeInternedParsePass.program mode
  let B:=NativeBindWholeParseTree.program
  let C:=NativeCompiledParseEdit.program next
  obtain ⟨atA,atBC⟩:=splitCode (a:=A.emit) (b:=(Cmd.seq B C).emit) installed
  obtain ⟨atB,atC⟩:=splitCode (a:=B.emit) (b:=C.emit) atBC
  have wideA := widen (σ:=σ) A (program mode next) (by exact le_max_left ..) allWide
  have wideB := widen (σ:=σ) B (program mode next) ((le_max_left _ _).trans (le_max_right _ _)) allWide
  have wideC := widen (σ:=σ) C (program mode next) ((le_max_right _ _).trans (le_max_right _ _)) allWide
  obtain ⟨space,frameLow,floor,frameFit⟩:=ready.layout
  obtain ⟨frameAt,stored⟩:=ready.control
  obtain ⟨model,spelled,widths⟩:=ready.names
  obtain ⟨t₁,used,L',ticks,usedMax,pc₁,first,more,model',spell',_,spans',originalInput,originalOutput,heap₁,early₁,peak₁⟩:=
    native_interned_parse_pass.2 σ w a.B top src last width side mode xs t L word S P η pc c wideA entry atA ready.input
      model spelled widths ready.partition
  let s₁:=run P η c t₁
  let u:=observe s₁
  change After (cap σ) a.B top last width side mode xs t used u at first
  obtain ⟨atTop,atEnd,atStart,dict,data⟩:=first
  have upper : u.mem 61 ≤ last := by omega
  have preserve₁ (j : ℕ) (low : 128 ≤ j) (hi : last ≤ j) : u.mem j=(c.mem j).toNat :=
    congrArg BitVec.toNat (heap₁ j (Or.inr low) (keptRegister _ (.inr low)) (Or.inr (by omega)) (Or.inr hi))
  have srcFloor : 128≤ src := by
    obtain ⟨_,_,_,_,_,_,_,lo,reserve,_,_,_,_,_,_,_,_,_,_⟩:=ready.input
    omega
  have srcBefore : src≤ u.mem 61 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,span,_,_,_,_,_,_,_,_,_⟩:=ready.input
    have length := itemLen mode side xs
    change u.mem 61+6*(items mode side xs).length=last at atStart
    omega
  have currentFrame : u.mem 63=frame :=
    (congrArg BitVec.toNat (heap₁ 63 (Or.inl (by decide)) (keptRegister _ (.inl rfl)) (.inl (by
      obtain ⟨_,_,_,_,_,_,_,lo,_,_,_,_,_,_,_,_,_,_,_⟩:=ready.input
      omega)) (Or.inl (by change 63<u.mem 61;omega)))).trans frameAt
  have currentHeader : wordsAt u.mem frame [bit,a.C,a.heightBound,a.jobs] := by
    intro j h
    rw [preserve₁ _ (by omega) (by omega)]
    exact stored j h
  have allFit : ∀j∈[u.mem 61,last,u.mem 50,bit,a.C,a.heightBound,a.jobs],j < cap σ := by
    have dictFit := ptrFit (by omega : top+used < cap σ) dict
    intro j h
    simp at h
    rcases h with rfl|rfl|rfl|h
    · omega
    · omega
    · exact dictFit
    · exact ready.values j (by simpa using h)
  obtain ⟨v,bind,v63,vDict,vEnd,vStart,vEmpty,vCut,vRemoved,vBits,vComp,vDepth,vJob,v6,vi,vo,heap₂⟩:=
    native_bind_whole_parse_tree_construction.1 (cap σ) frame (u.mem 61) last (u.mem 50) bit a.C a.heightBound a.jobs u
      floor frameFit currentFrame rfl atEnd rfl allFit currentHeader
  obtain ⟨t₂,t₂Bound,pc₂,match₂,early₂,peak₂⟩:=native_command_link B native_bind_whole_parse_tree_construction.2 σ w wideB u v 10 bind
    P η (pc+A.emit.size) s₁ pc₁ atB ⟨fun _ _=> rfl,rfl,rfl⟩
  let s₂:=run P η s₁ t₂
  have assembly := ready.assemble u v s₂ used L' ⟨atTop,atEnd,atStart,dict,data⟩ model' spell' spans'
    ⟨vDict,v63,⟨vEnd,vStart⟩,⟨vEmpty,vCut,vRemoved⟩,⟨vBits,vComp,vDepth,vJob⟩,v6,heap₂⟩ match₂
  let assembled:=native_compiled_parse_replacement next a (top+used) (u.mem 61) bit none 0 0 width nextSide (namedRows t rs) old
  obtain ⟨t₃,words,done,buildCost,spaceB,oldSubset,pc₃,trueTree,di,doo,frameD,early₃,coin₃⟩:=
    assembled.2.2.1 σ w ready.memBound wideC P η ((pc+A.emit.size)+B.emit.size) s₂ pc₂ atC assembly
  let lastState:=run P η s₂ t₃
  have final : run P η c (t₁+(t₂+t₃))=lastState := by unfold lastState;rw [consecutive,consecutive]
  have capacity : top+used+words≤a.limit := by
    have cap := assembly.capacity
    change top+used+NativeCompiledParseEdit.allocated none 0 0 width nextSide (namedRows t rs)≤a.limit at cap
    omega
  have topLow : 128≤top := by obtain ⟨_,_,_,_,_,_,_,lo,_,_,_,_,_,_,_,_,_,_,_⟩:=ready.input;exact lo
  obtain ⟨_,capFloor,compFloor,jobFloor,_,_⟩:=assembly.arena
  have rootsEnd : NativeMeasuredSplice.Arena.jobs a ≥ MeasuredSpliceCompanion.base a.C a.limit+32 := jobFloor
  have frameRoof := ready.repairFrame
  have frameUnchanged (j : ℕ) (loc : j=63 ∨ 128≤j) (safe : j<top+used ∨ a.jobs+a.limit≤j) :
      ¬NativeCompiledParseEdit.changed a (top+used) (top+used+words) j := by
    have compBefore : top+used≤MeasuredSpliceCompanion.base a.C (top+used) := by
      unfold MeasuredSpliceCompanion.base
      omega
    have compAfter : MeasuredSpliceCompanion.base a.C (top+used+words)≤a.jobs := by
      unfold MeasuredSpliceCompanion.base at jobFloor ⊢
      omega
    have jobFrom : top+used≤a.jobs := by
      unfold MeasuredSpliceCompanion.base at jobFloor
      omega
    simp [NativeCompiledParseEdit.changed,NativeMeasuredSplice.touched,NativeMeasuredSplice.registers,
      NativeReplacementTree.regs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
    omega
  have finalFrame : (lastState.mem 63).toNat=frame :=
    (congrArg BitVec.toNat (frameD 63 (Or.inl (by decide)) (frameUnchanged _ (.inl rfl) (.inl (by omega))))).trans
      ((match₂.mem _ (Or.inl (by decide))).trans v63)
  have savedDictionary : (lastState.mem (frame+4)).toNat=u.mem 50 :=
    (congrArg BitVec.toNat (frameD _ (Or.inr (by omega)) (frameUnchanged _ (.inr (by omega)) (.inr (by omega))))).trans
      ((match₂.mem _ (Or.inr (by omega))).trans vDict)
  have finalDict : optionPlaced a.B a.R (top+used+words) (observe lastState) (frame+4) (NumericParsePass.pack t rs).2 := by
    have initial : optionPlaced a.B a.R (top+used) u 50 (NumericParsePass.pack t rs).2 := by
      rw [ready.memBound]
      exact dict
    cases named : (NumericParsePass.pack t rs).2 with
    | none =>
      rw [named] at initial
      change u.mem 50=0 at initial
      exact savedDictionary.trans initial
    | some tree =>
      rw [named] at initial
      change SignatureArena.placed a.B a.R (top+used) u.mem (u.mem 50) (encode tree) at initial
      have preserved (j : ℕ) (lo : 128≤j) (hi : j<top+used) : (observe lastState).mem j=u.mem j :=
        (congrArg BitVec.toNat (frameD j (Or.inr lo) (frameUnchanged _ (.inr lo) (.inl hi)))).trans
          ((match₂.mem j (Or.inr lo)).trans (heap₂ j lo (by omega)))
      obtain ⟨interim,_⟩:=native_preserve_signature_heap_frame a.B a.R (top+used) 128 a.B (top+used+words)
        (u.mem 50) u (observe lastState) (encode tree) initial le_rfl (by omega) (rootFloor _ initial) preserved
      change SignatureArena.placed a.B a.R (top+used+words) (observe lastState).mem ((observe lastState).mem (frame+4)) (encode tree)
      rw [show (observe lastState).mem (frame+4)=u.mem 50 from savedDictionary]
      exact interim
  have total : t₁+(t₂+t₃)≤ budget mode next a width side nextSide xs t := by
    change t₁≤(A.emit.size+2)*NativeInternedParsePass.work (count t+xs.length) xs.length at ticks
    change t₃≤(C.emit.size+2)*NativeCompiledParseEdit.duration a none 0 0 width nextSide (namedRows t rs) at buildCost
    change t₁+(t₂+t₃)≤(A.emit.size+2)*NativeInternedParsePass.work (count t+xs.length) xs.length+
      (B.emit.size+2)*10+(C.emit.size+2)*NativeCompiledParseEdit.duration a none 0 0 width nextSide (namedRows t rs)
    omega
  refine ⟨t₁+(t₂+t₃),used,words,done,L',total,usedMax,spaceB,oldSubset,more,model',spell',spans',?_,final ▸ trueTree,final ▸ finalFrame,final ▸ finalDict,?_,?_,?_,?_⟩
  · rw [final,pc₃]
    change pc+A.emit.size+B.emit.size+C.emit.size=pc+(A.emit.size+(B.emit.size+C.emit.size))
    omega
  · rw [final]
    exact di.trans (match₂.input.trans (vi.trans originalInput))
  · rw [final]
    exact doo.trans (match₂.output.trans (vo.trans originalOutput))
  · intro i bound
    by_cases earlier : i < t₁
    · exact (early₁ _ earlier).2.2
    · by_cases mid : i < t₁+t₂
      · rw [show i=t₁+(i-t₁) by omega,consecutive]
        exact (early₂ _ (by omega)).2.2
      · rw [show i=t₁+(t₂+(i-(t₁+t₂))) by omega,consecutive,consecutive]
        exact early₃ _ (by omega)
  · intro i bound
    refine ⟨?_,(run_cells P η c i).trans (add_le_add_right (ENat.natCast_le_natCast.mpr bound) _)⟩
    by_cases earlier : i≤ t₁
    · exact (peak₁ i earlier).1
    · by_cases mid : i≤ t₁+t₂
      · rw [show i=t₁+(i-t₁) by omega,consecutive]
        exact ((peak₂ _ (by omega)).1).trans (peak₁ _ le_rfl).1
      · rw [show i=t₁+(t₂+(i-(t₁+t₂))) by omega,consecutive,consecutive]
        exact (coin₃ _ (by omega)).trans (((peak₂ _ le_rfl).1).trans (peak₁ _ le_rfl).1)
