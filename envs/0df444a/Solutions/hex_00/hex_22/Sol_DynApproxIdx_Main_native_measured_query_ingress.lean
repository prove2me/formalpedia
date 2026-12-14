-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_query_ingress
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:45:36.344624+00:00
-- url     : https://prove2.me/submissions/04fc65f8-c59e-4db7-bf25-a6276cbdb1fe

import Definitions.hex_89.hex_0d.Def_DynApproxIdx_Main_NativeMeasuredQueryIngress
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_89.hex_0d.Thm_DynApproxIdx_Main_native_faithful_by_entries
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice
import Theorems.hex_72.hex_06.Thm_DynApproxIdx_Main_native_preserve_partitioned_query_dictionary_scope
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_d6.hex_af.Thm_DynApproxIdx_Main_native_publish_measured_query_base_with_saved_radix
import Theorems.hex_59.hex_a4.Thm_DynApproxIdx_Main_native_intern_query_letters_with_source_provenance
import Theorems.hex_06.hex_bb.Thm_DynApproxIdx_Main_native_bind_transient_query_ingress
import Theorems.hex_29.hex_6d.Thm_DynApproxIdx_Main_native_save_and_restore_fixed_scale_query_header
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_b2.hex_0c.Thm_DynApproxIdx_Main_native_interned_query_letters_model

open DynApproxIdx.Main DynApproxIdx.Main.NativeEnterMeasuredQuery DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items finalRadix)
open DynApproxIdx.Main.NativeBuildQueryBase (tokenRows unitWidth runSide)
open DynApproxIdx.Main.NativeBindQueryIngress (raw named zeroSide names height)
open DynApproxIdx.Main.FixedScaleQueryArena (top limit frame directory widthPlane sourceA journal arena)
open DynApproxIdx.Main.NativeConstructMeasuredQueryBase (seed)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.NativeMeasuredSplice (Healthy touched)
open DynApproxIdx.Main.NativeCompiledParseEdit (allocated changed)
open DynApproxIdx.Main.NumericParsePass (pack spells)
open DynApproxIdx.Main.SignatureArena (encode placed optionPlaced)
open DynApproxIdx.Main.SignatureProvenance (roots)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)
open DynApproxIdx.Main.OrderedNameTable (count)
open DynApproxIdx.Main.FixedScaleController (rowAddress)
set_option maxHeartbeats 4500000

open DynApproxIdx.Main.NativeMeasuredQueryDirectory (tree)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeReplacementTree (build entry namedRows)
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NumericParsePass (Item put)
set_option maxRecDepth 8192
private def lastEntry (xs : List OrderedNameTable.Entry) : Measure := xs.getLast?.map (fun x=>digits x.1)

private theorem listSplice (old replacement : Table) (i n : ℕ) (sound : Sound orderOps old) (rep : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) ∧
    MeasuredSequence.flatten (splice orderOps old i n replacement)=
      (MeasuredSequence.flatten old).take i++MeasuredSequence.flatten replacement++((MeasuredSequence.flatten old).drop i).drop n := by
  apply (measured_sequence_splice _ _ orderOps lastEntry (by intro x;rfl) ?_).1 _ _ _ _ sound rep
  intro xs ys
  simp only [lastEntry,List.getLast?_append,orderOps]
  cases ys.getLast? <;> rfl

private theorem wordTable (dec : ℕ→ParseSymbol) (x : Table) :
    NativeFragmentEndpoint.words dec (tree x)=(flatten x).map (fun e=>dec e.2) := by
  cases x with
  | none => rfl
  | some t =>
    rw [show flatten (some t)=t.contents by simp [flatten]]
    change NativeContextRead.word dec (SignatureArena.encode t)=
      (MeasuredSequence.Tree.contents t).map (fun e=>dec e.2)
    induction t with
    | leaf e m => rfl
    | two h c m a b ia ib =>
      simp [SignatureArena.encode,NativeContextRead.word,MeasuredSequence.Tree.contents,ia,ib]
    | three h c m a b d ia ib id =>
      simp [SignatureArena.encode,NativeContextRead.word,MeasuredSequence.Tree.contents,ia,ib,id,List.append_assoc]

private theorem decodePack (V : List ParseSymbol) (t : Table) (rs : List Item) (ss : List ParseSymbol)
    (spell : spells V (pack t rs).1 ss) :
    (namedRows t rs).map (fun r=>vocDec V r.2)=ss := by
  induction rs generalizing t ss with
  | nil => cases spell;rfl
  | cons item rest ih =>
    change List.Forall₂ (fun i a=>V[i]?=some a) ((put t item).1::(pack (put t item).2 rest).1) ss at spell
    cases spell with
    | cons h ht =>
      rw [namedRows,List.map_cons,ih (put t item).2 _ ht]
      simp [vocDec,h]

private theorem extendWords {L V : List ParseSymbol} {ids : List ℕ} {ss : List ParseSymbol}
    (pre : L <+: V) (spell : spells L ids ss) : spells V ids ss := by
  rcases pre with ⟨suffix,rfl⟩
  induction spell with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h


private theorem baseLeaves (V : List ParseSymbol) (t : Table) (P : List ℕ)
    (nd : V.Nodup) (spell : spells V (pack t (items P)).1 (P.map ParseSymbol.letter)) :
    ∀r∈tokenRows t P,leafOK .runs (vocDec V) (vocName V) (entry unitWidth runSide r) := by
  induction P generalizing t with
  | nil => simp [tokenRows,items,namedRows]
  | cons a P ih =>
    let item:=Item.make (.letter a)
    let id:=(put t item).1
    change List.Forall₂ (fun i a=>V[i]?=some a) (id::(pack (put t item).2 (items P)).1)
      (.letter a::P.map ParseSymbol.letter) at spell
    cases spell with
    | cons h ht =>
      intro r hr
      change r∈(item,id)::tokenRows (put t item).2 P at hr
      rcases List.mem_cons.mp hr with rfl|sub
      · have idx:=List.getElem?_eq_some_iff.mp h
        have name : vocName V (.letter a)=id := by
          rw [←idx.2]
          exact List.Nodup.idxOf_getElem nd _ idx.1
        have actual : vocDec V id=.letter a := by simp [vocDec,h]
        exact ⟨(congrArg (vocName V) actual).trans name,
          by change 1=(vocDec V id).spell.length;rw [actual];rfl,rfl⟩
      · exact ih _ ht r sub

private theorem readable (R B U H lo n root : ℕ) (t : Table) (P : List ℕ)
    (done : Finset ℕ) (L' : List ParseSymbol) (d : NatState)
    (enough : NativeMeasuredSplice.Enough (seed R B U H))
    (cap : lo+n ≤ limit U H)
    (measured : NativeMeasuredSplice.Result .runs (seed R B U H) lo n
      (NativeConstructMeasuredQueryBase.firstTree t P) done d)
    (rootEq : d.mem 54=root)
    (row : FixedScaleController.rowAt d.mem (directory U H) 0 (NativePublishMeasuredQueryBase.row U H P.length root))
    (spell : spells L' (pack t (items P)).1 (P.map ParseSymbol.letter)) :
    NativeMeasuredQueryIngress.Readable R B U H P done L' d := by
  intro V s ext nd frameKeep retained
  have spelled:=extendWords ext spell
  let y:=build unitWidth runSide (tokenRows t P)
  obtain ⟨sound,rows,valid⟩:=native_faithful_built_rows .runs (vocDec V) (vocName V) unitWidth runSide (tokenRows t P)
  have reset : flatten (splice orderOps none 0 0 y)=flatten y := by
    rw [(listSplice none y 0 0 (by simp [Sound]) sound).2]
    simp [flatten]
  refine ⟨B,height H,lo,n,zeroSide U H,NativeConstructMeasuredQueryBase.firstTree t P,done,d,
    enough,cap,measured,?_,?_,?_,retained⟩
  · rw [native_faithful_by_entries]
    unfold NativeConstructMeasuredQueryBase.firstTree
    rw [reset]
    exact valid (baseLeaves V t P nd spelled)
  · rw [wordTable]
    unfold NativeConstructMeasuredQueryBase.firstTree
    rw [reset]
    unfold y
    rw [rows,List.map_map]
    exact decodePack V t (items P) _ spelled
  · rw [rootEq,List.length_map]
    intro i
    exact (frameKeep i).trans (row i)
private theorem rootFloor {R B top p : ℕ} {m : ℕ→ℕ} (x : SignatureArena.Bin)
    (placed : SignatureArena.placed B R top m p x) : ∀j∈roots m p x,128 ≤ j := by
  induction x generalizing p with
  | tip k id =>
    intro j h
    change j∈({p} : Finset ℕ) at h
    exact (Finset.mem_singleton.mp h).symm ▸ placed.1
  | fork deg a b ha hb =>
    intro j h
    change j∈insert p (roots m (m (p+5)) a ∪ roots m (m (p+6)) b) at h
    rcases Finset.mem_insert.mp h with rfl|sub
    · exact placed.1
    · rcases Finset.mem_union.mp sub with aa|bb
      · exact ha placed.2.2.2.1 j aa
      · exact hb placed.2.2.2.2 j bb

private theorem namesFit {L : List ParseSymbol} {ids : List ℕ} {symbols : List ParseSymbol}
    (spelled : spells L ids symbols) : ∀id∈ids,id<L.length := by
  induction spelled with
  | nil => simp
  | cons h hs ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hI
    · exact (List.getElem?_eq_some_iff.mp h).choose
    · exact ih i hI
private theorem namedLength (w : ℕ→ℕ) (t : OrderedNameTable.Table) (xs : List NumericParsePass.Item) :
    (NativeNumericBatch.named w t xs).length=6*xs.length := by
  have filledLen (x : NumericParsePass.Item) (id : ℕ) : (NativeNumericBatch.filled w x id).length=6 := by
    cases x with
    | keep id => rfl
    | make key => cases key <;> rfl
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp [NativeNumericBatch.named,filledLen,ih,Nat.mul_succ,Nat.add_comm]
private theorem rawReg {j : ℕ} (big : 128 ≤ j) :
    j∉NativeReplacementTree.regs ∧ j∉NativeMeasuredSplice.registers := by
  simp [NativeReplacementTree.regs,NativeMeasuredSplice.registers,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,
    SignatureArena.joinWorkRegs]
  omega

theorem solution : NativeMeasuredQueryIngress.Spec := by
  constructor
  · intro R B U H p tag t L P tail s input a f
    let V:=limit U H
    let x:=top U H
    let n:=P.length
    let A:=raw U H
    let q:=named U H
    let N:=names U H
    let B':=finalRadix B P
    obtain ⟨large,size,fit⟩:=input.region
    obtain ⟨mod,sizeL⟩:=input.vocabulary
    obtain ⟨bMin,bMono,bFit,bCube,letters⟩:=input.part
    obtain ⟨valid,tree,treeHigh⟩:=input.readyText
    obtain ⟨hwU,hwH,hwP,hwB⟩:=input.headerWords
    obtain ⟨pFit,lenAt,tagAt,tagFit⟩:=input.fields
    have budget := input.wordBudget
    have countL := mod.2.2.1
    have layout : x+U=V ∧ A=75*V ∧ q=77*V ∧ f=80*V ∧
        widthPlane U H=74*V ∧ sourceA U H=76*V ∧ zeroSide U H=81*V ∧ directory U H=72*V ∧
        a.C=2*V ∧ a.jobs=70*V ∧ a.limit=V := by
      unfold x V A q f a top limit seed arena
        frame raw named widthPlane sourceA zeroSide directory FixedScaleQueryArena.companion FixedScaleQueryArena.jobs
      exact ⟨by omega,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨xEq,aEq,qEq,fEq,wEq,dEq,zEq,dirEq,compEq,jobEq,limEq⟩:=layout
    have VU : U ≤ V := by omega
    have xFloor : 160 < x := by unfold x top;omega
    have fFloor : 128 ≤ f := by omega
    have fFit : f+32<R := by omega
    have nFit : N ≤ U := Nat.div_le_self _ _
    have nSmall : 9*n ≤ U := size
    have usedNames : count t+n ≤ N := by omega
    have bOld : B<R := by omega
    obtain ⟨u,save,len,tagWord,ui,uo,uKeep⟩:=
      native_save_and_restore_fixed_scale_query_header.1 R n tag s (by omega) (by omega) tagFit lenAt tagAt
    have oldU (j : ℕ) (lo : 161 ≤ j) : u.mem j=s.mem j :=
      uKeep _ (by change j≠155;omega) (by change j≠156;omega)
    obtain ⟨v,bind,img,vi,vo,vKeep⟩:=native_bind_transient_query_ingress.1 R U H B p u large fit bOld pFit
      ((uKeep _ (by decide) (by decide)).trans hwU) ((uKeep _ (by decide) (by decide)).trans hwH)
      ((uKeep _ (by decide) (by decide)).trans hwP) ((uKeep _ (by decide) (by decide)).trans hwB)
    have heapV (j : ℕ) (high : 128 ≤ j) (apart : j< f ∨ f+29 ≤ j) : v.mem j=u.mem j := by
      apply vKeep
      · simp [NativeBindQueryIngress.registers,NativeBindQueryIngress.values]
        omega
      · unfold NativeBindQueryIngress.written
        omega
    have lenV : v.mem 0=n := (vKeep 0 (by decide)
      (by unfold NativeBindQueryIngress.written;omega)).trans ((uKeep 0 (by decide) (by decide)).trans lenAt)
    have dicV : NativeLetterIngress.rootAt B R x v p (t.map encode) ∧ NativeLetterIngress.highAt v p (t.map encode) ∧
        NativeQueryDictionaryScope.Image U x v 50 t := by
      cases t with
      | none =>
        exact ⟨tree,trivial,fun i hi=>(Finset.notMem_empty _ hi).elim⟩
      | some xTree =>
        let b:=encode xTree
        change placed B R U s.mem p b at tree
        change (∀j∈SignatureProvenance.roots s.mem p b,160<j) at treeHigh
        have src : ∀j,161 ≤ j → j < U → v.mem j=s.mem j :=
          fun j lo hi=>(heapV j (by omega) (.inl (by omega))).trans (oldU j lo)
        have uLe : U ≤ x := by unfold x top;omega
        obtain ⟨ok,rootsEq⟩:=native_preserve_signature_heap_frame B R U 161 B x p s v b tree le_rfl uLe
          (fun j hj=>by have := treeHigh j hj;omega) src
        refine ⟨ok,?_,?_⟩
        · change ∀j∈SignatureProvenance.roots v.mem p b,160<j
          rwa [rootsEq]
        · intro j hj
          change j∈roots v.mem (v.mem 50) b at hj
          rw [img.registersAt.2.2.2.2,rootsEq] at hj
          exact .inl (native_transport_signature_reachable_records.2.1 B R U p s.mem b tree j hj).2
    have ingress : NativeInternQueryLetters.Input R A q B x p P tail t v := by
      refine ⟨⟨xFloor,by omega,by omega,by omega⟩,
        ⟨lenV,img.registersAt.1,img.registersAt.2.1,img.registersAt.2.2.2.1,img.registersAt.2.2.1,img.registersAt.2.2.2.2⟩,
        ⟨bMin,bFit,bCube,letters⟩,by omega,valid,⟨dicV.1,dicV.2.1⟩,vi.trans (ui.trans input.pending)⟩
    obtain ⟨inter,words,w,interTime,wordsCap,work,w6,w59,w1,w63,dictImage,_,pattern,descriptor,wi,wo,origin,wKeep⟩:=
      native_intern_query_letters_with_source_provenance.1 R A q B x p P tail t v ingress
    let y:=x+words
    let dict:=w.mem 50
    have yBound : y+allocated none 0 0 unitWidth runSide (tokenRows t P) ≤ V := by dsimp [y];omega
    have yFloor : 128 ≤ y := by dsimp [y];omega
    have wF : w.mem 63=f := w63.trans img.frameAt
    have df : dict<R := by
      cases eq : (pack t (items P)).2 with
      | none =>
        rw [eq] at dictImage
        change dict=0 at dictImage
        omega
      | some b =>
        rw [eq] at dictImage
        change placed B' R y w.mem dict (encode b) at dictImage
        unfold placed at dictImage
        have bound := dictImage.2.1
        omega
    have interFrame (j : ℕ) (hi : 128 ≤ j) (sep : j < x ∨ y ≤ j) (rawSep : j < A ∨ A+n ≤ j)
        (descSep : j < q ∨ q+6*n ≤ j) : w.mem j=v.mem j := wKeep j hi sep rawSep descSep
    have fMemory (j : ℕ) (lo : f ≤ j) : w.mem j=v.mem j :=
      interFrame j (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))
    have storedLen : w.mem NativeQueryInputHeader.lengthCell=n := by
      have loc : NativeQueryInputHeader.lengthCell=155 := rfl
      rw [interFrame _ (by omega) (.inl (by omega)) (.inl (by omega)) (.inl (by omega)),
        heapV _ (by omega) (.inl (by omega))]
      exact len
    obtain ⟨k,store,kept,kf,ki,ko,kKeep⟩:=native_save_and_restore_errata_call_frame.1
      R f 2 [50] w fFloor (by simp;omega) wF (by
        intro j h
        have one : j=50 := by simpa using h
        subst j
        exact ⟨by decide,df⟩)
    have kDict : k.mem (f+2)=dict := by simpa [dict] using kept 0 (by change 0<1;decide)
    have keepK (j : ℕ) (h : j≠f+2) : k.mem j=w.mem j := kKeep j (by simp;omega)
    have v26 : v.mem (f+26)=U := by simpa using img.levels 2 (by change 2<5;decide)
    have v28 : v.mem (f+28)=height H := by simpa using img.levels 4 (by change 4<5;decide)
    let z:=k
    have topZ : z.mem 6=y := (keepK _ (by omega)).trans w6
    have frameZ : z.mem 63=f := kf
    have dictZ : z.mem (f+2)=dict := kDict
    have upperZ (j : ℕ) (hi : f ≤ j) (neq : j≠f+2) : z.mem j=v.mem j :=
      (keepK j neq).trans (fMemory j hi)
    have imageKeep (j : ℕ) (hi : 161 ≤ j) (side : y ≤ j) (middle : j<A ∨ A+n≤j)
        (descriptors : j< q ∨ q+6*n≤j) (fsep : j< f ∨ f+29≤j) : z.mem j=s.mem j :=
      (keepK _ (by omega)).trans ((interFrame j (by omega) (.inr side) middle descriptors).trans
        ((heapV j (by omega) fsep).trans (oldU j hi)))
    obtain ⟨L',pref,model,spelled,newSize⟩:=native_interned_query_letters_model t L P mod
    have measureZ : NativeConstructMeasuredQueryBase.Input R B' U H y dict t L L' P z := by
      refine ⟨input.region,⟨by omega,bFit,df⟩,⟨yFloor,yBound⟩,input.measures,⟨topZ,frameZ,?_⟩,
        ⟨dictZ,?_,?_⟩,⟨mod,pref,model,spelled⟩,by omega,?_,?_,?_⟩
      · exact (keepK 155 (by omega)).trans storedLen
      · exact (upperZ _ (by omega) (by omega)).trans v26
      · exact (upperZ _ (by omega) (by omega)).trans v28
      · intro id hi
        rw [imageKeep _ (by omega) (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))]
        exact input.zeroBits id hi
      · intro i hi
        have bound : i<6*n := by
          have h := namedLength unitWidth t (items P)
          rw [h] at hi
          simpa [items,n] using hi
        exact (keepK _ (by omega)).trans (descriptor unitWidth i hi)
      · have comp (r : ℕ) (hr : r< V) (j : ℕ) (hj : j≤ 19) :
            z.mem (base a.C r+j)=s.mem (base a.C r+j) := by
          apply imageKeep <;> rw [compEq] <;> unfold base <;> omega
        refine ⟨by simp,?_,?_⟩
        · intro r hr
          rw [show (seed R B' U H).C=a.C from rfl,←Nat.add_zero (base a.C r),comp r hr 0 (by decide),Nat.add_zero]
          exact input.virgin.2.1 r hr
        · intro r hi hr
          rw [show (seed R B' U H).C=a.C from rfl,comp r hr 19 (by decide)]
          exact input.virgin.2.2 r (by omega) hr
    have radixZ : z.mem 1=B' := (keepK _ (by omega)).trans w1
    have widths : NativePatchRelay.widthPlane (widthPlane U H) z.mem L := by
      intro i v hi
      have bound := (List.getElem?_eq_some_iff.mp hi).1
      exact (imageKeep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans
        (input.widths i v hi)
    have dictionary : optionPlaced B' R y z (f+2) (pack t (items P)).2 := by
      have keepBelow (j : ℕ) (_ : 128 ≤ j) (hi : j < y) : z.mem j=w.mem j := keepK j (by omega)
      cases eq : (pack t (items P)).2 with
      | none =>
        rw [eq] at dictImage
        exact dictZ.trans dictImage
      | some b =>
        rw [eq] at dictImage
        change placed B' R y w.mem dict (encode b) at dictImage
        change placed B' R y z.mem (z.mem (f+2)) (encode b)
        rw [dictZ]
        exact (native_preserve_signature_heap_frame B' R y 128 B' y dict w z (encode b)
          dictImage le_rfl le_rfl (rootFloor _ dictImage) keepBelow).1
    obtain ⟨workBase,nodes,root,seen,d,baseTime,nodesCap,build,measured,r54,row,wide,triples,r1,savedB,r50,dt,r57,r58,r59,r60,r62,r63,di,doo,frameD⟩:=
      native_publish_measured_query_base_with_saved_radix.1 R B' U H y dict t L L' P z ⟨measureZ,radixZ,widths,dictionary⟩
    have within : y+nodes≤ V := (Nat.add_le_add_left nodesCap _).trans yBound
    have onFrame (j : ℕ) (hi : 128 ≤ j) (area : j< y ∨ a.jobs+a.limit ≤ j) :
        ¬changed a y (y+nodes) j := by
      have noReg := rawReg hi
      unfold changed touched base
      simp [noReg.1,noReg.2]
      rcases area with low|high <;> omega
    have frameFinal (j : ℕ) (hi : 128 ≤ j) (fsep : j< f)
        (area : j< y ∨ a.jobs+a.limit ≤ j) (keepRow : j<directory U H ∨ f ≤ j) : d.mem j=z.mem j := by
      have noReg := rawReg hi
      have idFit : ∀id∈(pack t (items P)).1,id<N := fun i h=>(namesFit spelled i h).trans_le (newSize.trans sizeL)
      apply frameD
      refine ⟨hi,?_,?_,by unfold NativeBindMeasuredQueryBase.writes;omega,?_,?_⟩
      · omega
      · omega
      · exact onFrame _ hi area
      · have rowEq : rowAddress (directory U H) 0=directory U H := by simp [rowAddress]
        refine ⟨by simp [NativeContinueSeparatedQueryFrame.regs];omega,
          by simp [NativePatchRelay.regs];omega,?_,?_,?_⟩
        · rw [rowEq];omega
        · simp only [items,List.length_map];omega
        · intro j hj
          have := idFit j hj
          omega
    have prevFrame (j : ℕ) (hj : j=f+16 ∨ f+24≤ j ∧ j< f+29) : d.mem j=v.mem j := by
      have noReg := rawReg (j:=j) (by omega)
      have prot : NativePublishMeasuredQueryBase.Preserved R B' U H y nodes t P j := by
        refine ⟨by omega,by omega,by omega,by unfold NativeBindMeasuredQueryBase.writes;omega,?_,?_⟩
        · exact onFrame _ (by omega) (.inr (by omega))
        · have rowEq : rowAddress (directory U H) 0=directory U H := by simp [rowAddress]
          refine ⟨by simp [NativeContinueSeparatedQueryFrame.regs];omega,
            by simp [NativePatchRelay.regs];omega,.inr (by rw [rowEq];omega),.inr (by simp [items];omega),?_⟩
          intro k hk
          have within := (namesFit spelled k hk).trans_le (newSize.trans sizeL)
          omega
      exact (frameD j prot).trans (upperZ j (by omega) (by omega))
    have counterData : wordsAt d.mem (f+24) [0,H,U,names U H,height H] := by
      intro i hi
      have h : i<5 := hi
      exact (prevFrame _ (.inr ⟨by omega,by omega⟩)).trans (img.levels i hi)
    have finalPattern : wordsAt d.mem A P := by
      intro i hi
      have hi' : i< n := hi
      have noReg := rawReg (j:=A+i) (by omega)
      have prot : NativePublishMeasuredQueryBase.Preserved R B' U H y nodes t P (A+i) := by
        refine ⟨by omega,by omega,by omega,by unfold NativeBindMeasuredQueryBase.writes;omega,?_,?_⟩
        · exact onFrame _ (by omega) (.inr (by omega))
        · have rowEq : rowAddress (directory U H) 0=directory U H := by simp [rowAddress]
          refine ⟨by simp [NativeContinueSeparatedQueryFrame.regs];omega,
            by simp [NativePatchRelay.regs];omega,.inr (by rw [rowEq];omega),.inl (by omega),?_⟩
          intro k hk
          have within := (namesFit spelled k hk).trans_le (newSize.trans sizeL)
          omega
      exact (frameD _ prot).trans ((keepK _ (by omega)).trans (pattern i hi))
    have scopeW : NativeQueryDictionaryScope.Image U x w 50 (pack t (items P)).2 :=
      native_preserve_partitioned_query_dictionary_scope.2.1 U x x 50 50 t (pack t (items P)).2 v w le_rfl dicV.2.2 origin
    have scopeD : NativeQueryDictionaryScope.Image U x d 50 (pack t (items P)).2 := by
      refine (native_preserve_partitioned_query_dictionary_scope.1 U x B' R y 50 50 (pack t (items P)).2 w d
        dictImage scopeW r50 ?_).2
      intro i lo bounds
      have permanentBelow : U ≤ x := by unfold x top;omega
      have hy : i < y := bounds.elim (fun h => by omega) And.right
      exact (frameFinal i lo (by omega) (.inl hy) (.inl (by omega))).trans (keepK i (by omega))
    have lowFrame (i : ℕ) (lo : 128 ≤ i) (hi : i < x) (noA : i≠155) (noB : i≠156) : d.mem i=s.mem i :=
      (frameFinal i (by omega) (by omega) (.inl (by omega)) (.inl (by omega))).trans
        ((keepK i (by omega)).trans ((interFrame i (by omega) (.inl hi) (.inl (by omega)) (.inl (by omega))).trans
          ((heapV i (by omega) (.inl (by omega))).trans (uKeep i noA noB))))
    have savedArg (j : ℕ) (atJ : j=155 ∨ j=156) : d.mem j=u.mem j := by
      refine (frameFinal _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))).trans ?_
      exact (keepK j (by omega)).trans ((interFrame j (by omega) (.inl (by omega)) (.inl (by omega)) (.inl (by omega))).trans
        (heapV j (by omega) (.inl (by omega))))
    have all : BEval R program s (2+(22+(inter+(1+workBase)))) d :=
      .seq save (.seq bind (.seq work (.seq store build)))
    refine ⟨_,words,nodes,root,dict,seen,L',d,?_,wordsCap,nodesCap,all,measured,r54,row,pref,model,spelled,newSize,wide,
      triples,r1,savedB,r50,dt,r57,r58,r59,r60,r62,r63,counterData,(prevFrame _ (.inl rfl)).trans img.logging,?_,?_,finalPattern,
      di.trans (ki.trans wi),doo.trans (ko.trans (wo.trans (vo.trans uo))),scopeD,lowFrame,?_⟩
    · have b : workBase≤55+NativeCompiledParseEdit.duration a none 0 0 unitWidth runSide (tokenRows t P)+10*n := baseTime
      omega
    · exact (savedArg 155 (.inl rfl)).trans len
    · exact (savedArg 156 (.inr rfl)).trans tagWord
    · have hSize : H ≤ V := by
        have h : H ≤ (96+2*H)*U := (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
        unfold V limit NativePermanentEditLayout.inverse NativePermanentEditLayout.start
        omega
      have enough : NativeMeasuredSplice.Enough a := by
        change B'<R ∧ 128≤V ∧ V≤2*V ∧ 2*V+32*V+32≤70*V ∧ 70*V+V+1<R ∧ 2*H+2+1<R
        omega
      exact readable R B' U H y nodes root t P seen L' d enough within measured r54 row spelled
  · have guard : ∀r∈([50] : List ℕ),r< 63 := by simp
    exact ⟨native_save_and_restore_fixed_scale_query_header.2.2.1,native_bind_transient_query_ingress.2.1,
      native_intern_query_letters_with_source_provenance.2,(native_save_and_restore_errata_call_frame.2.2 2 [50] guard).1,
      native_publish_measured_query_base_with_saved_radix.2⟩
