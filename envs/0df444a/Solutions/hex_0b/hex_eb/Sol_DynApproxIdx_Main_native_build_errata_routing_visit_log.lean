-- Prove2me | solution 1 for DynApproxIdx.Main.native_build_errata_routing_visit_log
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T18:32:29.071073+00:00
-- url     : https://prove2.me/submissions/d3c557fe-c1ac-4f4b-8864-dc8a404fc1dd

import Definitions.hex_a5.hex_67.Def_DynApproxIdx_Main_NativeErrataRoutingLog
import Definitions.hex_52.hex_d2.Def_DynApproxIdx_Main_NativeErrataRoutingBuild
import Theorems.hex_97.hex_e5.Thm_DynApproxIdx_Main_native_build_errata_routing_node
import Theorems.hex_b8.hex_54.Thm_DynApproxIdx_Main_native_errata_routing_tree_shape
open DynBrooks DynApproxIdx.Main RangeTree.RAM WeightedGroups NativeErrataWeightSplit NativeErrataRoutingNode NativeErrataRouting NativeErrataRoutingShape
open NativeErrataRoutingBuild SignatureArena NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataRoutingLog (Edge Visits jobs)
set_option maxHeartbeats 4200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem recordRead {R p r : ℕ} (s : NatState) (lo : 128     ≤     p) (max : p+3 < R) (rlo : r < 64) (rp : s.mem r=p)
    (j v : ℕ) (small : j < 3) (word : s.mem (p+j)=v) (fit : v < R) :
    (cell r j).small R s.mem ∧ (cell r j).eval s.mem=v := by
  have addr : (pointer r j).eval s.mem=p+j := by simp [pointer,Expr.eval,Op.nat,rp]
  refine ⟨⟨⟨atReg s rlo (by omega) rp,by change j < R;omega⟩,?_,?_⟩,?_⟩
  · rw [addr];exact Or.inr (by omega)
  · rw [addr,word];exact fit
  · change s.mem ((pointer r j).eval s.mem)=v;rw [addr,word]

private theorem queueLen (qs : List Job) : (data qs).length=3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change (q.1.words++data qs).length=3*(qs.length+1);simp [Task.words,ih];omega
private theorem queueWeight (qs : List Job) : qs.length     ≤     remaining qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change qs.length+1    ≤    2*q.1.count+1+remaining qs;omega
private theorem remainingAppend (xs ys : List Job) : remaining (xs++ys)=remaining xs+remaining ys := by
  simp [remaining]

private theorem leftVal (a b : List ℕ) (i : ℕ) (h : i < a.length) : (a++b)[i]! = a[i]! := by
  have hi : i < (a++b).length := by simp;omega
  rw [getElem!_pos (a++b) i hi,getElem!_pos a i h,List.getElem_append_left h]
private theorem rightVal (a b : List ℕ) (i : ℕ) (h : i < b.length) : (a++b)[a.length+i]! = b[i]! := by
  have hi : a.length+i < (a++b).length := by simp;omega
  rw [getElem!_pos (a++b) (a.length+i) hi,getElem!_pos b i h,List.getElem_append_right (by omega)]
  simp
private theorem arrays {m : ℕ→ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    refine ⟨fun i hi=>?_,fun i hi=>?_⟩
    · have h' : i < (a++b).length := by simp;omega
      exact (h i h').trans (leftVal a b i hi)
    · have h' : a.length+i < (a++b).length := by simp;omega
      rw [Nat.add_assoc];exact (h _ h').trans (rightVal a b i hi)
  · rintro ⟨l,r⟩ i hi
    by_cases h : i < a.length
    · exact (l i h).trans (leftVal a b i h).symm
    · have j : i-a.length < b.length := by simp at hi;omega
      have eq : a.length+(i-a.length)=i := by omega
      rw [←eq,←Nat.add_assoc]
      exact (r _ j).trans (rightVal a b _ j).symm

private theorem pull (R p : ℕ) (t : Task) (s : NatState) (pLo : 128     ≤     p) (pR : p+3 < R)
    (load : s.mem 9=p) (fits : t.low < R ∧ t.count < R ∧ t.node < R) (words : wordsAt s.mem p t.words) :
    ∃ d,BEval R loadTask s 3 d ∧ d.mem 10=t.low ∧ d.mem 11=t.count ∧ d.mem 12=t.node ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠10 → j≠11 → j≠12 → d.mem j=s.mem j := by
  let a:=s.put 10 t.low
  let b:=a.put 11 t.count
  let d:=b.put 12 t.node
  have read0 : s.mem (p+0)=t.low := words 0 (by change 0 < 3;decide)
  have read1 : a.mem (p+1)=t.count := (keep _ _ _ _ (by omega)).trans (words 1 (by change 1 < 3;decide))
  have read2 : b.mem (p+2)=t.node := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (words 2 (by change 2 < 3;decide)))
  have loadA : a.mem 9=p := load
  have loadB : b.mem 9=p := load
  obtain ⟨s0,v0⟩:=recordRead s pLo pR (by decide) load 0 t.low (by decide) read0 fits.1
  obtain ⟨s1,v1⟩:=recordRead a pLo pR (by decide) loadA 1 t.count (by decide) read1 fits.2.1
  obtain ⟨s2,v2⟩:=recordRead b pLo pR (by decide) loadB 2 t.node (by decide) read2 fits.2.2
  refine ⟨d,.seq (setVal s s0 v0) (.seq (setVal a s1 v1) (.seq (setVal b s2 v2) (.skip _))),?_,?_,?_,rfl,rfl,?_⟩
  · simp [d,b,a,NatState.put]
  · simp [d,b,NatState.put]
  · simp [d,NatState.put]
  · exact fun j x y z=>(keep _ _ _ _ z).trans ((keep _ _ _ _ y).trans (keep _ _ _ _ x))

private theorem popRun (R p : ℕ) (s : NatState) (cap : p+3 < R) (eq : s.mem 9=p) :
    BEval R pop s 1 (s.put 9 (p+3)) := by
  exact setVal s ⟨atReg s (by decide) (by omega) eq,by change 3 < R;omega⟩ (by change s.mem 9+3=p+3;rw [eq])

private structure Expansion (start : ℕ) (bs : List Item) (head : Job) where
  header : List ℕ
  children : List Job
  headLen : header.length=4
  size : children.length    ≤    2
  weight : remaining children+1=2*head.1.count+1
  shape : ∀j∈children,Shape start bs j.1 j.2
  subimages : ∀j∈children,Fragment head j
  separate : children.Pairwise (fun a b=>disjoint a.1 b.1)
  cover : ∀p,inside head.1 p → p < head.1.node+4 ∨ ∃j∈children,inside j.1 p
  values : ∀i,i < 4 → (GoalImage head)[i]! = header[i]!
  edge : Edge start bs head children

private theorem spanLength {start bs} {job : Job} (shape : Shape start bs job.1 job.2) :
    (GoalImage job).length=job.1.endAt-job.1.node := by
  have h := native_errata_routing_tree_shape.2.1 start bs job.1 job.2 shape
  have len : (GoalImage job).length=words job.2 := h.2.2.2
  rw [len,h.2.2.1]
  unfold Task.endAt;omega

private theorem nested {start bs} {root a b : Job} (sa : Shape start bs a.1 a.2) (sb : Shape start bs b.1 b.2)
    (pa : Fragment root a) (ab : Fragment a b) : Fragment root b := by
  obtain ⟨floor,top,vals⟩:=pa
  obtain ⟨lo,hi,rel⟩:=ab
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have al:=spanLength sa
  have bl:=spanLength sb
  have h : b.1.node-a.1.node+j < (GoalImage a).length := by omega
  rw [show b.1.node-root.1.node+j=a.1.node-root.1.node+(b.1.node-a.1.node+j) by omega]
  exact (vals _ h).trans (rel _ hj)

private def parentExpansion {start : ℕ} {bs : List Item} (t : Task) (i : ℕ) (hi : i < bs.length) (l r : Tree)
    (split : AtRank start bs t i) (ls : Shape start bs (t.left i) l) (rs : Shape start bs (t.right i) r) :
    Expansion start bs (t,WeightedGroups.Tree.node l bs[i] r) := by
  let a : Job := (t.left i,l)
  let b : Job := (t.right i,r)
  let root : Job := (t,WeightedGroups.Tree.node l bs[i] r)
  let hdr:=t.header i bs[i].1
  have hlen : hdr.length=4 := rfl
  have lo : t.low    ≤    i := split.1
  have iu : i < t.low+t.count := split.2.1
  have shape := native_errata_routing_tree_shape.2.2.2 start bs t i hi l r split ls rs
  have imageEq := shape.1
  have mid := shape.2.1
  have finish := shape.2.2
  change GoalImage root=hdr++GoalImage a++GoalImage b at imageEq
  have middle : a.1.endAt=b.1.node := mid
  have final : b.1.endAt=t.endAt := finish
  have aStart : a.1.node=t.node+4 := rfl
  have aLen : (GoalImage a).length=a.1.endAt-a.1.node := spanLength ls
  have bLen : (GoalImage b).length=b.1.endAt-b.1.node := spanLength rs
  have aExtent : a.1.node+4    ≤    a.1.endAt := by simp [Task.endAt,Task.left,a]
  have bExtent : b.1.node+4    ≤    b.1.endAt := by simp [Task.endAt,Task.right,b]
  refine ⟨hdr,[a,b],hlen,by change 2  ≤  2;omega,?_,?_,?_,?_,?_,?_,.fork t i hi l r split ls rs⟩
  · change (2*(t.left i).count+1+(2*(t.right i).count+1+0))+1=2*t.count+1
    simp [Task.left,Task.right];omega
  · intro j memb
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at memb
    rcases memb with rfl|rfl
    · exact ls
    · exact rs
  · intro j memb
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at memb
    rcases memb with rfl|rfl
    · refine ⟨by change t.node    ≤    a.1.node;omega,by change a.1.endAt    ≤    t.endAt;omega,?_⟩
      intro k hk
      have offs : a.1.node-t.node+k=hdr.length+k := by omega
      change (GoalImage root)[a.1.node-t.node+k]! = _
      rw [offs,imageEq]
      have size : k < (GoalImage a++GoalImage b).length := by simp;omega
      exact (rightVal hdr (GoalImage a++GoalImage b) k size).trans (leftVal (GoalImage a) (GoalImage b) k hk)
    · refine ⟨by change t.node    ≤    b.1.node;omega,by change b.1.endAt    ≤    t.endAt;omega,?_⟩
      intro k hk
      have offs : b.1.node-t.node+k=(hdr++GoalImage a).length+k := by simp only [List.length_append];omega
      change (GoalImage root)[b.1.node-t.node+k]! = _
      rw [offs,imageEq]
      exact rightVal (hdr++GoalImage a) (GoalImage b) k hk
  · refine .cons ?_ (.cons (by simp) .nil)
    intro j hj
    have eq : j=b := by simpa using hj
    rw [eq];exact .inl middle.le
  · intro p hp
    change t.node    ≤    p ∧ p < t.endAt at hp
    by_cases small : p < t.node+4
    · exact .inl small
    · by_cases left : p < a.1.endAt
      · exact .inr ⟨a,by simp,by change a.1.node    ≤    p ∧ p < a.1.endAt;omega⟩
      · exact .inr ⟨b,by simp,by change b.1.node    ≤    p ∧ p < b.1.endAt;omega⟩
  · intro k hk
    change (GoalImage root)[k]! = _
    rw [imageEq]
    exact leftVal hdr _ k (by omega)

private def leafExpansion (start : ℕ) (bs : List Item) (t : Task) (zero : t.count=0) :
    Expansion start bs (t,WeightedGroups.Tree.empty) := by
  refine ⟨[0,0,0,0],[],rfl,by decide,?_,by simp,by simp,.nil,?_,fun _ _=>rfl,.leaf t zero⟩
  · simp [remaining,zero]
  · intro p h
    exact .inl (by simpa [inside,Task.endAt,zero] using h.2)

private theorem unpack {start push bs} {h : Job} {s d : NatState} (shape : Shape start bs h.1 h.2)
    (out : Result start push bs h.1 s d) :
    ∃ e : Expansion start bs h,
      d.mem 13=push+3*e.children.length ∧ wordsAt d.mem h.1.node e.header ∧ wordsAt d.mem push (data e.children) ∧
      ∀j,128    ≤    j → outside h.1.node 4 j → outside push (3*e.children.length) j → d.mem j=s.mem j := by
  obtain ⟨t,tree⟩:=h
  cases shape with
  | leaf t _ zero =>
    obtain ⟨index,count,node⟩:=t
    change count=0 at zero
    subst count
    obtain ⟨ptr,hdr,m⟩:=out.2.2.2.2
    exact ⟨leafExpansion start bs ⟨index,0,node⟩ rfl,by simpa [leafExpansion] using ptr,hdr,
      by simp [leafExpansion,data,wordsAt],fun j lo before _=>m j lo before⟩
  | @fork t l r i hi bound atI sl sr =>
    have zero : t.count≠0 := by
      have a : t.low  ≤  i := atI.1
      have b : i < t.low+t.count := atI.2.1
      omega
    have dataOut : ∃ (j : ℕ) (hj : j < bs.length), AtRank start bs t j ∧
        d.mem 13=push+6 ∧ wordsAt d.mem t.node (t.header j bs[j].1) ∧ wordsAt d.mem push ((t.left j).words++(t.right j).words) ∧
        ∀j,128  ≤  j → outside t.node 4 j → outside push 6 j → d.mem j=s.mem j := by
      have before := out.2.2.2.2
      simpa only [zero,if_false,AtRank,pivot,and_assoc] using before
    obtain ⟨j,hj,onJ,tail,hdr,children,df⟩:=dataOut
    have eq := native_errata_routing_tree_shape.2.2.1 start bs t i j atI onJ
    subst j
    exact ⟨parentExpansion t i hi l r atI sl sr,tail,hdr,children,df⟩

private theorem currentBound {root job : Job} (f : Fragment root job) : job.1.count   ≤   root.1.count := by
  have a:=f.1
  have b:=f.2.1
  unfold Task.endAt at b
  omega
private theorem bucketLength (start : ℕ) (bs : List Item) : (NativeErrataBuckets.records start bs).length=3*bs.length := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih => obtain ⟨k,w⟩:=b;simp [NativeErrataBuckets.records,ih];omega
private theorem wordFrame {a : List ℕ} {p : ℕ} {m n : ℕ→ℕ} (st : wordsAt m p a)
    (frame : ∀i,p   ≤   i → i < p+a.length → n i=m i) : wordsAt n p a := by
  intro i hi;exact (frame _ (by omega) (by omega)).trans (st i hi)
private theorem currentSeparate {t u v : Task} (d : disjoint t u) (lo : t.node   ≤   v.node) (hi : v.endAt   ≤   t.endAt) : disjoint u v :=
  d.elim (fun h=>.inr (hi.trans h)) (fun h=>.inl (h.trans lo))

private theorem extendFrontier (start : ℕ) (bs : List Item) (root h : Job) (qs : List Job)
    (shapeH : Shape start bs h.1 h.2) (fragmentH : Fragment root h) (e : Expansion start bs h)
    (shapes : ∀j∈qs,Shape start bs j.1 j.2) (fragments : ∀j∈qs,Fragment root j)
    (separate : (h::qs).Pairwise (fun a b=>disjoint a.1 b.1)) :
    (∀j∈qs++e.children,Shape start bs j.1 j.2) ∧ (∀j∈qs++e.children,Fragment root j) ∧
      (qs++e.children).Pairwise (fun a b=>disjoint a.1 b.1) := by
  obtain ⟨different,passed⟩:=List.pairwise_cons.mp separate
  refine ⟨?_,?_,List.pairwise_append.mpr ⟨passed,e.separate,?_⟩⟩
  · intro j hj;exact (List.mem_append.mp hj).elim (shapes j) (e.shape j)
  · intro j hj
    exact (List.mem_append.mp hj).elim (fragments j) (fun hc=>nested shapeH (e.shape j hc) fragmentH (e.subimages j hc))
  · intro a ha b hb
    have g:=e.subimages b hb
    exact currentSeparate (different a ha) g.1 g.2.1

private theorem justOne (σ table start base : ℕ) (bs : List Item) (root h : Job) (qs : List Job) (steps : ℕ) (s : NatState)
    (layout : Safe (cap σ) table start base bs root.1) (rootShape : Shape start bs root.1 root.2)
    (st : State table start base bs root steps (h::qs) s) :
    ∃ (cost : ℕ) (d : NatState) (next : List Job),1+cost  ≤  rate root.1 ∧ BEval (cap σ) iteration s cost d ∧
      State table start base bs root (steps+1) next d ∧ remaining next+1=remaining (h::qs) ∧
      (∃ kids, next=qs++kids ∧ Edge start bs h kids) ∧
      (∀ j,base ≤ j → j < base+3*(steps+(h::qs).length) → d.mem j=s.mem j) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128  ≤  j → outside root.1.node (8*root.1.count+4) j →
        outside base (extent root.1) j → d.mem j=s.mem j := by
  obtain ⟨tblLo,tblCap,weights,keys,rootLo,rootCap,queueLo,queueCap,tblRoot,tblQueue,rootQueue⟩:=layout
  obtain ⟨r3,r9,r13⟩:=st.selectors
  let p:=base+3*steps
  let push:=base+3*(steps+(h::qs).length)
  have weight := st.weights
  have pending := queueWeight (h::qs)
  have pushGap : push+6  ≤  base+extent root.1 := by
    change base+3*(steps+(h::qs).length)+6  ≤  base+3*(slots root.1+2)
    omega
  have pullGap : p+3  ≤  push := by simp [p,push];omega
  have readPos : 128  ≤  p := by dsimp [p];omega
  have pushPos : 128  ≤  push := by omega
  have headAt := st.shapes h (List.mem_cons_self)
  have headBounds := (native_errata_routing_tree_shape.2.1 start bs _ _ headAt).1
  have baseHead := st.fragments h (List.mem_cons_self)
  have hLo := baseHead.1
  have hHi := baseHead.2.1
  have hWidth := currentBound baseHead
  have hNodeFit : h.1.node < cap σ := by have a : h.1.node+8*h.1.count+4=h.1.endAt := rfl;omega
  have rootEnd : root.1.node+8*root.1.count+4=root.1.endAt := rfl
  have hEnd : h.1.node+8*h.1.count+4=h.1.endAt := rfl
  have hCut : h.1.low < cap σ ∧ h.1.count < cap σ ∧ h.1.node < cap σ := ⟨by omega,by omega,hNodeFit⟩
  have tblNode : table+3*bs.length  ≤  h.1.node ∨ h.1.node+4  ≤  table :=
    tblRoot.elim (fun z=>.inl (by omega)) (fun z=>.inr (by omega))
  have tblPush : table+3*bs.length  ≤  push ∨ push+6  ≤  table :=
    tblQueue.elim (fun z=>.inl (by dsimp [push];omega)) (fun z=>.inr (by omega))
  have apart : h.1.node+4  ≤  push ∨ push+6  ≤  h.1.node :=
    rootQueue.elim (fun z=>.inl (by dsimp [push];omega)) (fun z=>.inr (by omega))
  have nodeFit : Fit (cap σ) table start push bs h.1 := ⟨tblLo,tblCap,weights,by omega,by omega,pushPos,by omega,headBounds,keys,tblNode,tblPush,apart⟩
  have queue : wordsAt s.mem p (h.1.words++data qs) := st.queue
  obtain ⟨headCells,tailCells⟩:=arrays.mp queue
  obtain ⟨u,prep,u10,u11,u12,ui,uo,uf⟩:=pull (cap σ) p h.1 s readPos (by omega) r9 hCut headCells
  have inputNode : NativeErrataRoutingNode.input table push h.1 u := ⟨(uf _ (by decide) (by decide) (by decide)).trans r3,
    u10,u11,u12,(uf _ (by decide) (by decide) (by decide)).trans r13⟩
  have lowFrame (j : ℕ) (lo : 128  ≤  j) : u.mem j=s.mem j := uf j (by omega) (by omega) (by omega)
  have buf : wordsAt u.mem table (NativeErrataBuckets.records start bs) := wordFrame st.buckets (fun j lo _=>lowFrame j (by omega))
  obtain ⟨n,v,nt,run,result⟩:=native_build_errata_routing_node.1 σ table start push bs h.1 u nodeFit inputNode buf
  obtain ⟨e,tail,header,children,df⟩:=unpack headAt result
  let d:=v.put 9 (p+3)
  let ns:=qs++e.children
  have d13 : d.mem 13=push+3*e.children.length := tail
  have nextHead : d.mem 9=base+3*(steps+1) := by simp [d,NatState.put,p];omega
  have hcur : v.mem 9=p := result.2.2.2.1.trans ((uf _ (by decide) (by decide) (by decide)).trans r9)
  have stepOut : BEval (cap σ) pop v 1 d := popRun _ _ _ (by omega) hcur
  have time : 1+(3+(n+1))  ≤  rate root.1 := by
    have clog : Nat.clog 2 (h.1.count+1)  ≤  Nat.clog 2 (root.1.count+1) := Nat.clog_mono_right 2 (by omega)
    unfold rate;omega
  have protect (j : ℕ) (lo : 128  ≤  j) (node : outside h.1.node 4 j) (q : outside push (3*e.children.length) j) : d.mem j=s.mem j :=
    (keep _ _ _ _ (by omega)).trans ((df j lo node q).trans (lowFrame j lo))
  have keptOut (j : ℕ) (lo : 128  ≤  j) (node : outside root.1.node (8*root.1.count+4) j) (wq : outside base (extent root.1) j) : d.mem j=s.mem j := by
    have childCount := e.size
    exact protect j lo (node.elim (fun x=>.inl (by omega)) (fun x=>.inr (by omega)))
      (wq.elim (fun x=>.inl (by dsimp [push];omega)) (fun x=>.inr (by omega)))
  have safeTable (j : ℕ) (lo : table  ≤  j) (hi : j < table+3*bs.length) : d.mem j=s.mem j :=
    protect j (by omega) (tblNode.elim (fun x=>.inl (by omega)) (fun x=>.inr (by omega)))
      (tblPush.elim (fun x=>.inl (by omega)) (fun x=>.inr (by have a:=e.size;omega)))
  have oldQueue (j : ℕ) (loBase : base ≤ j) (hi : j < push) : d.mem j=s.mem j := by
    have sep : outside h.1.node 4 j := rootQueue.elim (fun x=>.inr (by omega)) (fun x=>.inl (by omega))
    exact protect j (by omega) sep (.inl hi)
  have splitEnd : p+3+(data qs).length=push := by rw [queueLen];simp [p,push];omega
  have rest : wordsAt d.mem (p+3) (data qs) := wordFrame (by simpa [Task.words] using tailCells)
    (fun j lo hi=>oldQueue j (by dsimp [p] at lo;omega) (by omega))
  have newWords : wordsAt d.mem (p+3) (data ns) := by
    have extra : wordsAt d.mem push (data e.children) := wordFrame children (fun j a _=>keep _ _ _ _ (by omega))
    change wordsAt d.mem (p+3) (data (qs++e.children))
    rw [show data (qs++e.children)=data qs++data e.children by simp [data]]
    exact arrays.mpr ⟨rest,splitEnd ▸ extra⟩
  have newWeight : remaining ns+1=remaining (h::qs) := by
    have d := e.weight
    change remaining (qs++e.children)+1=2*h.1.count+1+remaining qs
    rw [remainingAppend];omega
  obtain ⟨newShapes,fragments,separate⟩:=extendFrontier start bs root h qs headAt baseHead e
    (fun j hj=>st.shapes j (List.mem_cons_of_mem _ hj)) (fun j hj=>st.fragments j (List.mem_cons_of_mem _ hj)) st.separation
  have newTable : d.mem 3=table := result.2.2.1.trans ((uf _ (by decide) (by decide) (by decide)).trans r3)
  have newTail : d.mem 13=base+3*(steps+1+ns.length) := by rw [d13];simp [push,ns];omega
  have rootLen := spanLength rootShape
  have headLen := spanLength headAt
  have nowWritten (i : ℕ) (hi : i < (GoalImage root).length) (seems : ∀j∈ns,¬inside j.1 (root.1.node+i)) :
      d.mem (root.1.node+i)=(GoalImage root)[i]! := by
    let j:=root.1.node+i
    have alo : 128  ≤  j := by dsimp [j];omega
    have aj : j < root.1.endAt := by dsimp [j];omega
    by_cases inHead : inside h.1 j
    · rcases e.cover j inHead with head|⟨kid,km,kh⟩
      · let k:=j-h.1.node
        have hfloor := inHead.1
        have small : k < 4 := by dsimp [k];omega
        have given : k < e.header.length := by rw [e.headLen];exact small
        have embedded : h.1.node+k=j := by dsimp [k];omega
        have hit : i=h.1.node-root.1.node+k := by dsimp [j] at embedded;omega
        have room : k < (GoalImage h).length := by dsimp [k];omega
        calc
          d.mem (root.1.node+i) = v.mem j := keep _ _ _ _ (by omega)
          _ = e.header[k]! := by rw [←embedded];exact header k given
          _ = (GoalImage h)[k]! := (e.values k small).symm
          _ = (GoalImage root)[i]! := by rw [hit];exact (baseHead.2.2 _ room).symm
      · exact False.elim (seems kid (List.mem_append_right _ km) kh)
    · have border : outside h.1.node 4 j := by
        unfold inside at inHead;push Not at inHead
        unfold outside;omega
      have qoutside : outside push (3*e.children.length) j :=
        rootQueue.elim (fun z=>.inl (by dsimp [push];omega)) (fun z=>.inr (by have x:=e.size;omega))
      have was : ∀ a∈h::qs,¬inside a.1 j := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact inHead
        · exact seems a (List.mem_append_left _ ha)
      exact (protect j alo border qoutside).trans (st.written i hi was)
  refine ⟨3+(n+1),d,ns,time,.seq prep (.seq run stepOut),?_,newWeight,⟨e.children,rfl,e.edge⟩,oldQueue,
    result.1.symm.trans ui,result.2.1.symm.trans uo,keptOut⟩
  refine ⟨⟨newTable,nextHead,newTail⟩,wordFrame st.buckets (fun j lo hi=>safeTable j lo (by rw [bucketLength] at hi;exact hi)),?_,?_,
    newShapes,fragments,separate,nowWritten⟩
  · have eq : p+3=base+3*(steps+1) := by dsimp [p];omega
    rwa [eq] at newWords
  · omega

private theorem execute (σ table start base : ℕ) (bs : List Item) (root : Job) (qs : List Job) (steps : ℕ) (s : NatState)
    (layout : Safe (cap σ) table start base bs root.1) (shape : Shape start bs root.1 root.2)
    (st : State table start base bs root steps qs s) :
    ∃ (cost : ℕ) (d : NatState) (log : List Job),cost  ≤  1+rate root.1*remaining qs ∧ BEval (cap σ) NativeErrataRoutingBuild.program s cost d ∧
      wordsAt d.mem root.1.node (GoalImage root) ∧ d.mem 9=d.mem 13 ∧
      Visits start bs qs log ∧ log.length=remaining qs ∧ wordsAt d.mem (base+3*steps) (data log) ∧
      (∀j∈log,Shape start bs j.1 j.2) ∧
      (∀ j,base ≤ j → j < base+3*steps → d.mem j=s.mem j) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,128  ≤  i → outside root.1.node (8*root.1.count+4) i → outside base (extent root.1) i → d.mem i=s.mem i := by
  have queueCap : base+extent root.1 < cap σ := layout.2.2.2.2.2.2.2.1
  have budget := st.weights
  have qsize := queueWeight qs
  obtain ⟨_,head,tail⟩:=st.selectors
  have max : base+3*(steps+qs.length) < cap σ := by unfold extent at queueCap;omega
  have test : (reg 9).small (cap σ) s.mem ∧ (reg 13).small (cap σ) s.mem :=
    ⟨atReg _ (by decide) (by omega) head,atReg _ (by decide) max tail⟩
  cases qs with
  | nil =>
    have eq : s.mem 9=s.mem 13 := by rw [head,tail];simp
    have run : BEval (cap σ) NativeErrataRoutingBuild.program s 1 s := .stop test (by change s.mem 13  ≤  s.mem 9;omega)
    refine ⟨1,s,[],by omega,run,?_,eq,.done,rfl,by simp [data,wordsAt],by simp,fun _ _ _=>rfl,rfl,rfl,fun _ _ _ _=>rfl⟩
    intro i hi
    exact st.written i hi (by simp)
  | cons h qs =>
    have positive : (reg 9).eval s.mem < (reg 13).eval s.mem := by
      change s.mem 9 < s.mem 13;rw [head,tail];simp
    obtain ⟨n,u,us,nt,run,ready,weight,⟨kids,rel,edge⟩,queue,ii,oo,frame⟩:=justOne σ table start base bs root h qs steps s layout shape st
    obtain ⟨m,d,log,mt,rest,tree,cursor,trace,count,stored,allShapes,old,di,doo,final⟩:=execute σ table start base bs root us (steps+1) u layout shape ready
    have visit : Visits start bs (h::qs) (h::log) := .step h qs kids log edge (rel ▸ trace)
    have pWord : wordsAt s.mem (base+3*steps) (h.1.words++data qs) := st.queue
    have oldHead : wordsAt d.mem (base+3*steps) h.1.words := by
      apply wordFrame (arrays.mp pWord).1
      intro j lo hi
      have low := layout.2.2.2.2.2.2.1
      have size : h.1.words.length=3 := rfl
      exact (old j (by omega) (by omega)).trans (queue j (by omega) (by simp;omega))
    have storedAll : wordsAt d.mem (base+3*steps) (data (h::log)) := by
      change wordsAt d.mem (base+3*steps) (h.1.words++data log)
      exact arrays.mpr ⟨oldHead,by simpa only [show h.1.words.length=3 from rfl,show base+3*steps+3=base+3*(steps+1) by omega] using stored⟩
    refine ⟨1+n+m,d,h::log,?_,.more test positive run rest,tree,cursor,visit,?_,storedAll,?_,?_,di.trans ii,doo.trans oo,?_⟩
    · rw [←weight,Nat.mul_add,Nat.mul_one];omega
    · rw [List.length_cons,count,weight]
    · intro j mem
      rcases List.mem_cons.mp mem with same | inLog
      · subst j
        exact st.shapes h (List.mem_cons_self ..)
      · exact allShapes j inLog
    · intro j lo hi
      exact (old j lo (by omega)).trans (queue j lo (by simp;omega))
    · exact fun i lo out0 out1=>(final i lo out0 out1).trans (frame i lo out0 out1)
termination_by remaining qs
decreasing_by omega

private theorem insideRoot (t : Task) (i : ℕ) (len : i < t.endAt-t.node) : inside t (t.node+i) :=
  ⟨by omega,by omega⟩

private theorem queueSeed (R base n p : ℕ) (s : NatState) (floor : 128  ≤  base) (room : base+3 < R) (nFit : n < R) (pFit : p < R)
    (r9 : s.mem 9=base) (r11 : s.mem 11=n) (r12 : s.mem 12=p) :
    ∃ d,BEval R seed s 4 d ∧ d.mem 9=base ∧ d.mem 13=base+3 ∧ wordsAt d.mem base [0,n,p] ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠13 → outside base 3 j → d.mem j=s.mem j := by
  let a:=s.put base 0
  let b:=a.put (base+1) n
  let c:=b.put (base+2) p
  let d:=c.put 13 (base+3)
  have store (u : NatState) (j v : ℕ) (e : Expr) (ord : j < 3) (at_ : u.mem 9=base) (sm : e.small R u.mem) (ev : e.eval u.mem=v) :
      BEval R (.store (pointer 9 j) e) u 1 (u.put (base+j) v) := by
    have addr : (pointer 9 j).eval u.mem=base+j := by simp [pointer,Expr.eval,Op.nat,at_]
    have extent : Outside 64 ((pointer 9 j).eval u.mem) := by rw [addr];exact Or.inr (by omega)
    rw [←addr,←ev]
    exact .store ⟨atReg u (by decide) (by omega) at_,by change j < R;omega⟩ extent sm
  have a9 : a.mem 9=base := (keep _ _ _ _ (by omega)).trans r9
  have a11 : a.mem 11=n := (keep _ _ _ _ (by omega)).trans r11
  have b9 : b.mem 9=base := (keep _ _ _ _ (by omega)).trans a9
  have b12 : b.mem 12=p := (keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans r12)
  have c9 : c.mem 9=base := (keep _ _ _ _ (by omega)).trans b9
  have t0 : BEval R (.store (pointer 9 0) 0) s 1 a := store s 0 0 0 (by decide) r9 (by change 0 < R;omega) rfl
  have t1 : BEval R (.store (pointer 9 1) (reg 11)) a 1 b := store a 1 n (reg 11) (by decide) a9 (atReg a (by decide) nFit a11) a11
  have t2 : BEval R (.store (pointer 9 2) (reg 12)) b 1 c := store b 2 p (reg 12) (by decide) b9 (atReg b (by decide) pFit b12) b12
  have t3 : BEval R (.set 13 (reg 9+3)) c 1 d := setVal c ⟨atReg c (by decide) (by omega) c9,by change 3 < R;omega⟩
    (by change c.mem 9+3=base+3;rw [c9])
  refine ⟨d,.seq (.seq t0 (.seq t1 (.seq t2 (.skip _)))) t3,(keep _ _ _ _ (by decide)).trans c9,by simp [d,NatState.put],?_,rfl,rfl,?_⟩
  · intro j hj
    have range : j < 3 := hj
    interval_cases j
    · rw [show base+0=base by omega,keep c 13 _ base (by omega),keep b (base+2) _ base (by omega),keep a (base+1) _ base (by omega)]
      simp [a,NatState.put]
    · rw [keep c 13 _ (base+1) (by omega),keep b (base+2) _ (base+1) (by omega)];simp [b,NatState.put]
    · rw [keep c 13 _ (base+2) (by omega)];simp [c,NatState.put]
  · intro j outsideReg f
    unfold outside at f
    exact (keep _ _ _ _ outsideReg).trans ((keep _ _ _ _ (by omega)).trans ((keep _ _ _ _ (by omega)).trans (keep _ _ _ _ (by omega))))

private theorem seedRoom : seed.room := by dsimp [seed,emitFields,pointer,Cmd.room,Expr.need];decide
private theorem loopRoom : NativeErrataRoutingBuild.program.room := by
  change (65  ≤  128 ∧ 66  ≤  128) ∧ loadTask.room ∧ NativeErrataRoutingNode.step.room ∧ pop.room
  refine ⟨by decide,?_,native_build_errata_routing_node.2,?_⟩
  · dsimp [loadTask,cmds,cell,pointer,Cmd.room,Expr.need];decide
  · dsimp [pop,Cmd.room,Expr.need];decide

private theorem edgeJobs {start bs h ch} (edge : Edge start bs h ch) :
    jobs h.1 h.2=h::ch.flatMap (fun x=>jobs x.1 x.2) := by
  cases edge with
  | leaf t zero => rfl
  | fork t i hi l r pivot left right =>
    have facts:=native_errata_routing_tree_shape.2.1 start bs (t.left i) l left
    have lengthEq : (WeightedGroups.contents l).length=(t.left i).count := by
      rw [facts.2.1]
      unfold NativeErrataRoutingShape.segment
      rw [List.length_take,List.length_drop]
      have b:=facts.1
      omega
    have where_ : t.low+(WeightedGroups.contents l).length=i := by
      rw [lengthEq]
      have bound:=pivot.1
      change t.low+(i-t.low)=i
      omega
    rw [jobs,where_]
    simp

private theorem coversJobs {start bs pending log} (visits : Visits start bs pending log) :
    log.Perm (pending.flatMap (fun x=>jobs x.1 x.2)) := by
  induction visits with
  | done => exact .nil
  | step h qs children log edge rest ih =>
    rw [List.flatMap_append] at ih
    rw [List.flatMap_cons,edgeJobs edge,List.cons_append]
    exact .cons h (ih.trans List.perm_append_comm)

private theorem seededBuild (σ table start base node : ℕ) (bs : List Item) (s : NatState)
    (layout : Safe (cap σ) table start base bs (rootTask bs node))
    (buckets : wordsAt s.mem table (NativeErrataBuckets.records start bs)) (r3 : s.mem 3=table) (r9 : s.mem 9=base)
    (r11 : s.mem 11=bs.length) (r12 : s.mem 12=node) :
    let t:=rootTask bs node
    ∃ (cost : ℕ) (d : NatState) (log : List Job),cost  ≤  5+rate t*slots t ∧ BEval (cap σ) full s cost d ∧
      wordsAt d.mem node (image node (target bs)) ∧ d.mem 9=d.mem 13 ∧ Visits start bs [(t,target bs)] log ∧ log.length=slots t ∧ log.Perm (jobs t (target bs)) ∧
      wordsAt d.mem base (data log) ∧ (∀j∈log,Shape start bs j.1 j.2) ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀i,128  ≤  i → outside node (8*bs.length+4) i → outside base (extent t) i → d.mem i=s.mem i := by
  dsimp only
  let root : Job := (rootTask bs node,target bs)
  have layout0 := layout
  obtain ⟨tableLo,tableFit,_,keys,nodeLo,nodeCap,queueLo,queueCap,_,tableQueue,_⟩:=layout
  change base+extent root.1 < cap σ at queueCap
  change table+3*bs.length ≤ base ∨ base+extent root.1 ≤ table at tableQueue
  have queueGap : base+3 ≤ base+extent root.1 := by unfold extent;omega
  have nodeFit : node < cap σ := by change node+8*bs.length+4 < cap σ at nodeCap;omega
  obtain ⟨u,prep,u9,u13,queue,ui,uo,frame⟩:=queueSeed (cap σ) base bs.length node s queueLo (by omega) (by omega) nodeFit r9 r11 r12
  have shape : Shape start bs root.1 root.2 := by
    have hs : NativeErrataRoutingShape.segment bs root.1=bs := by simp [NativeErrataRoutingShape.segment,root,rootTask]
    have b := native_errata_routing_tree_shape.1 start bs root.1 (Nat.log 2 (mass bs)+1) (by simp [root,rootTask])
      (fun a ha=>(keys a ha).2) (by rw [hs];exact Nat.lt_pow_succ_log_self (by decide) _)
    rwa [hs] at b
  have imageSpan := spanLength shape
  have gap (j : ℕ) (lo : table ≤ j) (hi : j < table+(NativeErrataBuckets.records start bs).length) : u.mem j=s.mem j := by
    rw [bucketLength] at hi
    exact frame j (by omega) (tableQueue.elim (fun h=>.inl (by omega)) (fun h=>.inr (by omega)))
  have st : State table start base bs root 0 [root] u := by
    refine ⟨⟨(frame _ (by decide) (.inl (by omega))).trans r3,by simpa using u9,by simpa using u13⟩,
      wordFrame buckets gap,?_,?_,?_,?_,.cons (by simp) .nil,?_⟩
    · simpa [root,data,rootTask,Task.words] using queue
    · simp [remaining,slots]
    · intro j hj
      have eq : j=root := by simpa using hj
      rwa [eq]
    · intro j hj
      have eq : j=root := by simpa using hj
      rw [eq];exact ⟨le_rfl,le_rfl,fun _ _=>by simp⟩
    · intro i hi h
      exact False.elim (h root (by simp) (insideRoot _ i (imageSpan ▸ hi)))
  obtain ⟨n,d,log,nt,run,words,done,trace,countLog,logWords,allShapes,_,di,doo,after⟩:=execute σ table start base bs root [root] 0 u layout0 shape st
  have count : remaining [root]=slots root.1 := by simp [remaining,slots]
  rw [count] at nt
  change n ≤ 1+rate (rootTask bs node)*slots (rootTask bs node) at nt
  refine ⟨4+n,d,log,by omega,.seq prep run,words,done,trace,countLog.trans count,by simpa using coversJobs trace,by simpa using logWords,allShapes,
    di.trans ui,doo.trans uo,?_⟩
  intro j lo out0 out1
  change outside base (extent root.1) j at out1
  exact (after j lo out0 out1).trans (frame j (by omega) (out1.elim (fun h=>.inl h) (fun h=>.inr (by omega))))


theorem solution : NativeErrataRoutingLog.Spec := by
  exact ⟨seededBuild,seedRoom,loopRoom⟩
