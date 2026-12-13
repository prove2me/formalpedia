-- Prove2me | Definitions.hex_03.hex_9b.Def_DSubmissionAdaptiveNativeFreeQueryMixingRAM
-- name    : DSubmissionAdaptiveNativeFreeQueryMixingRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:15:09.14058+00:00
-- url     : https://prove2.me/theorems/039b3bc2-6d8c-5c58-bc4f-76ad1b12ef76
-- title:
--   D module Submission.AdaptiveNative.FreeQueryMixingRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_64.hex_48.Def_DSubmissionAdaptiveNativeFlatLabelConvolutionRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Query mixing inside a free rectangle

One-based ranks select prepared ingress rows. Each occupied query and destination
grade row performs one signed source scatter, one strided label convolution and
one signed transposed destination gather. The query images are stored before the
scalar summation that produces the label-major destination bank.
-/

namespace AdaptiveDFT.FreeQueryMixingRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open MiddleGradeInjectionRAM (Bank Data Rectangular)
noncomputable section

abbrev Row := a (c .left)
abbrev Chart := a (p w w)
abbrev Routes := a Chart
abbrev Query := p (a w) (p Routes Routes)
abbrev Header := p (p w w) w
abbrev Input := p Header (p (a sc) (p (a Query) (Bank .left)))
abbrev Edge := p Header (p (a sc) (p (p Routes Routes) (Bank .left)))
abbrev Post := p Edge Row
def physical (ell V B : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data) : Input.T :=
  (((ell,V),B),spec,qs,X)
def packet (ell V rank : ℕ) (spec : Tape ℂ) (S D : Routes.T) (X : Data) : Edge.T :=
  (((ell,V),rank),spec,(S,D),X)

def fst {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .fst)
def snd {s u v : Ty} (x : Prog false s (p u v)) := Code.comp x (.atom .snd)
def get {s u : Ty} (x : Prog false s (a u)) (i : Prog false s w) := Code.comp (.fork x i) (.atom .look)
def len {s u : Ty} (x : Prog false s (a u)) := Code.comp x (.atom .len)
def op {s : Ty} (f : NOp) (x y : Prog false s w) := Code.comp (.fork x y) (.atom (.int f))
def signed {s : Ty} (flip : Prog false s w) (v : Prog false s (c .left)) : Prog false s (c .left) :=
  .ifz flip v (.comp (.fork (.atom (.cz .left)) v) (.atom (.sub .left)))

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))
theorem array {s t : Ty} {f : Prog false s w} {g : Prog false (p s w) t}
    {x : s.T} {ys : ℕ → t.T} {n k cap : ℕ} {W : ℕ → ℕ} (hn : n ≤ cap)
    (hf : (run f x).OK n k cap) (hg : ∀ i<n, (run g (x,i)).OK (ys i) (W i) cap) :
    (run (f.tab g) x).OK (Tape.tab n ys) (k+3+4*n+∑ i ∈ range n,W i) cap := by
  have ht := Bill.tab_ok W n cap t.blank hn hg
  have hh := (hf.pass (f:=fun l => Bill.tab l t.blank (fun i => run g (x,i))) ht).pay (t:=1) (Nat.zero_le cap)
  exact hh.mono (by simp [sum_add_distrib]; omega) le_rfl

def width : Prog false Edge w := snd (fst (.atom .fst))
def span : Prog false Edge w := op .mul (len (fst (.atom .snd))) width
def maps (dst : Bool) : Prog false Edge Routes :=
  let sd := fst (snd (.atom .snd))
  if dst then snd sd else fst sd
def entry {s : Ty} (E : Prog false s Edge) (i : Prog false s w) (dst : Bool) : Prog false s (p w w) :=
  let V := E.comp width
  get (get (E.comp (maps dst)) (op .div i V)) (op .mod i V)
def addr {s : Ty} (E : Prog false s Edge) (i : Prog false s w) (dst : Bool) : Prog false s w :=
  let V := E.comp width
  op .add (op .mul (op .div i V) V) (fst (entry E i dst))

def pushCell : Prog false (p Edge w) (p w (c .left)) :=
  let E := .atom .fst
  let i := .atom .snd
  let V := E.comp width
  let label := op .div i V
  let r := op .sub (snd (fst E)) (.atom (.lit 1))
  let X := snd (snd (snd E))
  let value := get (get (get X label) r) (op .mod i V)
  .fork (addr E i false) (signed (snd (entry E i false)) value)
def push : Prog false Edge Row := .sow span span pushCell
def args : Prog false Edge (FlatLabelConvolutionRAM.Input .left) :=
  .fork (fst (.atom .fst)) (.fork (fst (.atom .snd)) push)
def mixPost : Prog false Edge Post := .fork (.atom .id) (args.comp (FlatLabelConvolutionRAM.mix .left))
def pullCell : Prog false (p Post w) (c .left) :=
  let E := fst (.atom .fst)
  let i := .atom .snd
  signed (snd (entry E i true)) (get (snd (.atom .fst)) (addr E i true))
def pull : Prog false Post Row := .tab (.comp (.atom .fst) span) pullCell
def emptyRow : Prog false Edge Row := .tab (.atom (.lit 0)) (.atom (.cz .left))
def edge : Prog false Edge Row := .ifz (snd (.atom .fst)) emptyRow (mixPost.comp pull)

def chartAt (M : Routes.T) (l x : ℕ) := (M.look l (Tape.empty _)).look x (0,0)
def signedValue (flip : ℕ) (value : ℂ) := if flip=0 then value else -value
def valueAt (X : Data) (l r x : ℕ) := ((X.look l (Tape.empty _)).look r (Tape.empty _)).look x 0
def written (V rank : ℕ) (S : Routes.T) (X : Data) (i : ℕ) :=
  let e := chartAt S (i/V) (i%V)
  ((i/V)*V+e.1,signedValue e.2 (valueAt X (i/V) (rank-1) (i%V)))
def packed (H V rank : ℕ) (S : Routes.T) (X : Data) := Tape.sow (H*V) (H*V) 0 (written V rank S X)
def readBack (V : ℕ) (D : Routes.T) (Y : Tape ℂ) (i : ℕ) :=
  let e := chartAt D (i/V) (i%V)
  signedValue e.2 (Y.look ((i/V)*V+e.1) 0)
def edgeImage (ell V rank : ℕ) (spec : Tape ℂ) (S D : Routes.T) (X : Data) : Tape ℂ :=
  if rank=0 then Tape.tab 0 fun _ => 0 else
    Tape.tab (spec.len*V) (readBack V D (FlatLabelConvolutionRAM.result ell V spec (packed spec.len V rank S X)))
def Bounded (H V : ℕ) (M : Routes.T) := ∀ l<H, ∀ x<V, (chartAt M l x).1<V

theorem address_bounds (H V i : ℕ) (M : Routes.T) (hm : Bounded H V M) (hi : i<H*V) :
    i/V ≤ H*V ∧ i%V ≤ H*V ∧ i/V*V ≤ H*V ∧ i/V*V+(chartAt M (i/V) (i%V)).1 ≤ H*V := by
  have hv : 0<V := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hi)
  have hl : i/V < H := (Nat.div_lt_iff_lt_mul hv).2 hi
  have hx := Nat.mod_lt i hv
  have ht := hm _ hl _ hx
  have hb := Nat.mul_le_mul_right V (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at hb
  have hdiv := Nat.div_le_self i V
  have hmod := Nat.mod_le i V
  exact ⟨by omega,by omega,by omega,(Nat.add_le_add_left (Nat.le_of_lt ht) _).trans hb⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem occupied_ok (ell V rank : ℕ) (spec : Tape ℂ) (S D : Routes.T) (X : Data)
    (cap : ℕ) (hs : Bounded spec.len V S) (hd : Bounded spec.len V D)
    (hcap : spec.len+2*(spec.len*V)+V*2^ell+rank+ell+5 ≤ cap) :
    let E := packet ell V rank spec S D X
    let P := packed spec.len V rank S X
    let Y := FlatLabelConvolutionRAM.result ell V spec P
    (run (mixPost.comp pull) E).OK (Tape.tab (spec.len*V) (readBack V D Y))
      (1000*(spec.len*V+1)*(ell+1)) cap := by
  intro E P Y
  let N := spec.len*V
  have hn : N≤cap := by dsimp [N]; omega
  have hh : spec.len≤cap := by omega
  have hlen : (run span E).OK N 16 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [span,width,len,fst,snd,op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,E,packet,N,hn,hh]
  have hw (i : ℕ) (hi : i<N) : (run pushCell (E,i)).OK (written V rank S X i) 255 cap := by
    obtain ⟨h1,h2,h3,h4⟩ := address_bounds spec.len V i S hs hi
    unfold chartAt at h4
    have h5 : rank-1≤cap := by omega
    by_cases hz : (chartAt S (i/V) (i%V)).2=0 <;>
      refine ⟨?_,?_,?_,?_⟩ <;>
      simp [pushCell,signed,addr,entry,width,maps,get,op,fst,snd,Code.run,Atom.run,NOp.run,Ty.blank,
        Bill.one,Bill.word,Bill.pass,Bill.pay,E,packet,written,valueAt,signedValue,chartAt] at hz ⊢ <;>
      simp [hz] <;> omega
  have hsow := Bill.native_sow_ok (fun _ => 255) N N cap (0:ℂ) hn hn hw
  have hp : (run push E).OK P (290*(N+1)) cap := ((hlen.pass (f:=fun n => (run span E).pass
    (fun k => Bill.sow n k 0 (fun i => run pushCell (E,i)))) (hlen.pass hsow)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hdim : (run (fst (.atom .fst) : Prog false Edge (p w w)) E).OK (ell,V) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hspec : (run (fst (.atom .snd) : Prog false Edge (a sc)) E).OK spec 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hP : P.len=N := by simp [P,packed,N]
  have hm := (FlatLabelConvolutionRAM.mix_ok .left ell V spec P).mono le_rfl (show _ ≤ cap by rw [hP]; dsimp [N]; omega)
  have post := pair (f:=(.atom .id : Prog false Edge Edge)) (x:=E) (Bill.one_ok E cap) (seq (pair hdim (pair hspec hp)) hm)
  have hread (i : ℕ) (hi : i<N) : (run pullCell ((E,Y),i)).OK (readBack V D Y i) 220 cap := by
    obtain ⟨h1,h2,h3,h4⟩ := address_bounds spec.len V i D hd hi
    unfold chartAt at h4
    by_cases hz : (chartAt D (i/V) (i%V)).2=0 <;>
      refine ⟨?_,?_,?_,?_⟩ <;>
      simp [pullCell,signed,addr,entry,width,maps,get,op,fst,snd,Code.run,Atom.run,NOp.run,Ty.blank,
        Bill.one,Bill.word,Bill.pass,Bill.pay,E,packet,readBack,signedValue,chartAt] at hz ⊢ <;>
      simp [hz] <;> omega
  have last := array hn (seq (f:=(.atom .fst : Prog false Post Edge)) (x:=(E,Y)) (Bill.one_ok E cap) hlen) hread
  exact (seq post last).mono (by simp [hP,N]; ring_nf; omega) le_rfl

def edgeWork (ell H V rank : ℕ) := if rank=0 then 15 else 1000*(H*V+1)*(ell+1)+4

theorem edge_ok (ell V rank : ℕ) (spec : Tape ℂ) (S D : Routes.T) (X : Data)
    (cap : ℕ) (hs : Bounded spec.len V S) (hd : Bounded spec.len V D)
    (hcap : spec.len+2*(spec.len*V)+V*2^ell+rank+ell+5 ≤ cap) :
    (run edge (packet ell V rank spec S D X)).OK (edgeImage ell V rank spec S D X)
      (edgeWork ell spec.len V rank) cap := by
  let E := packet ell V rank spec S D X
  have htest : (run (snd (.atom .fst) : Prog false Edge w) E).OK rank 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  by_cases hz : rank=0
  · have he : (run emptyRow E).OK (Tape.tab 0 fun _ => (0:ℂ)) 10 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [emptyRow,Code.run,Atom.run,Bill.word,Bill.tab,Bill.sow,Bill.steps,Bill.one,Bill.pass,Bill.pay,Ty.blank]
    apply ((htest.pass (f:=fun z => if z=0 then run emptyRow E else run (mixPost.comp pull) E)
      (by simpa [hz,edgeImage] using he)).pay (t:=1) (Nat.zero_le cap)).mono
    · simp [edgeWork,hz]
    · rfl
  · have he := occupied_ok ell V rank spec S D X cap hs hd hcap
    exact (htest.pass (f:=fun z => if z=0 then run emptyRow E else run (mixPost.comp pull) E)
      (by simpa [edgeImage,hz] using he)).pay (t:=1) (Nat.zero_le cap) |>.mono (by simp [edgeWork,hz]; omega) le_rfl

abbrev Pieces := a (a Row)
abbrev Gather := p (p (p w w) w) Pieces
abbrev Label := p Gather w
abbrev Grade := p Label w
abbrev Cell := p Grade w
abbrev Step := p Cell (p w (c .left))

def queryAt (qs : Tape Query.T) (j : ℕ) := qs.look j Query.blank
def Valid (H V B R : ℕ) (qs : Tape Query.T) := ∀ j<qs.len,
  Bounded H V (queryAt qs j).2.1 ∧ Bounded H V (queryAt qs j).2.2 ∧ ∀ r<B, (queryAt qs j).1.look r 0 ≤ R
def Enough (ell H V B Q R cap : ℕ) := H+2*(H*V)+V*2^ell+R+ell+B+Q+V+6 ≤ cap
def Work (ell H V B Q : ℕ) := 1800*(H+1)*(B+1)*(V+1)*(Q+1)*(ell+1)
def edgeAt (ell V : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data) (j r : ℕ) :=
  let q := queryAt qs j
  edgeImage ell V (q.1.look r 0) spec q.2.1 q.2.2 X
def prepared (ell V B : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data) : Pieces.T :=
  Tape.tab qs.len fun j => Tape.tab B fun r => edgeAt ell V spec qs X j r
def sumTo (V : ℕ) (Z : Pieces.T) (l r x k : ℕ) :=
  ∑ j ∈ range k, ((Z.look j (Tape.empty _)).look r (Tape.empty _)).look (l*V+x) 0
def image (ell V B : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data) : Data :=
  let Z := prepared ell V B spec qs X
  Tape.tab spec.len fun l => Tape.tab B fun r => Tape.tab V fun x => sumTo V Z l r x qs.len

theorem image_rectangular (ell V B : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data) :
    Rectangular spec.len B V (image ell V B spec qs X) := by
  refine ⟨rfl,fun l hl => ⟨?_,fun r hr => ?_⟩⟩ <;> simp_all [image,Tape.look_tab]

def queries : Prog false Input (a Query) := fst (snd (.atom .snd))
def pickQuery : Prog false (p Input w) Query := get (.comp (.atom .fst) queries) (.atom .snd)
def pickEdge : Prog false (p (p Input w) w) Edge :=
  let A := fst (.atom .fst)
  let q := Code.comp (.atom .fst) pickQuery
  .fork (.fork (fst (fst A)) (get (fst q) (.atom .snd))) (.fork (fst (snd A)) (.fork (snd q) (snd (snd (snd A)))))
def atQuery : Prog false (p Input w) (a Row) :=
  .tab (snd (fst (.atom .fst))) (pickEdge.comp edge)
def prepare : Prog false Input Pieces := .tab (len queries) atQuery
def setup : Prog false Input Gather :=
  .fork (.fork (.fork (len (fst (.atom .snd))) (snd (fst (.atom .fst)))) (snd (.atom .fst))) prepare

def readPiece : Prog false Step (c .left) :=
  let C := .atom .fst
  let G := fst (fst (fst C))
  let l := snd (fst (fst C))
  let r := snd (fst C)
  let x := snd C
  let V := snd (fst (fst G))
  get (get (get (snd G) (fst (.atom .snd))) r) (op .add (op .mul l V) x)
def addPiece : Prog false Step (c .left) :=
  .comp (.fork (snd (.atom .snd)) readPiece) (.atom (.add .left))
def sumCell : Prog false Cell (c .left) :=
  .loop (len (snd (fst (fst (.atom .fst))))) (.atom (.cz .left)) addPiece
def getRow : Prog false Grade Row := .tab (snd (fst (fst (fst (.atom .fst))))) sumCell
def getLabel : Prog false Label (a Row) := .tab (snd (fst (.atom .fst))) getRow
def gather : Prog false Gather (Bank .left) := .tab (fst (fst (.atom .fst))) getLabel
def execute : Prog false Input (Bank .left) := setup.comp gather

theorem prepare_ok (ell V B R cap : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data)
    (hv : Valid spec.len V B R qs) (hc : Enough ell spec.len V B qs.len R cap) :
    (run prepare (physical ell V B spec qs X)).OK (prepared ell V B spec qs X)
      (1300*(spec.len*V+1)*(ell+1)*(B+1)*(qs.len+1)) cap := by
  let I := physical ell V B spec qs X
  have hcap := hc
  unfold Enough at hcap
  have hQ : qs.len ≤ cap := by omega
  have hlen : (run (len queries) I).OK qs.len 7 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [I,physical,len,queries,fst,snd,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hQ]
  have hq (j : ℕ) (hj : j<qs.len) : (run atQuery (I,j)).OK (Tape.tab B (edgeAt ell V spec qs X j))
      (1150*(spec.len*V+1)*(ell+1)*(B+1)) cap := by
    have hB : (run (snd (fst (.atom .fst)) : Prog false (p Input w) w) (I,j)).OK B 5 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    let q := queryAt qs j
    have hrow (r : ℕ) (hr : r<B) :
        (run (pickEdge.comp edge) ((I,j),r)).OK (edgeAt ell V spec qs X j r)
          (1000*(spec.len*V+1)*(ell+1)+140) cap := by
      have hp : (run pickEdge ((I,j),r)).OK (packet ell V (q.1.look r 0) spec q.2.1 q.2.2 X) 110 cap := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [pickEdge,pickQuery,queries,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      obtain ⟨hs,hd,hR⟩ := hv j hj
      have hb : q.1.look r 0 ≤ R := hR r hr
      have he := edge_ok ell V (q.1.look r 0) spec q.2.1 q.2.2 X cap hs hd (by
        apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hb _) ell) 5)
        omega)
      exact (seq hp he).mono (by unfold edgeWork; split <;> omega) le_rfl
    apply (array (show B≤cap by omega) hB hrow).mono _ le_rfl
    simp
    ring_nf
    omega
  apply (array hQ hlen hq).mono _ le_rfl
  simp
  ring_nf
  omega

theorem gather_ok (H V B cap : ℕ) (Z : Pieces.T) (hc : H*V+H+V+B+Z.len ≤ cap) :
    (run gather (((H,V),B),Z)).OK (Tape.tab H fun l => Tape.tab B fun r => Tape.tab V fun x => sumTo V Z l r x Z.len)
      (150*(H+1)*(B+1)*(V+1)*(Z.len+1)) cap := by
  let G : Gather.T := (((H,V),B),Z)
  have hz : Z.len≤cap := by omega
  have hl (l : ℕ) (hl : l<H) :
      (run getLabel (G,l)).OK (Tape.tab B fun r => Tape.tab V fun x => sumTo V Z l r x Z.len)
        (120*(B+1)*(V+1)*(Z.len+1)) cap := by
    have hr (r : ℕ) (_ : r<B) : (run getRow ((G,l),r)).OK (Tape.tab V fun x => sumTo V Z l r x Z.len)
        (100*(V+1)*(Z.len+1)) cap := by
      have hcell (x : ℕ) (hx : x<V) : (run sumCell (((G,l),r),x)).OK (sumTo V Z l r x Z.len)
          (80*(Z.len+1)) cap := by
        let C : Cell.T := (((G,l),r),x)
        have hcount : (run (len (snd (fst (fst (.atom .fst)))) : Prog false Cell w) C).OK Z.len 11 cap := by
          refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,fst,snd,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay,G,C,hz]
        have ha := Nat.mul_le_mul_right V (Nat.succ_le_of_lt hl)
        rw [Nat.succ_mul] at ha
        have hadd (j : ℕ) (_ : j<Z.len) : (run addPiece (C,j,sumTo V Z l r x j)).OK (sumTo V Z l r x (j+1)) 72 cap := by
          refine ⟨?_,?_,?_,?_⟩ <;>
            simp [addPiece,readPiece,get,fst,snd,op,sumTo,sum_range_succ,Code.run,Atom.run,NOp.run,
              Ty.blank,Bill.word,Bill.one,Bill.pass,Bill.pay,C,G]
          omega
        have hinit : (run (.atom (.cz .left) : Prog false Cell (c .left)) C).OK (sumTo V Z l r x 0) 1 cap := by
          rw [show sumTo V Z l r x 0 = 0 by simp [sumTo]]
          exact Bill.one_ok _ _
        have hi := Bill.native_steps_ok (v:=sumTo V Z l r x) (f:=fun j y => run addPiece (C,j,y)) (fun _ => 72) Z.len cap hz hadd
        exact ((hcount.pass (f:=fun n => (run (.atom (.cz .left) : Prog false Cell (c .left)) C).pass
          (fun y => Bill.steps y (fun j z => run addPiece (C,j,z)) n)) (hinit.pass hi)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
      have hsize : (run (snd (fst (fst (fst (.atom .fst)))) : Prog false Grade w) ((G,l),r)).OK V 10 cap := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      exact (array (show V≤cap by omega) hsize hcell).mono (by simp; ring_nf; omega) le_rfl
    have hsize : (run (snd (fst (.atom .fst)) : Prog false Label w) (G,l)).OK B 5 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    exact (array (show B≤cap by omega) hsize hr).mono (by simp; ring_nf; omega) le_rfl
  have hsize : (run (fst (fst (.atom .fst)) : Prog false Gather w) G).OK H 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (array (show H≤cap by omega) hsize hl).mono (by simp; ring_nf; omega) le_rfl

/-- All per-query convolutions are materialized once per occupied grade edge.
The final summation reads only stored words and allocates the local destination bank. -/
theorem execute_ok (ell V B R cap : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data)
    (hv : Valid spec.len V B R qs) (hc : Enough ell spec.len V B qs.len R cap) :
    (run execute (physical ell V B spec qs X)).OK (image ell V B spec qs X) (Work ell spec.len V B qs.len) cap := by
  let I := physical ell V B spec qs X
  let Z := prepared ell V B spec qs X
  have hc' := hc
  unfold Enough at hc'
  have hhead : (run (.fork (.fork (len (fst (.atom .snd))) (snd (fst (.atom .fst)))) (snd (.atom .fst)) :
      Prog false Input Header) I).OK ((spec.len,V),B) 23 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [I,physical,len,fst,snd,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay]
    omega
  have hs := pair hhead (prepare_ok ell V B R cap spec qs X hv hc)
  have hz : Z.len=qs.len := rfl
  have hg := gather_ok spec.len V B cap Z (by rw [hz]; omega)
  apply (seq hs hg).mono _ le_rfl
  rw [hz]
  unfold Work
  ring_nf
  omega

theorem flatParts (V l x : ℕ) (hx : x<V) :
    (l*V+x)/V=l ∧ (l*V+x)%V=x := by
  have hv : 0<V := by omega
  rw [Nat.mul_comm l V,Nat.mul_add_div hv,Nat.div_eq_of_lt hx]
  simp [Nat.add_mod,Nat.mod_eq_of_lt hx]

theorem cell_lt {H V l x : ℕ} (hl : l<H) (hx : x<V) : l*V+x<H*V := by
  have he := Nat.mul_le_mul_right V (Nat.succ_le_of_lt hl)
  rw [Nat.succ_mul] at he
  omega

/-- For each supplied forward permutation every source cell lands at its
signed address. Distinct labels occupy disjoint intervals of width V. -/
theorem packed_written (H V rank : ℕ) (S : Routes.T) (X : Data)
    (bounds : Bounded H V S)
    (injective : ∀ l<H, ∀ a<V, ∀ b<V, (chartAt S l a).1=(chartAt S l b).1 → a=b)
    (l x : ℕ) (hl : l<H) (hx : x<V) :
    (packed H V rank S X).look (l*V+(chartAt S l x).1) 0 =
      signedValue (chartAt S l x).2 (valueAt X l (rank-1) x) := by
  have hv : 0<V := by omega
  have ⟨hl0,hx0⟩ := flatParts V l x hx
  have hw := Tape.sow_look_written (f:=written V rank S X) (z:=(0:ℂ)) (out:=(0:ℂ))
    (cell_lt hl (bounds _ hl _ hx)) (cell_lt hl hx)
    (by simp [written,hl0,hx0])
  apply (hw ?_).trans (by simp [written,hl0,hx0])
  intro i hlt hi haddr
  let k := i/V
  let y := i%V
  have hk : k<H := (Nat.div_lt_iff_lt_mul hv).2 hi
  have hy : y<V := Nat.mod_lt i hv
  change k*V+(chartAt S k y).1=l*V+(chartAt S l x).1 at haddr
  have he := congrArg (fun b => b/V) haddr
  change (k*V+_)/V=(l*V+_)/V at he
  rw [(flatParts V k _ (bounds _ hk _ hy)).1,(flatParts V l _ (bounds _ hl _ hx)).1] at he
  have hyx : y=x := injective _ hl _ hy _ hx (by simpa [he] using haddr)
  have split : V*k+y=i := Nat.div_add_mod i V
  rw [he,hyx,Nat.mul_comm V] at split
  omega

/-- The occupied edge's physical signed readout equals the mask convolution
evaluated at its transposed chart address. -/
theorem edge_convolution (ell V rank : ℕ) (spec : Tape ℂ) (S D : Routes.T) (X : Data)
    (cap : ℕ) (hs : Bounded spec.len V S) (hd : Bounded spec.len V D)
    (hcap : spec.len+2*(spec.len*V)+V*2^ell+rank+ell+5 ≤ cap)
    (hH : spec.len=2^ell) (hr : rank≠0)
    (mask : AdaptiveLinearCover.Bits (Fin ell) → ℂ)
    (hspec : ∀ u, spec.look (FlatLabelConvolutionRAM.pack ell u) 0 =
      AdaptiveLinearCover.walsh mask u / Fintype.card (AdaptiveLinearCover.Bits (Fin ell)))
    (t : AdaptiveLinearCover.Bits (Fin ell)) (x : ℕ) (hx : x<V) :
    let label := FlatLabelConvolutionRAM.pack ell t
    let d := chartAt D label x
    let P := packed spec.len V rank S X
    (run edge (packet ell V rank spec S D X)).val.look (label*V+x) 0 =
      signedValue d.2 (AdaptiveLinearCover.convolution mask
        (fun u => P.look (FlatLabelConvolutionRAM.pack ell u*V+d.1) 0) t) := by
  intro l d P
  have hl : l<spec.len := hH ▸ FlatLabelConvolutionRAM.pack_lt ell t
  have he := FlatLabelConvolutionRAM.mix_convolution .left ell V spec P (by simp [P,packed,hH]) mask hspec d.1 (hd _ hl _ hx) t
  rw [(FlatLabelConvolutionRAM.mix_ok .left ell V spec P).result] at he
  rw [(edge_ok ell V rank spec S D X cap hs hd hcap).result]
  simp only [edgeImage,if_neg hr,Tape.look_tab,if_pos (cell_lt hl hx),readBack,
    (flatParts V l x hx).1,(flatParts V l x hx).2]
  exact congrArg (signedValue d.2) he

/-- Each final cell sums the per-query physical contributions at its local
row and address. An absent one-based rank contributes zero. -/
theorem execute_entry (ell V B R cap : ℕ) (spec : Tape ℂ) (qs : Tape Query.T) (X : Data)
    (hv : Valid spec.len V B R qs) (hc : Enough ell spec.len V B qs.len R cap)
    (l r x : ℕ) (hl : l<spec.len) (hr : r<B) (hx : x<V) :
    valueAt (run execute (physical ell V B spec qs X)).val l r x =
      ∑ j ∈ range qs.len, (edgeAt ell V spec qs X j r).look (l*V+x) 0 := by
  rw [(execute_ok ell V B R cap spec qs X hv hc).result]
  simp only [image,valueAt,Tape.look_tab,if_pos hl,if_pos hr,if_pos hx,sumTo]
  refine sum_congr rfl fun j hj => ?_
  simp [prepared,Tape.look_tab,mem_range.mp hj,hr]

end
end AdaptiveDFT.FreeQueryMixingRAM


