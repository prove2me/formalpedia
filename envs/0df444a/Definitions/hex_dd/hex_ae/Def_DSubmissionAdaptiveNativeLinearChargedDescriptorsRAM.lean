-- Prove2me | Definitions.hex_dd.hex_ae.Def_DSubmissionAdaptiveNativeLinearChargedDescriptorsRAM
-- name    : DSubmissionAdaptiveNativeLinearChargedDescriptorsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:49:33.087379+00:00
-- url     : https://prove2.me/theorems/ddae4fc5-9189-5549-9de7-a88c22941af4
-- title:
--   D module Submission.AdaptiveNative.LinearChargedDescriptorsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_66.hex_83.Def_DSubmissionAdaptiveNativeLinearChargedMembersRAM
import Definitions.hex_f0.hex_0c.Def_DSubmissionAdaptiveNativeAdaptiveRectangleLedger

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compile charged equality rectangles from the ambient width and alphabet

Every descriptor stores its equality mask, fixed letters, and one tape of
members shared by its source and destination endpoints. Each occupied row
is generated directly from its packed free letters. -/

namespace AdaptiveDFT.LinearChargedDescriptorsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open SparseMiddleGradesRAM (grade levels grade_len)
open LinearChargedMembersRAM (weave)
noncomputable section

abbrev Config := p w w
abbrev Header := p Config w
abbrev Spec := p Header (p (a w) (p w w))
abbrev Desc := p (p w w) (a w)
abbrev Layer := a Desc
abbrev Shared := p Config SparseMiddleGradesRAM.State
abbrev AtLayer := p Shared w
abbrev Cell := p Spec w
abbrev Key := p Header (p (p w w) w)

def fst {s u v : Ty} (a : Prog false s (p u v)) := Code.comp a (.atom .fst)
def snd {s u v : Ty} (a : Prog false s (p u v)) := Code.comp a (.atom .snd)
def op {s : Ty} (o : NOp) (a b : Prog false s w) := Code.comp (.fork a b) (.atom (.int o))
def get {s u : Ty} (a : Prog false s (Ty.a u)) (i : Prog false s w) := Code.comp (.fork a i) (.atom .look)
def len {s u : Ty} (a : Prog false s (Ty.a u)) := Code.comp a (.atom .len)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

def masks (L t : ℕ) := grade L t
def total (q L t : ℕ) := L.choose t*q^t
def maskAt (q L t i : ℕ) := (masks L t).look (i/q^t) 0
def members (q L t i : ℕ) := Tape.tab (q^(L-t)) (weave q (maskAt q L t i) L (i%q^t))
def descriptor (q L t i : ℕ) : Desc.T := ((maskAt q L t i,i%q^t),members q L t i)
def layer (q L t : ℕ) := Tape.tab (total q L t) (descriptor q L t)
def family (q L : ℕ) := Tape.tab (L/2+1) (layer q L)

theorem layer_len (q L t : ℕ) : (layer q L t).len=L.choose t*q^t := rfl
theorem charged_count (q L : ℕ) :
    ∑ t ∈ range (L/2+1), (layer q L t).len=AdaptiveRectangleLedger.chargedKeyCount q L := rfl
theorem incidence (q L t : ℕ) (ht : t≤L) :
    ∑ i ∈ range (layer q L t).len, (members q L t i).len=L.choose t*q^L := by
  simp [members,layer,total,Nat.mul_assoc,←pow_add,Nat.add_sub_of_le ht]

def param : Prog false AtLayer Config := fst (.atom .fst)
def geom : Prog false AtLayer SparseMiddleGradesRAM.State := snd (.atom .fst)
def prefixArgs : Prog false AtLayer (p w w) := .fork (snd param) (.atom .snd)
def suffixArgs : Prog false AtLayer (p w w) := .fork (snd param) (op .sub (fst param) (.atom .snd))
def headArgs : Prog false AtLayer Header := .fork param (fst geom)
def maskArgs : Prog false AtLayer (a w) := get (snd geom) (.atom .snd)
def prepare : Prog false AtLayer Spec :=
  .fork headArgs (.fork maskArgs (.fork (prefixArgs.comp LinearCoverInitialRAM.power) (suffixArgs.comp LinearCoverInitialRAM.power)))
def groups : Prog false Spec w := op .mul (len (fst (.atom .snd))) (fst (snd (.atom .snd)))
def groupKey : Prog false Cell Key :=
  let data := snd (.atom .fst)
  let C := fst (snd data)
  .fork (fst (.atom .fst)) (.fork (.fork (get (fst data) (op .div (.atom .snd) C))
    (op .mod (.atom .snd) C)) (snd (snd data)))
def memberArgs : Prog false (p Key w) (p w LinearChargedMembersRAM.Input) :=
  let hdr := fst (.atom .fst)
  let key := fst (snd (.atom .fst))
  .fork (fst (fst hdr)) (.fork (.fork (snd (fst hdr)) (fst key))
    (.fork (snd hdr) (.fork (snd key) (.atom .snd))))
def row : Prog false (p Key w) w := memberArgs.comp LinearChargedMembersRAM.member
def emitGroup : Prog false Key Desc := .fork (fst (.atom .snd)) (.tab (snd (.atom .snd)) row)
def emitLayer : Prog false Spec Layer := .tab groups (groupKey.comp emitGroup)
def numLayers : Prog false Shared w := op .add (op .div (fst (.atom .fst)) (lit 2)) (lit 1)
def init : Prog false Config Shared := .fork (.atom .id) ((.atom .fst : Prog false Config w).comp SparseMiddleGradesRAM.buildWithSize)

/-- Closed setup for all charged rectangle descriptors and their shared member rows. -/
def compile : Prog false Config (a Layer) := init.comp (.tab numLayers (prepare.comp emitLayer))

def groupWork (q L t : ℕ) := 250*(L+1)*(q^(L-t)+1)
def layerWork (q L t : ℕ) := (total q L t+1)*(groupWork q L t+95)+60*(L+1)+100
def work (q L : ℕ) := 1500*(2^L+1)+50+5*(L/2+1)+∑ t ∈ range (L/2+1), layerWork q L t
def cap (q L : ℕ) := 5*2^L+L+q+q^L+2^L*q^L+15

theorem layer_ok (q L t : ℕ) (hq : 0<q) (ht : t≤L) :
    (run (prepare.comp emitLayer) (((L,q),2^L,levels L),t)).OK (layer q L t)
      (layerWork q L t) (cap q L) := by
  let b := cap q L
  let C := q^t
  let F := q^(L-t)
  let G := masks L t
  let N := total q L t
  let h : Header.T := ((L,q),2^L)
  let x : AtLayer.T := (((L,q),2^L,levels L),t)
  let s : Spec.T := (h,G,C,F)
  have hS : 2^L≤b := by dsimp [b,cap]; omega
  have hL : L+2≤b := by dsimp [b,cap]; omega
  have hQ : q^L≤b := by dsimp [b,cap]; omega
  have hC : C≤b := (Nat.pow_le_pow_right hq ht).trans hQ
  have hF : F≤b := (Nat.pow_le_pow_right hq (Nat.sub_le ..)).trans hQ
  have hG : G.len=L.choose t := grade_len ..
  have hG' : G.len≤b := hG ▸ (Nat.choose_le_two_pow L t).trans hS
  have hN : N≤b := (Nat.mul_le_mul (Nat.choose_le_two_pow L t) (Nat.pow_le_pow_right hq ht)).trans
    (show 2^L*q^L≤b by dsimp [b,cap]; omega)
  have he : (levels L).look t (Tape.empty ℕ)=G := by
    simp [levels,Tape.look_tab,G,masks,show t<L+1 by omega]
  have ha : (run headArgs x).OK h 15 b := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [headArgs,param,geom,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hm : (run maskArgs x).OK G 20 b := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [maskArgs,geom,get,snd,x,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,he]
  have hp : (run prefixArgs x).OK (q,t) 15 b := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [prefixArgs,param,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hs : (run suffixArgs x).OK (q,L-t) 25 b := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [suffixArgs,param,fst,snd,op,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]; omega
  have hprep := pair ha (pair hm (pair (seq hp (LinearCoverInitialRAM.power_ok q t b hq (by omega) hC))
    (seq hs (LinearCoverInitialRAM.power_ok q (L-t) b hq (by omega) hF))))
  have hGN : L.choose t*q^t≤b := hN
  have hgroups : (run groups s).OK N 20 b := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [groups,op,fst,snd,len,s,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hG,N,total,C]; omega
  have hcell (i : ℕ) (hi : i<N) : (run (groupKey.comp emitGroup) (s,i)).OK
      (descriptor q L t i) (groupWork q L t+80) b := by
    let m := maskAt q L t i
    let f := i%C
    let k : Key.T := (h,(m,f),F)
    have hmask : m≤b := (Nat.le_of_lt (SparseMiddleGradesRAM.grade_bound L t (i/C))).trans hS
    have hf : f≤b := (Nat.mod_le _ _).trans (by omega)
    have hk : (run groupKey (s,i)).OK k 65 b := by
      have hd := Nat.div_le_self i C
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [groupKey,fst,snd,get,op,s,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]; omega
    have hrow (u : ℕ) (hu : u<F) : (run row (k,u)).OK (weave q m L f u) (175*L+65) b := by
      have hargs : (run memberArgs (k,u)).OK (L,(q,m),2^L,f,u) 58 b := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [memberArgs,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
      exact (seq hargs (LinearChargedMembersRAM.member_ok q m L f u b hq (by omega) hmask
        (by omega) hS hQ hf (by omega))).mono (by omega) le_rfl
    have hFread : (run (snd (.atom .snd) : Prog false Key w) k).OK F 3 b := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hkey : (run (fst (.atom .snd) : Prog false Key (p w w)) k).OK (m,f) 3 b := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have htab := Bill.tab_ok (fun _ => 175*L+65) F b w.blank hF hrow
    have hbank := (hFread.pass (f:=fun z => Bill.tab z w.blank (fun u => run row (k,u))) htab).pay (t:=1) (Nat.zero_le b)
    exact (seq hk (g:=emitGroup) (pair hkey hbank)).mono (by simp [groupWork,F]; generalize q^(L-t)=z; ring_nf; omega) le_rfl
  have htab := Bill.tab_ok (fun _ => groupWork q L t+80) N b Desc.blank hN hcell
  have hem := (hgroups.pass (f:=fun z => Bill.tab z Desc.blank (fun i => run (groupKey.comp emitGroup) (s,i))) htab).pay (t:=1) (Nat.zero_le b)
  exact (seq (f:=prepare) hprep (g:=emitLayer) hem).mono (by simp [layerWork,N]; nlinarith [Nat.sub_le L t]) le_rfl

theorem compile_ok (q L : ℕ) (hq : 0<q) : (run compile (L,q)).OK (family q L) (work q L) (cap q L) := by
  let b := cap q L
  let n := L/2+1
  let x : Shared.T := ((L,q),2^L,levels L)
  have hL : L+3≤b := by dsimp [b,cap]; omega
  have hB : 4*2^L+L+4≤b := by dsimp [b,cap]; omega
  have hi := pair (f:=(.atom .id : Prog false Config Config)) (x:=(L,q)) (Bill.one_ok (L,q) b)
    (seq (f:=(.atom .fst : Prog false Config w)) (Bill.one_ok L b) ((SparseMiddleGradesRAM.buildWithSize_ok L).mono le_rfl hB))
  have hc : (run numLayers x).OK n 15 b := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [numLayers,op,fst,lit,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,x]; omega
  have hr (t : ℕ) (ht : t<n) := layer_ok q L t hq (by dsimp [n] at ht; omega)
  have ht := Bill.tab_ok (layerWork q L) n b Layer.blank (by dsimp [n]; omega) hr
  have hh := (hc.pass (f:=fun z => Bill.tab z Layer.blank (fun t => run (prepare.comp emitLayer) (x,t))) ht).pay (t:=1) (Nat.zero_le b)
  exact (seq (f:=init) hi (g:=.tab numLayers (prepare.comp emitLayer)) hh).mono
    (by simp [work,n,Finset.sum_add_distrib]; omega) le_rfl

/-- Division and remainder in the decoder read exactly membership in the
finite coordinate support used by the sparse grade table. -/
theorem selected_eq_zero (D : Finset ℕ) (i : ℕ) :
    LinearChargedMembersRAM.selected (SparseMiddleGradesRAM.encode D) i=0 ↔ i∉D := by
  let m := SparseMiddleGradesRAM.encode D
  have hs : m.bitIndices.toFinset=D := Finset.toFinset_bitIndices_sum_two_pow D
  have h : i∈D ↔ m/2^i%2=1 := by
    rw [←hs,List.mem_toFinset,Nat.mem_bitIndices,Nat.testBit_eq_decide_div_mod_eq]
    simp
  have hb := Nat.mod_lt (m/2^i) (by decide : 0<2)
  change m/2^i%2=0 ↔ _
  rw [show (i∉D) ↔ ¬(m/2^i%2=1) from not_congr h]
  omega

theorem fixedCount_encode (D : Finset ℕ) (L : ℕ) :
    LinearChargedMembersRAM.fixedCount (SparseMiddleGradesRAM.encode D) L=(D∩range L).card := by
  induction L with
  | zero => simp [LinearChargedMembersRAM.fixedCount]
  | succ L ih =>
    simp only [LinearChargedMembersRAM.fixedCount,selected_eq_zero,ih,Finset.range_add_one]
    by_cases h : L∈D
    · rw [if_neg (by simpa using h),Finset.inter_insert_of_mem h]
      simp
    · rw [if_pos h,Finset.inter_insert_of_notMem h]

theorem project_bounds (q m L x : ℕ) (hq : 0<q) (hx : x<q^L) :
    let t := LinearChargedMembersRAM.fixedCount m L
    let d := LinearChargedMembersRAM.project q m L x
    d.1<q^t ∧ d.2<q^(L-t) := by
  induction L generalizing x with
  | zero => simp [LinearChargedMembersRAM.project,LinearChargedMembersRAM.fixedCount]
  | succ L ih =>
    rw [pow_succ] at hx
    obtain ⟨a,b⟩ := ih (x/q) ((Nat.div_lt_iff_lt_mul hq).2 hx)
    let t := LinearChargedMembersRAM.fixedCount m L
    have h := LinearChargedMembersRAM.fixedCount_le m L
    have digit {z N : ℕ} (hz : z<N) : q*z+x%q<q*N := by
      have he := Nat.mul_le_mul_left q hz
      have hb := Nat.mod_lt x hq
      rw [Nat.mul_succ] at he
      omega
    by_cases hc : LinearChargedMembersRAM.selected m L=0
    · simp only [LinearChargedMembersRAM.project,LinearChargedMembersRAM.fixedCount,hc,ite_true]
      rw [show L+1-LinearChargedMembersRAM.fixedCount m L=(L-LinearChargedMembersRAM.fixedCount m L)+1 by omega,pow_succ']
      exact ⟨a,digit b⟩
    · simp only [LinearChargedMembersRAM.project,LinearChargedMembersRAM.fixedCount,hc,ite_false,Nat.add_sub_add_right,pow_succ']
      exact ⟨digit a,b⟩

/-- In increasing rank, the generated members follow Python's increasing
ambient-label order. -/
theorem weave_strictMono (q m L g : ℕ) (hq : 0<q) :
    StrictMonoOn (weave q m L g) (Set.Iio (q^(L-LinearChargedMembersRAM.fixedCount m L))) := by
  induction L generalizing g with
  | zero =>
    intro u hu v hv huv
    simp [LinearChargedMembersRAM.fixedCount] at hv
    omega
  | succ L ih =>
    intro u hu v hv huv
    change u<q^_ at hu
    change v<q^_ at hv
    have ht := LinearChargedMembersRAM.fixedCount_le m L
    by_cases h : LinearChargedMembersRAM.selected m L=0
    · simp only [LinearChargedMembersRAM.fixedCount,h,ite_true] at hu hv
      have hs : L+1-LinearChargedMembersRAM.fixedCount m L=(L-LinearChargedMembersRAM.fixedCount m L)+1 := by omega
      rw [hs,pow_succ] at hu hv
      have h₁ := (Nat.div_lt_iff_lt_mul hq).2 hu
      have h₂ := (Nat.div_lt_iff_lt_mul hq).2 hv
      simp only [weave,h,ite_true]
      by_cases he : u/q=v/q
      · have hlow := Nat.div_add_mod u q
        have hhigh := Nat.div_add_mod v q
        rw [he] at hlow ⊢
        omega
      · have hab := Nat.div_le_div_right huv.le (c:=q)
        have hlt := ih g h₁ h₂ (lt_of_le_of_ne hab he)
        have hm := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hm
        have hd := Nat.mod_lt u hq
        omega
    · simp only [LinearChargedMembersRAM.fixedCount,h,ite_false,Nat.add_sub_add_right] at hu hv
      simp only [weave,h,ite_false]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (ih (g/q) hu hv huv) hq) _

/-- A fixed support and fixed-word key occurs at its direct ordinal. Its
shared member bank is exactly the corresponding fiber of label projection. -/
theorem fiber (q L t : ℕ) (hq : 0<q) (D : Finset ℕ) (hD : D⊆range L) (ht : D.card=t)
    (g : ℕ) (hg : g<q^t) :
    ∃ a : Fin (grade L t).len, ∀ x<q^L,
      let i := q^t*a.val+g
      let M := SparseMiddleGradesRAM.encode D
      ((layer q L t).look i Desc.blank).1=(M,g) ∧
      ((LinearChargedMembersRAM.project q M L x).1=g ↔
      ∃ u : Fin (q^(L-t)), (((layer q L t).look i Desc.blank).2).look u 0=x) := by
  obtain ⟨a,ha,_⟩ := LinearFreeDescriptorsRAM.support_rank D hD ht
  refine ⟨a,?_⟩
  intro x hx i M
  have hfc : LinearChargedMembersRAM.fixedCount M L=t := by
    rw [fixedCount_encode,Finset.inter_eq_left.mpr hD,ht]
  have hr : i<total q L t := by
    have hal : a.val<L.choose t := a.isLt.trans_le (grade_len L t).le
    have he := Nat.mul_le_mul_left (q^t) (Nat.succ_le_of_lt hal)
    rw [Nat.mul_succ,Nat.mul_comm (q^t) (L.choose t)] at he
    dsimp [i,total]
    omega
  have hmod : i%q^t=g := by simp [i,Nat.mod_eq_of_lt hg]
  have hdiv : i/q^t=a.val := by simp [i,Nat.mul_add_div (Nat.zero_lt_of_lt hg),Nat.div_eq_of_lt hg]
  have hmask : maskAt q L t i=M := by rw [maskAt,hdiv]; exact ha
  rw [layer,Tape.look_tab,if_pos hr]
  simp only [descriptor,members,hmask,hmod,true_and]
  constructor
  · intro h
    have hbound := (project_bounds q M L x hq hx).2
    rw [hfc] at hbound
    refine ⟨⟨_,hbound⟩,?_⟩
    rw [Tape.look_tab,if_pos hbound,←h]
    exact LinearChargedMembersRAM.weave_project q M L x hq hx
  · rintro ⟨u,hu⟩
    rw [Tape.look_tab,if_pos u.isLt] at hu
    rw [←hu]
    have eqn := LinearChargedMembersRAM.project_weave q M L g u hq (hfc ▸ hg) (hfc ▸ u.isLt)
    exact congrArg Prod.fst eqn

/-- The full ordinary setup bill is polynomial in the coordinate count,
times the support-mask count and the number of ambient labels. -/
theorem work_le (q L : ℕ) (hq : 0<q) : work q L≤4000*(L+2)^2*2^L*q^L := by
  let A := 2^L*q^L
  have hA : 0<A := Nat.mul_pos (by positivity) (pow_pos hq _)
  have hB : 2^L≤A := Nat.le_mul_of_pos_right _ (pow_pos hq _)
  have each (t : ℕ) (ht : t<L/2+1) : layerWork q L t≤1400*(L+1)*A := by
    have ht' : t≤L := by omega
    let N := total q L t
    let F := q^(L-t)
    have hF : 0<F := pow_pos hq _
    have hN : 0<N := Nat.mul_pos (Nat.choose_pos ht') (pow_pos hq _)
    have hNF : N*F≤A := by
      change L.choose t*q^t*q^(L-t)≤2^L*q^L
      rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le ht']
      exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow L t)
    have h₁ : N+1≤2*N := by omega
    have h₂ : groupWork q L t+95≤600*(L+1)*F := by
      change 250*(L+1)*(F+1)+95≤_
      nlinarith [Nat.mul_le_mul_left (L+1) (show 1≤F by omega)]
    have hh := Nat.mul_le_mul h₁ h₂
    change (N+1)*(groupWork q L t+95)+60*(L+1)+100≤_
    calc
      _ ≤ 2*N*(600*(L+1)*F)+60*(L+1)+100 := by omega
      _ = 1200*(L+1)*(N*F)+60*(L+1)+100 := by ring
      _ ≤ 1200*(L+1)*A+60*(L+1)+100 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hNF) _) _
      _ ≤ 1400*(L+1)*A := by nlinarith [Nat.mul_le_mul_left (L+1) (show 1≤A by omega)]
  have hh := Finset.sum_le_sum (s:=range (L/2+1)) (fun t ht => each t (mem_range.mp ht))
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  have h₁ := Nat.mul_le_mul_right (1400*(L+1)*A) (show L/2+1≤L+1 by omega)
  have h₂ := Nat.mul_le_mul_left ((L+1)^2) (show 1≤A by omega)
  rw [work,Nat.mul_assoc _ (2^L) (q^L)]
  change _≤4000*(L+2)^2*A
  nlinarith [Nat.mul_le_mul_left (L+1) hA, Nat.zero_le (A*L)]


end
end AdaptiveDFT.LinearChargedDescriptorsRAM


