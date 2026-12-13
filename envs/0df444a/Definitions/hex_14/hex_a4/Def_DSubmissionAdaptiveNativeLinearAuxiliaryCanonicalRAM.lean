-- Prove2me | Definitions.hex_14.hex_a4.Def_DSubmissionAdaptiveNativeLinearAuxiliaryCanonicalRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryCanonicalRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:03:59.353255+00:00
-- url     : https://prove2.me/theorems/14a4925c-e1f8-58f6-84e8-79d5217af9e3
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryCanonicalRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_21.hex_5a.Def_DSubmissionAdaptiveNativeLinearCanonicalLabelRAM
import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Canonical-coordinate reads for arbitrary physical frame columns

The product-chart orientation reuses the explicit omitted-letter reader.
The Gram-dual orientation evaluates the physical covector on the anchor,
the second coordinate, and each one-letter star difference. -/
namespace AdaptiveDFT.LinearAuxiliaryCanonicalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLabelFrames AdaptiveProductChart
open AdaptiveLabelFrames.RAM (pack layout)
open LinearCanonicalLabelRAM (Slot slotWords flat output slotTag)
open ExplicitChartRepresentative (chartTags)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
noncomputable section

abbrev Bits := Ty.a w
abbrev Tags := ExplicitChartReadRAM.Tags
abbrev Meta := p Preparation.Input (p Bits (p Tags Bits))
abbrev Input := p Meta (p Bits Bits)
abbrev Dot := p Bits Bits
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def len {s t : Ty} (f : Prog false s (Ty.a t)) := f.comp (.atom .len)
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def mod2 {s : Ty} (f : Prog false s w) := op .mod f (lit 2)

abbrev Step := p Dot (p w w)
def accum : Prog false Step w :=
  let i := fst (.atom .snd)
  mod2 (op .add (snd (.atom .snd)) (op .mul (get (fst (.atom .fst)) i) (get (snd (.atom .fst)) i)))
def inner : Prog false Dot w := .loop (len (.atom .fst)) (lit 0) accum
def dotPrefix (X Y : Tape ℕ) (k : ℕ) := (∑ i ∈ range k, (X.look i 0)*(Y.look i 0))%2

theorem inner_ok {α : Type*} [Fintype α] {d : ℕ} (e : Fin d ≃ Option α) (x y : Vector α)
    (cap : ℕ) (hc : d+5≤cap) :
    (run inner (pack e x,pack e y)).OK (dot x y).val (70*(d+1)) cap := by
  let X := pack e x
  let Y := pack e y
  let f (i v : ℕ) := run accum ((X,Y),i,v)
  have hh (i : ℕ) (hi : i<d) : (f i (dotPrefix X Y i)).OK (dotPrefix X Y (i+1)) 55 cap := by
    have hx : X.look i 0 < 2 := by rw [Tape.look_of_lt _ _ hi]; exact (x _).val_lt
    have hy : Y.look i 0 < 2 := by rw [Tape.look_of_lt _ _ hi]; exact (y _).val_lt
    have hmul : X.look i 0*Y.look i 0≤1 := by simpa using Nat.mul_le_mul (show X.look i 0≤1 by omega) (show Y.look i 0≤1 by omega)
    have hz : dotPrefix X Y i<2 := Nat.mod_lt _ (by decide)
    have hval : (dotPrefix X Y i + X.look i 0*Y.look i 0)%2=dotPrefix X Y (i+1) := by simp [dotPrefix,sum_range_succ]
    have hmod := Nat.mod_lt (dotPrefix X Y i + X.look i 0*Y.look i 0) (by decide : 0<2)
    refine ⟨?_,?_,?_,?_⟩ <;> simp [f,accum,mod2,lit,get,fst,snd,op,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
      Bill.pass,Bill.pay,Ty.blank,hval]
    omega
  have hs := Bill.native_steps_ok (v:=dotPrefix X Y) (f:=f) (fun _ => 55) d cap (by omega) hh
  have hl : (run (len (.atom .fst) : Prog false Dot w) (X,Y)).OK d 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,X,pack,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]; omega
  have hz : (run (lit 0 : Prog false Dot w) (X,Y)).OK (dotPrefix X Y 0) 1 cap := by
    simp [dotPrefix,lit,Code.run,Atom.run,Bill.word_ok]
  have hd : (run inner (X,Y)).OK (dotPrefix X Y d) (70*(d+1)) cap :=
    ((hl.pass (hz.pass hs)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have ev : dotPrefix X Y d=(dot x y).val := by
    rw [dotPrefix,←ZMod.val_natCast,←Fin.sum_univ_eq_sum_range,Nat.cast_sum]
    congr 1
    unfold AdaptiveLabelFrames.dot
    rw [←e.sum_comp (fun j => x j*y j)]
    apply sum_congr rfl
    intro i _
    simp only [Nat.cast_mul,Tape.look_of_lt X 0 i.isLt,Tape.look_of_lt Y 0 i.isLt]
    change ((x (e i)).val:Bit)*((y (e i)).val:Bit)=_
    simp
  rw [←ev]
  exact hd

def metaWords {L a n d : ℕ} (A o : Anchors L a) (order : Fin n → LocalTag A o) (s : Fin d → Slot n) : Meta.T :=
  ((a,Preparation.letters A),Preparation.letters o,chartTags order,slotWords s)

def header : Prog false Input Meta := .atom .fst
def anchor : Prog false Input Preparation.Input := fst header
def xx : Prog false Input Bits := fst (.atom .snd)
def cov : Prog false Input Bits := snd (.atom .snd)
def tagList : Prog false Input Tags := fst (snd (snd header))
def slots : Prog false Input Bits := snd (snd (snd header))
def plainArgs : Prog false Input ExplicitChartRepresentative.FromLetters :=
  anchor.fork (xx.fork ((fst (snd header)).fork tagList))
def primal : Prog false Input LinearCanonicalLabelRAM.Out := plainArgs.comp ExplicitChartRepresentative.readFromLetters

def labelBits : Prog false Preparation.Input Bits := fst Preparation.prepare
def base : Prog false Input w := (cov.fork (anchor.comp labelBits)).comp inner
abbrev Update := p Bits (p w w)
def updateEntry : Prog false (p Update w) w :=
  let i := .atom .snd
  let j := fst (snd (.atom .fst))
  .ifz (op .add (op .sub i j) (op .sub j i)) (snd (snd (.atom .fst))) (get (fst (.atom .fst)) i)
def updated : Prog false Update Bits := .tab (len (.atom .fst)) updateEntry

theorem updated_ok {L a : ℕ} (A : Anchors L a) (j : Fin L) (z : Letter a) (cap : ℕ) (hc : L+3≤cap) :
    (run updated (Preparation.letters A,(j.val,Preparation.letterWord z))).OK
      (Preparation.letters (Function.update A j z)) (75*(L+1)) cap := by
  let x : Update.T := (Preparation.letters A,j.val,Preparation.letterWord z)
  have hl : (run (len (.atom .fst) : Prog false Update w) x).OK L 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,x,Preparation.letters,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]; omega
  let Y := Preparation.letters (Function.update A j z)
  have hrow (i : ℕ) (hi : i<L) : (run updateEntry (x,i)).OK (Y.look i 0) 65 cap := by
    let k : Fin L := ⟨i,hi⟩
    have hread : (Preparation.letters A).look i 0=Preparation.letterWord (A k) := Tape.look_of_lt _ _ hi
    rw [Tape.look_of_lt _ _ hi]; change (run updateEntry (x,i)).OK (Preparation.letterWord (Function.update A j z k)) _ _
    by_cases he : k=j
    · have hv : i=j.val := congrArg Fin.val he
      simp only [he,Function.update_self]
      refine ⟨?_,?_,?_,?_⟩ <;> simp [updateEntry,x,op,fst,snd,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hv]
    · have hv : i≠j.val := fun h => he (Fin.ext h)
      have hd : ¬(i-j.val=0 ∧ j.val-i=0) := by omega
      rw [Function.update_of_ne he]
      refine ⟨?_,?_,?_,?_⟩ <;> simp [updateEntry,x,op,fst,snd,get,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,hd,hread]
      have := j.isLt
      omega
  have ht := tabulate (len (.atom .fst)) updateEntry x L 3 65 cap _ (by omega) hl hrow
  have e : Tape.tab L (fun i => Y.look i 0)=Y := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<L at hi; rw [Tape.look_tab,if_pos hi]
  rw [e] at ht
  exact ht.mono (by omega) le_rfl

abbrev Based := p Input w
abbrev At := p Based w
def source : Prog false At Input := fst (.atom .fst)
def thisTag : Prog false At (p w w) := get (source.comp tagList) (.atom .snd)
def updateArgs : Prog false At Update := (snd (source.comp anchor)).fork thisTag
def newLabel : Prog false At Bits :=
  ((fst (source.comp anchor)).fork (updateArgs.comp updated)).comp labelBits
def star : Prog false At w :=
  mod2 (op .add (((source.comp cov).fork newLabel).comp inner) (snd (.atom .fst)))
def assemble : Prog false Based LinearCanonicalLabelRAM.Out :=
  .fork ((Code.atom .snd).fork (get ((.atom .fst : Prog false Based Input).comp cov) (lit 1)))
    (.tab (len ((.atom .fst : Prog false Based Input).comp tagList)) star)
def dual : Prog false Input LinearCanonicalLabelRAM.Out := ((Code.atom .id).fork base).comp assemble
def read (dualChart : Bool) : Prog false Input Bits :=
  (slots.fork (if dualChart then dual else primal)).comp LinearCanonicalLabelRAM.flatten

def pairing {L a : ℕ} (A o : Anchors L a) (x : Ambient L a) (t : Tag A o) :=
  dot (gram x) (physicalColumn A o t)
def ReadWork (L a n d : ℕ) := (n+2)*(750*(2+L*a+L+1)+100*(d+1))+1500*(L+1)*(a+3)+300*(d+n+2)
def ReadCap (L a n d : ℕ) := Preparation.wordBound a L+L*a+L+a+n+d+40

theorem labelBits_ok {L a : ℕ} (ha : Even a) (v : Anchors L a) (cap : ℕ) (hc : Preparation.wordBound a L≤cap) :
    (run labelBits (a,Preparation.letters v)).OK (pack (layout L a) (label v)) (480*(2+L*a+L+1)+2) cap :=
  seq ((Preparation.label_ok ha v).mono le_rfl hc)
    (g:=.atom .fst) (Bill.one_ok _ cap)

theorem dual_ok {L a n d : ℕ} (ha : Even a) (A o : Anchors L a) (x : Ambient L a)
    (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (cap : ℕ) (hc : ReadCap L a n d ≤cap) :
    (run dual (metaWords A o order s,pack (layout L a) x,pack (layout L a) (gram x))).OK
      (output order (pairing A o x)) ((n+2)*(750*(2+L*a+L+1)+100*(d+1))) cap := by
  let X := pack (layout L a) x
  let G := pack (layout L a) (gram x)
  let arg : Input.T := (metaWords A o order s,X,G)
  let b := (dot (gram x) (label A)).val
  let y : Based.T := (arg,b)
  unfold ReadCap at hc
  have hc' : Preparation.wordBound a L ≤ cap := by omega
  have hd : L*a+1+1+5≤cap := by omega
  have hnum := (labelBits_ok ha A cap hc')
  have he : (run anchor arg).OK (a,Preparation.letters A) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [anchor,header,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hg : (run cov arg).OK G 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [cov,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hbase := seq (pair hg (seq he hnum)) (inner_ok (layout L a) (gram x) (label A) cap hd)
  have hpos {z : Bit} : z.val≤1 := Nat.le_of_lt_succ z.val_lt
  have hz : (run (get ((.atom .fst : Prog false Based Input).comp cov) (lit 1)) y).OK
      ((gram x) (some none)).val 14 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [get,cov,snd,lit,y,arg,G,ExplicitChartRepresentative.atSecond,
      Ty.blank,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hkey (i : ℕ) (hi : i<n) : (chartTags order).look i (0,0)=
      ((order ⟨i,hi⟩).1.val,Preparation.letterWord (order ⟨i,hi⟩).2.val) := Tape.look_of_lt _ _ hi
  let W := 660*(2+L*a+L+1)+25
  have hs (i : ℕ) (hi : i<n) : (run star (y,i)).OK (pairing A o x (some (some (order ⟨i,hi⟩)))).val W cap := by
    let t := order ⟨i,hi⟩
    let v := Function.update A t.1 t.2.val
    let z := (dot (gram x) (label v)).val
    have hu : (run updateArgs (y,i)).OK (Preparation.letters A,(t.1.val,Preparation.letterWord t.2.val)) 45 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [updateArgs,thisTag,source,anchor,header,tagList,get,fst,snd,metaWords,
        y,arg,t,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,hkey i hi]
    have hd0 : (run (fst (source.comp anchor)) (y,i)).OK a 12 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [source,anchor,header,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hlabel := seq (pair hd0 (seq hu (updated_ok A t.1 t.2.val cap (by omega)))) (labelBits_ok ha v cap hc')
    have hG : (run (source.comp cov) (y,i)).OK G 12 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [source,cov,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hprod := seq (pair hG hlabel) (inner_ok (layout L a) (gram x) (label v) cap hd)
    have hp : (run (snd (.atom .fst) : Prog false At w) (y,i)).OK b 3 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have ht := seq (pair hprod hp) (g:=.atom (.int .add)) (Bill.word_ok (show z+b≤cap by have := hpos (z:=dot (gram x) (label v)); have := hpos (z:=dot (gram x) (label A)); dsimp [z,b]; omega))
    have hm := seq (pair ht (g:=lit 2) (Bill.word_ok (show 2≤cap by omega))) (g:=.atom (.int .mod)) (Bill.word_ok (show (z+b)%2≤cap by have := Nat.mod_lt (z+b) (by decide : 0<2); omega))
    have hv : pairing A o x (some (some t)) = dot (gram x) (label v)+dot (gram x) (label A) := by
      change dot (gram x) (physicalColumn _ _ _) = _
      rw [physicalColumn,vector_star]
      change dot (gram x) (label v-label A)=_
      simp only [AdaptiveLabelFrames.dot,Pi.sub_apply,sub_eq_add_neg,CharTwo.neg_eq,mul_add,sum_add_distrib]
    rw [hv,ZMod.val_add]
    exact hm.mono (by dsimp [W]; omega) le_rfl
  have hl : (run (len ((.atom .fst : Prog false Based Input).comp tagList)) y).OK n 15 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,tagList,header,snd,fst,y,arg,metaWords,chartTags,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay]; omega
  let Y : Tape ℕ := ⟨n,fun i => (pairing A o x (some (some (order i)))).val⟩
  have hcell (i : ℕ) (hi : i<n) : (run star (y,i)).OK (Y.look i 0) W cap := by rw [Tape.look_of_lt _ _ hi]; exact hs i hi
  have ht := tabulate _ star y n 15 W cap _ (by omega) hl hcell
  have hy : Tape.tab n (fun i => Y.look i 0)=Y := by
    apply Tape.ext_look (by rfl) 0; intro i hi; change i<n at hi; rw [Tape.look_tab,if_pos hi]
  rw [hy] at ht
  have hres := seq (pair (s:=Input) (x:=arg) (f:=.atom .id) (Bill.one_ok arg cap) hbase)
    (pair (pair (s:=Based) (x:=y) (f:=.atom .snd) (Bill.one_ok b cap) hz) ht)
  have base_eq : (pairing A o x none).val=b := by simp [pairing,physicalColumn,vector_base,b]
  have second_eq : (pairing A o x (some none)).val=((gram x) (some none)).val := by
    simp [pairing,physicalColumn,vector_second,dot,unit,mul_ite]
  change (run dual arg).OK (((pairing A o x none).val,(pairing A o x (some none)).val),Y) ((n+2)*(750*(2+L*a+L+1)+100*(d+1))) cap
  rw [base_eq,second_eq]
  exact hres.mono (by dsimp [W]; ring_nf; omega) le_rfl

theorem read_ok {L a n d : ℕ} (ha : Even a) (A o : Anchors L a) (x : Ambient L a)
    (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (dualChart : Bool) :
    (run (read dualChart) (metaWords A o order s,pack (layout L a) x,pack (layout L a) (gram x))).OK
      (flat order s (if dualChart then pairing A o x else coordinates A o x))
      (ReadWork L a n d) (ReadCap L a n d) := by
  let cap := ReadCap L a n d
  let arg : Input.T := (metaWords A o order s,pack (layout L a) x,pack (layout L a) (gram x))
  have hl : (run slots arg).OK (slotWords s) 9 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [slots,header,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hcap : d+n+3≤cap := by dsimp [cap,ReadCap]; omega
  cases dualChart with
  | false =>
    have harg : (run plainArgs arg).OK ((a,Preparation.letters A),pack (layout L a) x,Preparation.letters o,chartTags order) 35 cap := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [plainArgs,header,xx,anchor,tagList,snd,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have hp := seq harg ((ExplicitChartRepresentative.read_from_letters_ok ha A o x order).mono le_rfl (by dsimp [cap,ReadCap]; omega))
    exact (seq (pair hl hp) (LinearCanonicalLabelRAM.flatten_ok order s _ cap hcap)).mono (by unfold ReadWork; ring_nf; omega) le_rfl
  | true =>
    have h := dual_ok ha A o x order s cap le_rfl
    exact (seq (pair hl h) (LinearCanonicalLabelRAM.flatten_ok order s _ cap hcap)).mono (by unfold ReadWork; ring_nf; omega) le_rfl

/-- In either orientation every flattened lane is an actual canonical coordinate. -/
theorem coordinate {L a n d : ℕ} (ha : Even a) (A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (x : Ambient L a) (order : Fin n → LocalTag A o) (s : Fin d → Slot n)
    (e : Fin d ≃ Tag A o) (he : ∀ i,slotTag order (s i)=e i) (dualChart : Bool) (j : Fin d) :
    let B := LinearCanonicalLabelRAM.numberedChart ha A o ho e
    let D := if dualChart then LinearAdaptedPivot.dualChart B ha else B
    (flat order s (if dualChart then pairing A o x else coordinates A o x)).look j 0=(D.symm x j).val := by
  intro B D
  rw [Tape.look_of_lt _ _ j.isLt]
  change ((if dualChart then pairing A o x else coordinates A o x) (slotTag order (s j))).val = _
  rw [he]
  cases dualChart with
  | false => rfl
  | true =>
    change (dot (gram x) (physicalColumn A o (e j))).val = ((LinearAdaptedPivot.dualChart B ha).symm x j).val
    rw [LinearAdaptedPivot.dualChart_coordinates,LinearCanonicalLabelRAM.numbered_column]

end
end AdaptiveDFT.LinearAuxiliaryCanonicalRAM


