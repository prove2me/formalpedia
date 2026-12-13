-- Prove2me | Definitions.hex_21.hex_5a.Def_DSubmissionAdaptiveNativeLinearCanonicalLabelRAM
-- name    : DSubmissionAdaptiveNativeLinearCanonicalLabelRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:02:18.240191+00:00
-- url     : https://prove2.me/theorems/215a975d-435a-5c2e-8859-cc7e2848c360
-- title:
--   D module Submission.AdaptiveNative.LinearCanonicalLabelRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1e.hex_d0.Def_DSubmissionAdaptiveNativeExplicitChartRepresentative
import Definitions.hex_f7.hex_72.Def_DSubmissionAdaptiveNativeLinearChartDescriptorRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Canonical primal and dual coordinates of a physical label

The explicit star reader supplies primal coordinates. The coordinate covector
is built directly from two comparisons at each star, since that column is one
letter update of the anchor. Duality exchanges these two tapes. -/

namespace AdaptiveDFT.LinearCanonicalLabelRAM
open AdaptiveLabelFrames AdaptiveProductChart
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open ExplicitChartRepresentative (chartTags)
noncomputable section

def miss {α : Type*} [DecidableEq α] (x y : α) : ℕ := if x=y then 0 else 1
theorem word_inj {a : ℕ} : Function.Injective (@Preparation.letterWord a) := by
  intro x y h
  rcases x with _|(_|i) <;> rcases y with _|(_|j) <;> simp_all [Preparation.letterWord,Fin.ext_iff] <;> omega
theorem missWord {a : ℕ} (x y : Letter a) : miss (Preparation.letterWord x) (Preparation.letterWord y)=miss x y := by simp [miss,word_inj.eq_iff]

variable {L a : ℕ}

theorem hamming (ha : Even a) (v w : Anchors L a) :
    dot (gram (label v)) (label w)=1+∑ i, (miss (v i) (w i):Bit) := by
  rw [label_gram ha]; congr 1; apply sum_congr rfl; intro i _; by_cases he : v i=w i <;> simp [he,miss]

theorem covector_base (ha : Even a) (A o v : Anchors L a) :
    dot (gram (label v)) (physicalColumn A o none)=1+∑ i, (miss (v i) (A i):Bit) := by
  rw [physicalColumn,vector_base,hamming ha]

theorem covector_second (A o v : Anchors L a) : dot (gram (label v)) (physicalColumn A o (some none))=1 := by
  simp [physicalColumn,vector_second,dot,unit,mul_ite,gram,label]

theorem covector_star (ha : Even a) (A o v : Anchors L a) (j : LocalTag A o) :
    dot (gram (label v)) (physicalColumn A o (some (some j))) =
      (miss (v j.1) j.2.val:Bit)+(miss (v j.1) (A j.1):Bit) := by
  obtain ⟨i,k⟩ := j
  rw [physicalColumn,vector_star]
  have hsub (x y : Ambient L a) : dot (gram (label v)) (x-y)=dot (gram (label v)) x-dot (gram (label v)) y := by
    simp [dot,mul_sub,Finset.sum_sub_distrib]
  rw [hsub,hamming ha,hamming ha,add_sub_add_left_eq_sub,←sum_sub_distrib,
    Fintype.sum_eq_single i (fun j hj => by rw [Function.update_of_ne hj,sub_self]),Function.update_self]
  simp [sub_eq_add_neg,CharTwo.neg_eq]

abbrev Bits := Ty.a w
abbrev Tags := ExplicitChartReadRAM.Tags
abbrev Out := ExplicitChartReadRAM.Output
abbrev Source := p w (p Bits (p Bits (p Bits Tags)))
abbrev Pairs := p Bits Bits
abbrev CountStep := p Pairs (p w w)
abbrev Tagged := p Pairs Tags
abbrev TagStep := p Tagged w

def fst {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .fst)
def snd {s x y : Ty} (f : Prog false s (p x y)) := f.comp (.atom .snd)
def op {s : Ty} (f : NOp) (x y : Prog false s w) := (x.fork y).comp (.atom (.int f))
def get {s t : Ty} (v : Prog false s (Ty.a t)) (i : Prog false s w) := (v.fork i).comp (.atom .look)
def len {s t : Ty} (v : Prog false s (Ty.a t)) := v.comp (.atom .len)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g x).OK z B P) :
    (run (f.fork g) x).OK (y,z) (A+(B+1)) P := hf.pass (hg.pass (Bill.one_ok _ _))
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u} {x : s.T} {y : t.T} {z : u.T}
    {A B P : ℕ} (hf : (run f x).OK y A P) (hg : (run g y).OK z B P) :
    (run (f.comp g) x).OK z (A+B+1) P := (hf.pass hg).pay (Nat.zero_le P)

def different : Prog false (p w w) w := op .add (op .lt (.atom .fst) (.atom .snd)) (op .lt (.atom .snd) (.atom .fst))
theorem different_ok (x y P : ℕ) (hP : 2≤P) : (run different (x,y)).OK (miss x y) 18 P := by
  rcases lt_trichotomy x y with hl|he|hg
  · have hn := Nat.not_lt.mpr hl.le
    refine ⟨?_,?_,?_,?_⟩ <;> simp [different,miss,op,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.word,Bill.one,hl,hn,hl.ne]
    omega
  · subst y; refine ⟨?_,?_,?_,?_⟩ <;> simp [different,miss,op,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.word,Bill.one]
  · have hn := Nat.not_lt.mpr hg.le
    refine ⟨?_,?_,?_,?_⟩ <;> simp [different,miss,op,Code.run,Atom.run,NOp.run,Bill.pass,Bill.pay,Bill.word,Bill.one,hg,hn,hg.ne']
    omega

def deltaAt : Prog false CountStep w :=
  let i := fst (.atom .snd)
  ((get (fst (.atom .fst)) i).fork (get (snd (.atom .fst)) i)).comp different
def countStep : Prog false CountStep w := op .mod (op .add (snd (.atom .snd)) deltaAt) (.atom (.lit 2))
def base : Prog false Pairs w := .loop (len (.atom .fst)) (.atom (.lit 1)) countStep

def baseWord (V A : Tape ℕ) (n : ℕ) := (1+∑ i ∈ range n, miss (V.look i 0) (A.look i 0))%2
theorem base_ok (V A : Tape ℕ) (P : ℕ) (hP : V.len+4≤P) :
    (run base (V,A)).OK (baseWord V A V.len) (90*(V.len+1)) P := by
  let f (i z : ℕ) := run countStep ((V,A),i,z)
  have hb (i : ℕ) (_ : i<V.len) : (f i (baseWord V A i)).OK (baseWord V A (i+1)) 80 P := by
    let k := baseWord V A i
    let v := V.look i 0
    let a := A.look i 0
    have hv (T : Tape ℕ) : miss (T.look i 0) (A.look i 0)≤1 := by dsimp [miss]; split <;> omega
    have hm : miss v a≤1 := hv V
    have hk : k<2 := Nat.mod_lt _ (by decide)
    have hl : (run ((get (fst (.atom .fst)) (fst (.atom .snd))).fork (get (snd (.atom .fst)) (fst (.atom .snd))) :
        Prog false CountStep (p w w)) ((V,A),i,k)).OK (v,a) 26 P := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [get,fst,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
    have hdiff := seq hl (different_ok v a P (by omega))
    have hprior : (run (snd (.atom .snd) : Prog false CountStep w) ((V,A),i,k)).OK k 3 P := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
    have hsum := ((pair hprior hdiff).pass (f:=fun z => NOp.run .add z) (Bill.word_ok (show k+miss v a≤P by omega))).pay (t:=1) (Nat.zero_le P)
    have hday := ((pair (f:=op .add (snd (.atom .snd)) deltaAt) hsum (g:=(.atom (.lit 2))) (Bill.word_ok (by omega : 2≤P))).pass
      (f:=fun z => NOp.run .mod z) (Bill.word_ok (show (k+miss v a)%2≤P by omega))).pay (t:=1) (Nat.zero_le P)
    have hres : (k+miss v a)%2=baseWord V A (i+1) := by simp [baseWord,k,v,a,sum_range_succ,Nat.add_assoc]
    rw [←hres]; exact hday.mono (by omega) le_rfl
  have hs := Bill.native_steps_ok (v:=baseWord V A) (f:=f) (fun _ => 80) V.len P (by omega) hb
  have hn : (run (len (.atom .fst) : Prog false Pairs w) (V,A)).OK V.len 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]
    omega
  have hi : (run (.atom (.lit 1) : Prog false Pairs w) (V,A)).OK (baseWord V A 0) 1 P := by
    change (Bill.word 1).OK 1 1 P; exact Bill.word_ok (by omega)
  exact ((hn.pass (hi.pass hs)).pay (t:=1) (Nat.zero_le P)).mono (by simp; omega) le_rfl

def tag : Prog false TagStep (p w w) := get (snd (.atom .fst)) (.atom .snd)
def x : Prog false TagStep w := get (fst (fst (.atom .fst))) (fst tag)
def anchorAt : Prog false TagStep w := get (snd (fst (.atom .fst))) (fst tag)
def star : Prog false TagStep w :=
  op .mod (op .add ((x.fork (snd tag)).comp different) ((x.fork anchorAt).comp different)) (.atom (.lit 2))
def covArgs : Prog false Source Tagged :=
  ((fst (.atom .snd)).fork (fst (snd (.atom .snd)))).fork (snd (snd (snd (.atom .snd))))
def starBank : Prog false Tagged Out :=
  ((Code.comp (.atom .fst) base).fork (.atom (.lit 1))).fork (.tab (len (.atom .snd)) star)

def native : Prog false Source Bits :=
  fst (((Code.atom .fst).fork (fst (.atom .snd))).comp Preparation.prepare)
def readArgs : Prog false Source ExplicitChartRepresentative.FromLetters :=
  ((Code.atom .fst).fork (fst (snd (.atom .snd)))).fork (native.fork (snd (snd (.atom .snd))))

/-- Return primal coordinates and all canonical pairings, each with the two
common entries and the supplied ordered list of star entries. -/
def prepare : Prog false Source (p Out Out) :=
  (readArgs.comp ExplicitChartRepresentative.readFromLetters).fork (covArgs.comp starBank)


/-- The common entries and the supplied sequence of genuine star coordinates. -/
def output {A o : Anchors L a} (order : Fin n → LocalTag A o) (f : Tag A o → Bit) : Out.T :=
  (((f none).val,(f (some none)).val),⟨n,fun j => (f (some (some (order j)))).val⟩)
def pairing (v A o : Anchors L a) (t : Tag A o) := dot (gram (label v)) (physicalColumn A o t)
theorem letters_at (v : Anchors L a) (i : Fin L) : (Preparation.letters v).look i 0=Preparation.letterWord (v i) := Tape.look_of_lt _ _ i.isLt

theorem baseWord_eq (ha : Even a) (v A o : Anchors L a) :
    baseWord (Preparation.letters v) (Preparation.letters A) L=(pairing v A o none).val := by
  rw [pairing,covector_base ha,baseWord,←ZMod.val_natCast,←Fin.sum_univ_eq_sum_range,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
  simp only [letters_at,missWord]

theorem star_ok (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o) (j : Fin n) (P : ℕ) (hP : 4≤P) :
    (run star (((Preparation.letters v,Preparation.letters A),chartTags order),(j:ℕ))).OK
      ((pairing v A o (some (some (order j)))).val) 170 P := by
  let u : TagStep.T := (((Preparation.letters v,Preparation.letters A),chartTags order),j)
  let t := order j
  let v0 := Preparation.letterWord (v t.1)
  let a0 := Preparation.letterWord (A t.1)
  let k := Preparation.letterWord t.2.val
  have htag : (chartTags order).look j (0,0) = (t.1.val,k) := Tape.look_of_lt _ _ j.isLt
  have hz : (run x u).OK v0 30 P := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [x,tag,get,fst,snd,u,v0,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Ty.blank,htag,letters_at]
  have hA : (run anchorAt u).OK a0 30 P := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [anchorAt,tag,get,fst,snd,u,a0,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Ty.blank,htag,letters_at]
  have hk : (run (snd tag) u).OK k 15 P := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [tag,get,snd,u,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Ty.blank,htag]
  have h1 := seq (pair hz hk) (different_ok v0 k P (by omega))
  have h2 := seq (pair hz hA) (different_ok v0 a0 P (by omega))
  have hlt (z : ℕ) : miss v0 z≤1 := by dsimp [miss]; split <;> omega
  have hadd := ((pair h1 h2).pass (f:=fun z => NOp.run .add z) (Bill.word_ok (show miss v0 k+miss v0 a0≤P by have := hlt k; have := hlt a0; omega))).pay (t:=1) (Nat.zero_le P)
  have hmod := ((pair (f:=op .add ((x.fork (snd tag)).comp different) ((x.fork anchorAt).comp different)) hadd
    (g:=(.atom (.lit 2))) (Bill.word_ok (by omega : 2≤P))).pass (f:=fun z => NOp.run .mod z)
      (Bill.word_ok (show (miss v0 k+miss v0 a0)%2≤P by omega))).pay (t:=1) (Nat.zero_le P)
  have he : (miss v0 k+miss v0 a0)%2=(pairing v A o (some (some (order j)))).val := by
    rw [pairing,covector_star ha,←ZMod.val_natCast,Nat.cast_add]
    simp only [v0,a0,k,t,missWord]
  rw [←he]; exact hmod.mono (by omega) le_rfl

theorem starBank_ok (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o) (P : ℕ) (hP : L+n+4≤P) :
    (run starBank ((Preparation.letters v,Preparation.letters A),chartTags order)).OK
      (output order (pairing v A o)) (200*(L+n+2)) P := by
  let u : Tagged.T := ((Preparation.letters v,Preparation.letters A),chartTags order)
  have hp := seq (f:=(.atom .fst : Prog false Tagged Pairs)) (x:=u) (Bill.one_ok (Preparation.letters v,Preparation.letters A) P)
    (base_ok _ _ P (by change L+4≤P; omega))
  have hc := pair hp (g:=(.atom (.lit 1) : Prog false Tagged w)) (Bill.word_ok (by omega : 1≤P))
  have hl : (run (len (.atom .snd) : Prog false Tagged w) u).OK n 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,u,chartTags,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
  have hs (i : ℕ) (hi : i<n) := star_ok ha v A o order ⟨i,hi⟩ P (by omega)
  let f (i : ℕ) := if hi : i<n then (pairing v A o (some (some (order ⟨i,hi⟩)))).val else 0
  have hrow (i : ℕ) (hi : i<n) : (run star (u,i)).OK (f i) 170 P := by simpa only [f,dif_pos hi] using hs i hi
  have ht := Bill.tab_ok (fun _ => 170) n P 0 (by omega) hrow
  have h := pair hc (g:=.tab (len (.atom .snd)) star) ((hl.pass ht).pay (t:=1) (Nat.zero_le P))
  have eqBase := baseWord_eq ha v A o
  have eqSec : (pairing v A o (some none)).val=1 := by rw [pairing,covector_second]; rfl
  have eqTape : Tape.tab n f = (⟨n,fun j => (pairing v A o (some (some (order j)))).val⟩ : Tape ℕ) := by
    unfold Tape.tab; congr 1; funext j; simp [f,j.isLt]
  change (run starBank u).OK (((pairing v A o none).val,(pairing v A o (some none)).val),_) _ _
  rw [←eqBase,eqSec,←eqTape]; exact h.mono (by simp [show (Preparation.letters v).len=L from rfl]; omega) le_rfl

/-- The physical input contains only letter words, the omitted letters, and a
short tag directory. Both primal coordinates and Gram-dual coordinates are computed. -/
theorem prepare_ok (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o) :
    (run prepare (a,Preparation.letters v,Preparation.letters A,Preparation.letters o,chartTags order)).OK
      (output order (coordinates A o (label v)),output order (pairing v A o))
      (4000*(L+1)*(a+3)+600*(n+1)) (Preparation.wordBound a L+L*a+L+a+n+25) := by
  let P := Preparation.wordBound a L+L*a+L+a+n+25
  let u : Source.T := (a,Preparation.letters v,Preparation.letters A,Preparation.letters o,chartTags order)
  have hin : (run ((Code.atom .fst).fork (fst (.atom .snd)) : Prog false Source Preparation.Input) u).OK
      (a,Preparation.letters v) 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hp := (Preparation.label_ok ha v).mono le_rfl (show _≤P by dsimp [P]; omega)
  have hv := seq (seq hin hp) (g:=(.atom .fst)) (Bill.one_ok (AdaptiveLabelFrames.RAM.pack (AdaptiveLabelFrames.RAM.layout L a) (label v)) P)
  have hi : (run ((Code.atom .fst).fork (fst (snd (.atom .snd))) : Prog false Source Preparation.Input) u).OK
      (a,Preparation.letters A) 7 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hmeta : (run (snd (snd (.atom .snd)) : Prog false Source (p Bits Tags)) u).OK (Preparation.letters o,chartTags order) 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have args := pair hi (pair hv hmeta)
  have hr := (ExplicitChartRepresentative.read_from_letters_ok ha A o (label v) order).mono le_rfl
    (show max (Preparation.wordBound a L) (L*a+2+L+a+n+10) ≤ P by dsimp [P]; omega)
  have hargs : (run covArgs u).OK ((Preparation.letters v,Preparation.letters A),chartTags order) 22 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [covArgs,fst,snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have h := pair (seq args hr) (seq hargs (starBank_ok ha v A o order P (by dsimp [P]; omega)))
  exact h.mono (by nlinarith [Nat.zero_le (L*a)]) le_rfl

abbrev Slot (n : ℕ) := Option (Option (Fin n))
def slotWord {n : ℕ} : Slot n → ℕ
  | none => 0
  | some none => 1
  | some (some j) => j.val+2

def slotTag {A o : Anchors L a} (order : Fin n → LocalTag A o) : Slot n → Tag A o
  | none => none
  | some none => some none
  | some (some j) => some (some (order j))

def slotWords (s : Fin d → Slot n) : Tape ℕ := ⟨d,fun j => slotWord (s j)⟩
def flat {A o : Anchors L a} (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (f : Tag A o → Bit) : Tape ℕ :=
  ⟨d,fun j => (f (slotTag order (s j))).val⟩
abbrev FlatIn := p Bits Out
abbrev FlatRow := p FlatIn w
def key : Prog false FlatRow w := get (fst (.atom .fst)) (.atom .snd)
def readEntry : Prog false FlatRow w :=
  let b := snd (.atom .fst)
  .ifz key (fst (fst b)) (.ifz (op .sub key (.atom (.lit 1))) (snd (fst b)) (get (snd b) (op .sub key (.atom (.lit 2)))))
/-- Read the chart outputs in the numbered slot order. -/
def flatten : Prog false FlatIn Bits := .tab (len (.atom .fst)) readEntry

/-- Flattening implements the supplied numbering with a linear allocation bill. -/
theorem flatten_ok {A o : Anchors L a} (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (f : Tag A o → Bit)
    (P : ℕ) (hP : d+n+3≤P) : (run flatten (slotWords s,output order f)).OK (flat order s f) (100*(d+1)) P := by
  let u : FlatIn.T := (slotWords s,output order f)
  have hrow (j : Fin d) : (run readEntry (u,j)).OK (f (slotTag order (s j))).val 85 P := by
    have hkey : (slotWords s).look j 0=slotWord (s j) := Tape.look_of_lt _ _ j.isLt
    rcases h : s j with _|(_|k)
    · refine ⟨?_,?_,?_,?_⟩ <;> simp [readEntry,key,slotTag,slotWord,get,fst,snd,op,u,output,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Ty.blank,hkey,h]
    · refine ⟨?_,?_,?_,?_⟩ <;> simp [readEntry,key,slotTag,slotWord,get,fst,snd,op,u,output,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank,hkey,h]
      omega
    · have hk := k.isLt
      refine ⟨?_,?_,?_,?_⟩ <;> simp [readEntry,key,slotTag,slotWord,get,fst,snd,op,u,output,Code.run,Atom.run,NOp.run,Bill.pay,Bill.pass,Bill.one,Bill.word,Ty.blank,hkey,h,hk]
      omega
  let T := flat order s f
  have hr (j : ℕ) (hj : j<d) : (run readEntry (u,j)).OK (T.look j 0) 85 P := by
    rw [Tape.look_of_lt T 0 hj]; exact hrow ⟨j,hj⟩
  have ht := Bill.tab_ok (fun _ => 85) d P 0 (by omega) hr
  have hl : (run (len (.atom .fst) : Prog false FlatIn w) u).OK d 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [len,u,slotWords,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one,Bill.word]; omega
  have eqs : Tape.tab d (fun j => T.look j 0)=T := by
    unfold T flat Tape.tab; congr 1; funext j; exact Tape.look_of_lt _ _ j.isLt
  rw [show flat order s f=T from rfl,←eqs]
  exact ((hl.pass ht).pay (t:=1) (Nat.zero_le P)).mono (by simp; omega) le_rfl

abbrev FlatSource := p (p Source Bits) w
abbrev Unordered := p Bits (p Out Out)
def one (first : Bool) : Prog false Unordered Bits :=
  let b := if first then (fst (.atom .snd) : Prog false Unordered Out) else snd (.atom .snd)
  (Code.fork (.atom .fst) b).comp flatten
def flattenBoth : Prog false Unordered (p Bits Bits) := (one true).fork (one false)
def swap : Prog false (p Bits Bits) (p Bits Bits) := .fork (.atom .snd) (.atom .fst)
def orderBits : Prog false (p (p Bits Bits) w) (p Bits Bits) := .ifz (.atom .snd) (.atom .fst) (.comp (.atom .fst) swap)
def before : Prog false FlatSource Unordered := (snd (.atom .fst)).fork ((fst (.atom .fst)).comp prepare)

/-- Generate both coefficient tapes in the supplied slot order. The dual
orientation interchanges the covector and coordinate roles. -/
def prepareFlat : Prog false FlatSource (p Bits Bits) := (Code.fork (before.comp flattenBoth) (.atom .snd)).comp orderBits

def physical (v A o : Anchors L a) (order : Fin n → LocalTag A o) : Source.T :=
  (a,Preparation.letters v,Preparation.letters A,Preparation.letters o,chartTags order)

def ordered (dual : Bool) (x y : Tape ℕ) := if dual then (y,x) else (x,y)

theorem prepareFlat_ok (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o) (s : Fin d → Slot n)
    (dual : Bool) :
    (run prepareFlat ((physical v A o order,slotWords s),dual.toNat)).OK
      (ordered dual (flat order s (coordinates A o (label v))) (flat order s (pairing v A o)))
      (4000*(L+1)*(a+3)+600*(n+1)+220*(d+1)+60) (Preparation.wordBound a L+L*a+L+a+n+d+30) := by
  let P := Preparation.wordBound a L+L*a+L+a+n+d+30
  let u : FlatSource.T := ((physical v A o order,slotWords s),dual.toNat)
  let X := coordinates A o (label v)
  let Y := pairing v A o
  let v1 : Unordered.T := (slotWords s,output order X,output order Y)
  have hr := (prepare_ok ha v A o order).mono le_rfl (show _≤P by dsimp [P]; omega)
  have hfirst : (run (fst (.atom .fst) : Prog false FlatSource Source) u).OK (physical v A o order) 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hslot : (run (snd (.atom .fst) : Prog false FlatSource Bits) u).OK (slotWords s) 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hbefore := pair hslot (seq hfirst hr)
  have ha1 : (run ((Code.atom .fst).fork (fst (.atom .snd)) : Prog false Unordered FlatIn) v1).OK (slotWords s,output order X) 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have ha2 : (run ((Code.atom .fst).fork (snd (.atom .snd)) : Prog false Unordered FlatIn) v1).OK (slotWords s,output order Y) 5 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hP : d+n+3≤P := by dsimp [P]; omega
  have hxs := seq ha1 (flatten_ok order s X P hP)
  have hys := seq ha2 (flatten_ok order s Y P hP)
  have hargs := pair (seq hbefore (g:=flattenBoth) (pair hxs hys)) (g:=(.atom .snd)) (Bill.one_ok dual.toNat P)
  have horder : (run orderBits ((flat order s X,flat order s Y),dual.toNat)).OK (ordered dual (flat order s X) (flat order s Y)) 10 P := by
    cases dual <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [orderBits,swap,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  exact (seq hargs horder).mono (by omega) le_rfl

/-- Reindex the explicit chart by its numbered physical slots. -/
def numberedChart (ha : Even a) (A o : Anchors L a) (ho : ∀ i,A i≠o i) (e : Fin d ≃ Tag A o) :=
  (LinearEquiv.funCongrLeft Bit Bit e).symm.trans (AdaptiveProductChart.chart ha A o ho).symm

/-- A numbered canonical unit synthesizes to its physical anchor or star column. -/
theorem numbered_column (ha : Even a) (A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (e : Fin d ≃ Tag A o) (j : Fin d) : numberedChart ha A o ho e (unit j)=physicalColumn A o (e j) := by
  change vector A o (fun t => unit j (e.symm t))=vector A o (fun t => if t=e j then 1 else 0)
  congr 1; funext t; simp [unit,Equiv.symm_apply_eq]

theorem selfAdjoint (x y : Ambient L a) : dot (gram x) y=dot (gram y) x := by
  have blockFlip (u v : Fin a → Bit) : (∑ i,blockImage u i*v i)=∑ i,blockImage v i*u i := by
    simp only [blockImage,add_mul,sum_add_distrib,←Finset.mul_sum]
    rw [mul_comm (∑ i,u i)]; congr 1; apply sum_congr rfl; intro i _; ring
  unfold dot
  simp only [Fintype.sum_option,Fintype.sum_prod_type,gram]
  have h : (∑ i : Fin L, ∑ j : Fin a, blockImage (fun k => x (some (some (i,k)))) j*y (some (some (i,j)))) =
      ∑ i : Fin L, ∑ j : Fin a, blockImage (fun k => y (some (some (i,k)))) j*x (some (some (i,j))) := by
    apply sum_congr rfl; intro i _; exact blockFlip _ _
  rw [h]; ring

/-- Both orientations of the coefficient directory agree with the actual
canonical chart or its Gram-dual chart. The numbering can rotate the dual
prefix before giving the slots to RAM. -/
theorem flat_coordinates (ha : Even a) (v A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (e : Fin d ≃ Tag A o)
    (he : ∀ i,slotTag order (s i)=e i) (dual : Bool) (j : Fin d) :
    let B := numberedChart ha A o ho e
    let D := if dual then LinearAdaptedPivot.dualChart B ha else B
    let T := ordered dual (flat order s (coordinates A o (label v))) (flat order s (pairing v A o))
    ((T.1.look j 0:Bit),(T.2.look j 0:Bit)) =
      (D.symm (label v) j,dot (gram (label v)) (D (unit j))) := by
  intro B D T
  have hf (f : Tag A o → Bit) : ((flat order s f).look j 0:Bit)=f (e j) := by
    rw [Tape.look_of_lt _ _ j.isLt]; change (((f (slotTag order (s j))).val:ℕ):Bit)=_; rw [he,ZMod.natCast_zmod_val]
  have h1 : B.symm (label v) j=coordinates A o (label v) (e j) := rfl
  have h2 := numbered_column ha A o ho e j
  change B (unit j)=physicalColumn A o (e j) at h2
  cases dual with
  | false =>
      change (((flat order s (coordinates A o (label v))).look j 0:Bit),((flat order s (pairing v A o)).look j 0:Bit)) = _
      rw [hf,hf]; exact Prod.ext h1.symm (by change _=dot _ (B (unit j)); rw [h2]; rfl)
  | true =>
      change (((flat order s (pairing v A o)).look j 0:Bit),((flat order s (coordinates A o (label v))).look j 0:Bit)) = _
      rw [hf,hf]
      apply Prod.ext
      · change pairing v A o (e j)=(LinearAdaptedPivot.dualChart B ha).symm (label v) j
        rw [LinearAdaptedPivot.dualChart_coordinates,h2]; rfl
      · change coordinates A o (label v) (e j)=dot (gram (label v)) (LinearAdaptedPivot.dualChart B ha (unit j))
        rw [LinearAdaptedPivot.dualChart_column,selfAdjoint,LinearAdaptedPivot.dualColumn_read B ha,h1]

theorem flat_binary {A o : Anchors L a} (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (f : Tag A o → Bit) :
    LinearChartDescriptorRAM.Binary (flat order s f) := by
  intro j hj
  rw [Tape.look_of_lt _ _ hj]
  exact (f (slotTag order (s ⟨j,hj⟩))).val_lt

abbrev RouteIn := p (p LinearPhysicalRouteRAM.Geom w) (p FlatSource w)
def assemble : Prog false RouteIn LinearChartDescriptorRAM.RouteInput :=
  let g := fst (.atom .fst)
  let h := snd (.atom .fst)
  let f := snd (.atom .snd)
  (g.fork (h.fork ((fst (.atom .snd)).comp prepareFlat))).fork f

/-- From a physical endpoint label and a numbered product chart to its complete
signed routing tape, including pivot search, paired alignment and column lifting. -/
def compile : Prog false RouteIn (Ty.a AdaptiveSignedRoutingRAM.Cell) := assemble.comp LinearChartDescriptorRAM.route

theorem compile_ok (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o) (slots : Fin d → Slot n)
    (dual : Bool) (h p lowBits highBits f : ℕ) :
    let T := ordered dual (flat order slots (coordinates A o (label v))) (flat order slots (pairing v A o))
    let s : LinearPhysicalRouteRAM.Shape := ⟨LinearChartDescriptorRAM.layout h p T.1 T.2,lowBits,highBits,dual⟩
    LinearChartDescriptorRAM.First T.1 h p →
    (run compile ((s.words,h),((physical v A o order,slotWords slots),dual.toNat),f)).OK (s.table f)
      (s.digitWork+600*(s.V^f+1)+920*(d+1)+4000*(L+1)*(a+3)+600*(n+1)+110)
      (s.digitPeak+s.V^f+2^d+3*d+Preparation.wordBound a L+L*a+L+a+n+60) := by
  intro T s hp
  let P := s.digitPeak+s.V^f+2^d+3*d+Preparation.wordBound a L+L*a+L+a+n+60
  let u : RouteIn.T := ((s.words,h),((physical v A o order,slotWords slots),dual.toNat),f)
  have h1 := flat_binary order slots (coordinates A o (label v))
  have h2 := flat_binary order slots (pairing v A o)
  have hb : LinearChartDescriptorRAM.Binary T.1 ∧ LinearChartDescriptorRAM.Binary T.2 ∧ T.1.len=d ∧ T.2.len=d := by
    cases dual
    · exact ⟨h1,h2,rfl,rfl⟩
    · exact ⟨h2,h1,rfl,rfl⟩
  have hflatPeak : Preparation.wordBound a L+L*a+L+a+n+d+30≤P := by
    dsimp [P]
    calc
      _ ≤ (Preparation.wordBound a L+L*a+L+a+n+d+30) + (s.digitPeak+s.V^f+2^d+2*d+30) := Nat.le_add_right _ _
      _ = _ := by ring
  have hflat := (prepareFlat_ok ha v A o order slots dual).mono le_rfl hflatPeak
  have hsrc : (run (fst (.atom .snd) : Prog false RouteIn FlatSource) u).OK ((physical v A o order,slotWords slots),dual.toNat) 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hg : (run (fst (.atom .fst) : Prog false RouteIn LinearPhysicalRouteRAM.Geom) u).OK s.words 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hh : (run (snd (.atom .fst) : Prog false RouteIn w) u).OK h 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hf : (run (snd (.atom .snd) : Prog false RouteIn w) u).OK f 3 P := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.pay,Bill.pass,Bill.one]
  have hargs := pair (pair hg (pair hh (seq hsrc hflat))) hf
  have hr := LinearChartDescriptorRAM.route_ok h p lowBits highBits f dual T.1 T.2 hp (hb.2.2.1.trans hb.2.2.2.symm) hb.1 hb.2.1
  change (run LinearChartDescriptorRAM.route ((s.words,(h,T.1,T.2)),f)).OK (s.table f) (s.digitWork+600*(s.V^f+1)+700*(T.1.len+1)+25) (s.digitPeak+s.V^f+2^T.1.len+2*T.1.len+25) at hr
  rw [hb.2.2.1] at hr
  exact (seq hargs (hr.mono le_rfl (show _≤P by dsimp [P]; omega))).mono (by omega) le_rfl

/-- A physical endpoint orthogonal to the designated prefix always satisfies
the scan precondition, for primal and rotated dual slot orders alike. -/
theorem pivot_of_orthogonal (ha : Even a) (v A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (order : Fin n → LocalTag A o) (slots : Fin d → Slot n) (e : Fin d ≃ Tag A o)
    (he : ∀ i,slotTag order (slots i)=e i) (dual : Bool) (h : ℕ) :
    let B := numberedChart ha A o ho e
    let D := if dual then LinearAdaptedPivot.dualChart B ha else B
    let T := ordered dual (flat order slots (coordinates A o (label v))) (flat order slots (pairing v A o))
    (∀ j : Fin d, j.val<h → dot (gram (label v)) (D (unit j))=0) → ∃ p, LinearChartDescriptorRAM.First T.1 h p := by
  intro B D T hortho
  let c := LinearAdaptedPivot.pairing (gram (label v))
  have norm : c (label v)=1 := label_norm ha v
  have hread (j : Fin d) := congrArg Prod.fst (flat_coordinates ha v A o ho order slots e he dual j)
  cases dual
  · exact LinearChartDescriptorRAM.first_exists _ h (flat_binary _ _ _) B (label v) c norm hread hortho
  · exact LinearChartDescriptorRAM.first_exists _ h (flat_binary _ _ _) (LinearAdaptedPivot.dualChart B ha) (label v) c norm hread hortho

/-- At positive column count the complete table setup is linear in the final
physical row volume, in addition to the short label and chart setup. -/
theorem compile_work (ha : Even a) (v A o : Anchors L a) (order : Fin n → LocalTag A o) (slots : Fin d → Slot n)
    (dual : Bool) (h p lowBits highBits f : ℕ) (hf : 1≤f) :
    let T := ordered dual (flat order slots (coordinates A o (label v))) (flat order slots (pairing v A o))
    let s : LinearPhysicalRouteRAM.Shape := ⟨LinearChartDescriptorRAM.layout h p T.1 T.2,lowBits,highBits,dual⟩
    LinearChartDescriptorRAM.First T.1 h p →
    (run compile ((s.words,h),((physical v A o order,slotWords slots),dual.toNat),f)).work ≤
      5600*(s.V^f+1)+920*(d+1)+4000*(L+1)*(a+3)+600*(n+1)+110 := by
  intro T s hp
  have ht := (compile_ok ha v A o order slots dual h p lowBits highBits f hp).time
  apply ht.trans
  change s.digitWork+600*(s.V^f+1)+920*(d+1)+4000*(L+1)*(a+3)+600*(n+1)+110 ≤ _
  have hV : 0<s.V := by dsimp [LinearPhysicalRouteRAM.Shape.V,LinearPhysicalRouteRAM.Shape.span,
    LinearPhysicalRouteRAM.Shape.J,LinearPhysicalRouteRAM.Shape.K,LinearPhysicalRouteRAM.Shape.T]; positivity
  have hpow := Nat.pow_le_pow_right hV hf
  rw [pow_one] at hpow
  have hd := LinearPhysicalRouteRAM.digitWork_le s
  omega

end
end AdaptiveDFT.LinearCanonicalLabelRAM


