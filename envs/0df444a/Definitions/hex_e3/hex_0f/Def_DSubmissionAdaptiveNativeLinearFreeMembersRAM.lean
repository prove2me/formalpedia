-- Prove2me | Definitions.hex_e3.hex_0f.Def_DSubmissionAdaptiveNativeLinearFreeMembersRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeMembersRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:56:53.955052+00:00
-- url     : https://prove2.me/theorems/e30f0f3b-c217-5c01-b233-c5c33ed5a5b3
-- title:
--   D module Submission.AdaptiveNative.LinearFreeMembersRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7d.hex_62.Def_DSubmissionAdaptiveNativeLinearFreeCosetWordsRAM
import Definitions.hex_dd.hex_6e.Def_DSubmissionAdaptiveNativeChargedFrameWordsRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Prepare both endpoint-label tapes of an active free rectangle

The round index addresses the form history. Both sides share the resulting
translated-kernel bank and use the same row numbering as its Walsh spectrum.
Inserting the common outside letters yields the physical ambient label IDs
and their high-coordinate-first word tapes. -/

namespace AdaptiveDFT.LinearFreeMembersRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover (Bits)
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearFreeDescriptorsRAM (Descriptor Family)
open LinearCosetDifferenceRAM (ordered livePivots livePivots_least)
open LinearCoverLiveSpectrumRAM (active colours spectra)
open LinearFreeCosetWordsRAM (packed shape)
open LinearChargedMembersRAM (weave)
noncomputable section

abbrev Rows := LinearCoverScoreRAM.Rows
abbrev Bank := LinearCoverScoreRAM.DifferenceBank
abbrev Words := ChargedFrameBanksRAM.Words
abbrev Input := p (p w w) (p Family Descriptor)
abbrev Header := p (p w w) w
abbrev Ready := p Header (p Descriptor Bank)
abbrev Cell := p Ready w
abbrev Output := p Words Words
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := (f.fork g).comp (.atom (.int o))
def get {s u : Ty} (f : Prog false s (Ty.a u)) (i : Prog false s w) := (f.fork i).comp (.atom .look)
def len {s u : Ty} (f : Prog false s (Ty.a u)) := f.comp (.atom .len)

def desc : Prog false Input Descriptor := snd (.atom .snd)
def roundArgs : Prog false Input LinearCosetDifferenceRAM.Generator :=
  (snd (.atom .fst)).fork (get (fst (fst (.atom .snd))) (snd (fst desc)))
def pow2 {s : Ty} (n : Prog false s w) := ((lit 2).fork n).comp LinearCoverInitialRAM.power
def header : Prog false Input Header :=
  ((fst (.atom .fst)).fork (pow2 (op .add (snd (.atom .fst)) (lit 1)))).fork (pow2 (fst (.atom .fst)))
def setup : Prog false Input Ready := header.fork (desc.fork (roundArgs.comp LinearCosetDifferenceRAM.enumerate))
def data : Prog false Cell Bank := snd (snd (.atom .fst))
def key : Prog false Cell Descriptor := fst (snd (.atom .fst))
def head : Prog false Cell Header := fst (.atom .fst)
def cosetArgs : Prog false Cell LinearFreeCosetWordsRAM.Input :=
  ((snd (fst head)).fork (snd (snd key))).fork ((get data (.atom .snd)).fork (get data (lit 0)))
def weaveArgs (dst : Bool) : Prog false Cell (p w LinearChargedMembersRAM.Input) :=
  (fst (fst head)).fork (((snd (fst head)).fork (fst (fst key))).fork
    ((snd head).fork ((cosetArgs.comp (LinearFreeCosetWordsRAM.generate dst)).fork (fst (snd key)))))
def nRows : Prog false Ready w := len (snd (.atom .snd))
def numbers (dst : Bool) : Prog false Ready (a w) := .tab nRows ((weaveArgs dst).comp LinearChargedMembersRAM.member)
def expand (dst : Bool) : Prog false Ready Words :=
  ((fst (.atom .fst)).fork (numbers dst)).comp ChargedFrameWordsRAM.compile

/-- The two endpoint label banks in the common Walsh row order. -/
def prepare : Prog false Input Output := setup.comp ((expand false).fork (expand true))

abbrev Z {s k : ℕ} (j : Fin (AdaptiveLinearCondition.roundBudget (k+1) s)) (hj : (active j).Nonempty) :=
  ordered (AdaptiveLinearCondition.forms (active j)) (livePivots _ hj) (livePivots_least _ hj)
def number (dst : Bool) (q L m f c : ℕ) (z : Tape (Tape (Tape ℕ))) (i : ℕ) :=
  weave q m L (packed dst q c (z.look i (Tape.empty _)) (z.look 0 (Tape.empty _))) f
def ids (dst : Bool) (q L m f c : ℕ) (z : Tape (Tape (Tape ℕ))) := Tape.tab z.len (number dst q L m f c z)
def endpoint (dst : Bool) (q L m f c : ℕ) (z : Tape (Tape (Tape ℕ))) :=
  ChargedFrameWordsRAM.decoded q L (ids dst q L m f c z)
def rowWork (L s k : ℕ) := LinearFreeCosetWordsRAM.work s (k+1)+180*(L+1)+220
def sideWork (L s k : ℕ) := (2^(s*k)+1)*(rowWork L s k+105*(L+1)^2+25)
def work (L s k : ℕ) := 2*sideWork L s k+LinearCosetDifferenceRAM.Work s k+25*(L+k+3)+150
def cap (L s k : ℕ) := LinearFreeCosetWordsRAM.cap s (k+1)+LinearCosetDifferenceRAM.Cap s k+
  2^L+(2^(k+1))^L+2^(k+1)+2^(s*k)+L+k+15

theorem extractBounds (S Q L k N : ℕ) (h : S+Q+L+k+5≤N) :
    S≤N ∧ Q≤N ∧ L≤N ∧ k+1≤N ∧ 2≤N := by omega

theorem cap_bounds (L s k : ℕ) :
    LinearFreeCosetWordsRAM.cap s (k+1)≤cap L s k ∧ LinearCosetDifferenceRAM.Cap s k≤cap L s k ∧
    (2^(k+1))^L+2^(k+1)+L+2^(s*k)+5≤cap L s k ∧ 2^L+2^(k+1)+L+k+5≤cap L s k := by
  unfold cap
  generalize LinearFreeCosetWordsRAM.cap s (k+1)=A
  generalize LinearCosetDifferenceRAM.Cap s k=B
  generalize (2:ℕ)^(k+1)=Q
  generalize (2:ℕ)^(s*k)=H
  generalize (2:ℕ)^L=S
  generalize Q^L=W
  omega

theorem ready_ok (dst : Bool) (L s k m j f c : ℕ) (z : Bank.T) (hs : s≤L) (hm : m<2^L)
    (hf : f≤(2^(k+1))^L) (hc : c<2^s) (hlen : z.len=2^(s*k))
    (hz : ∀ i<z.len, shape (z.look i (Tape.empty _)) s (k+1)) :
    (run (expand dst) (((L,2^(k+1)),2^L),((m,j),f,c),z)).OK (endpoint dst (2^(k+1)) L m f c z)
      (sideWork L s k) (cap L s k) := by
  let q := 2^(k+1)
  let N := cap L s k
  let h : Header.T := ((L,q),2^L)
  let d : Descriptor.T := ((m,j),f,c)
  let x : Ready.T := (h,d,z)
  have h₁ : LinearFreeCosetWordsRAM.cap s (k+1)≤N := (cap_bounds L s k).1
  have h₂ : q^L+q+L+z.len+5≤N := by
    rw [hlen]; exact (cap_bounds L s k).2.2.1
  have hwide : 2^L+q+L+k+5≤N := (cap_bounds L s k).2.2.2
  obtain ⟨h₃,hqN,hLN,hkN,hmin⟩ := extractBounds _ _ _ _ _ hwide
  change f≤q^L at hf
  have hh0 : 0<z.len := hlen ▸ Nat.two_pow_pos _
  have hq : 0<q := Nat.two_pow_pos _
  have hc' : 2≤N := by omega
  have hn : (run nRows x).OK z.len 5 N := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [nRows,snd,len,x,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hrow (i : ℕ) (hi : i<z.len) : (run ((weaveArgs dst).comp LinearChargedMembersRAM.member) (x,i)).OK
      (number dst q L m f c z i) (rowWork L s k) N := by
    let Y := z.look i (Tape.empty _)
    let R := z.look 0 (Tape.empty _)
    let inn := packed dst q c Y R
    have ha : (run cosetArgs (x,i)).OK ((q,c),Y,R) 60 N := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [cosetArgs,key,data,head,get,fst,snd,lit,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass]
    have hb := (LinearFreeCosetWordsRAM.generate_ok dst s (k+1) c Y R (hz i hi) (hz 0 hh0) hc).mono le_rfl h₁
    let base := (cosetArgs.comp (LinearFreeCosetWordsRAM.generate dst))
    have hbase : (run base (x,i)).OK inn (60+LinearFreeCosetWordsRAM.work s (k+1)+1) N := seq ha hb
    have args : (run (weaveArgs dst) (x,i)).OK (L,(q,m),2^L,inn,f)
        (LinearFreeCosetWordsRAM.work s (k+1)+155) N := by
      have hl : (run (fst (fst head) : Prog false Cell w) (x,i)).OK L 7 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,head,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      have hm' : (run ((snd (fst head)).fork (fst (fst key))) (x,i)).OK (q,m) 23 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,head,key,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      have hsp : (run (snd head) (x,i)).OK (2^L) 7 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,head,fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      have hfix : (run (fst (snd key)) (x,i)).OK f 10 N := by
        refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,key,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
      exact (pair hl (pair hm' (pair hsp (pair hbase hfix)))).mono (by omega) le_rfl
    have hYR := (hz i hi).1
    have hint : inn < q^s := by
      change LinearFreeCosetWordsRAM.join q _ Y.len<q^s
      rw [←hYR]
      exact LinearFreeCosetWordsRAM.join_lt q _ _ hq le_rfl (fun l hl =>
        LinearFreeCosetWordsRAM.letters_bound dst s (k+1) c Y R (hz i hi) l (hYR ▸ hl))
    have hmemb := LinearChargedMembersRAM.member_ok q m L inn f N hq hc' (by omega) (by omega) h₃
      (by omega) ((hint.le.trans (Nat.pow_le_pow_right hq hs)).trans (by omega)) (by omega)
    exact (seq args hmemb).mono (by dsimp [rowWork]; omega) le_rfl
  have hnums := tabulate nRows _ x z.len 5 (rowWork L s k) N _ (by omega) hn hrow
  have hh : (run (fst (.atom .fst) : Prog false Ready (p w w)) x).OK (L,q) 3 N := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  let I := ids dst q L m f c z
  have hbound (i : ℕ) (hi : i<I.len) : I.look i 0<q^L := by
    change i<z.len at hi
    rw [show I=ids dst q L m f c z from rfl,ids,Tape.look_tab,if_pos hi]
    exact LinearChargedMembersRAM.weave_lt q m L _ _ hq
  have he := (ChargedFrameWordsRAM.compile_ok q L I hq hbound).mono le_rfl h₂
  exact (seq (pair hh hnums) he).mono (by change _+100*(z.len+1)*(L+1)^2+1≤_; rw [hlen]; dsimp [sideWork]; ring_nf; omega) le_rfl

theorem prepare_ok {s k : ℕ} (L m f c : ℕ) (j : Fin (AdaptiveLinearCondition.roundBudget (k+1) s))
    (hj : (active j).Nonempty) (hs : s≤L) (hm : m<2^L) (hf : f≤(2^(k+1))^L) (hc : c<2^s) :
    let d : Descriptor.T := ((m,j.val),f,c)
    let z := Z j hj
    let q := 2^(k+1)
    (run prepare ((L,k),(colours s k,spectra s k),d)).OK
      (endpoint false q L m f c z,endpoint true q L m f c z) (work L s k) (cap L s k) := by
  intro d z q
  let n := cap L s k
  let x : Input.T := ((L,k),(colours s k,spectra s k),d)
  have hh : LinearCosetDifferenceRAM.Cap s k≤n := (cap_bounds L s k).2.1
  have hcap : 2^L+q+L+k+5≤n := (cap_bounds L s k).2.2.2
  obtain ⟨hSval,hqval,hLN,hkN,hmin⟩ := extractBounds _ _ _ _ _ hcap
  have hr : (colours s k).look j.val (Tape.empty _)=LinearCoverScoreRAM.tupleCoefficients (AdaptiveLinearCondition.filled (active j)) := by
    simp [colours,LinearCoverFamilyRAM.history,Tape.look_tab,j.isLt,active]
  have hround : (run roundArgs x).OK (k,LinearCoverScoreRAM.tupleCoefficients (AdaptiveLinearCondition.filled (active j))) 25 n := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [roundArgs,desc,fst,snd,get,x,d,Ty.blank,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass,hr]
  have hbank := seq hround ((LinearCosetDifferenceRAM.enumerate_live _ hj).mono le_rfl hh)
  have hqarg : (run ((lit 2).fork (op .add (snd (.atom .fst)) (lit 1)) : Prog false Input (p w w)) x).OK (2,k+1) 15 n := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [op,lit,snd,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hsarg : (run ((lit 2).fork (fst (.atom .fst)) : Prog false Input (p w w)) x).OK (2,L) 10 n := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [lit,fst,Code.run,Atom.run,Bill.one,Bill.word,Bill.pay,Bill.pass]; omega
  have hL : (run (fst (.atom .fst) : Prog false Input w) x).OK L 3 n := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hhead := pair (pair hL (seq hqarg (LinearCoverInitialRAM.power_ok 2 (k+1) n (by decide) (by omega) hqval)))
    (seq hsarg (LinearCoverInitialRAM.power_ok 2 L n (by decide) (by omega) hSval))
  have hd : (run desc x).OK d 3 n := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [desc,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hinit := pair hhead (pair hd hbank)
  have hshape (i : ℕ) (hi : i<z.len) : shape (z.look i (Tape.empty _)) s (k+1) := by
    rw [Tape.look_of_lt _ _ hi]; apply LinearFreeCosetWordsRAM.tuple_shape
  have hside (dst : Bool) := ready_ok dst L s k m j.val f c z hs hm hf hc rfl hshape
  exact (seq (f:=setup) hinit (pair (hside false) (hside true))).mono (by dsimp [work]; omega) le_rfl

/-- The argument record is read directly from the occupied output of the
closed descriptor planner. The mask, round, shared letters and colour digits
are recovered by the same mixed-radix address as the spectrum lookup. -/
theorem prepare_occupied (L k v g j f c : ℕ) (hv : v<LinearFreeDescriptorsRAM.oddCount L)
    (hg : g<L.choose (2*v+1)) (hj : j<LinearFreeDescriptorsRAM.live (2*v+1) k)
    (hf : f<LinearFreeDescriptorsRAM.outside L k (2*v+1)) (hc : c<2^(2*v+1)) :
    let s := 2*v+1
    let fee := LinearFreeDescriptorsRAM.live s k
    let i := LinearFreeDescriptorsRAM.rank fee (LinearFreeDescriptorsRAM.outside L k s) (2^s) g j f c
    let U := ((run LinearFreeDescriptorsRAM.compile (L,k)).val.look v LinearFreeDescriptorsRAM.Output.blank)
    let jr : Fin (AdaptiveLinearCondition.roundBudget (k+1) s) := ⟨j,hj.trans_le (LinearFreeDescriptorsRAM.live_le s k)⟩
    let z := Z jr ((LinearFreeDescriptorsRAM.lt_live_iff jr).1 hj)
    let q := 2^(k+1)
    let m := (SparseMiddleGradesRAM.grade L s).look g 0
    (run prepare ((L,k),U.1,U.2.look i Descriptor.blank)).OK
      (endpoint false q L m f c z,endpoint true q L m f c z) (work L s k) (cap L s k) := by
  intro s fee i U jr z q m
  have hs : s≤L := by dsimp [s,LinearFreeDescriptorsRAM.oddCount] at *; omega
  have hD : U.2.look i Descriptor.blank=((m,j),f,c) := LinearFreeDescriptorsRAM.compile_read L k v g j f c hv hg hj hf hc
  have hF : U.1=(colours s k,spectra s k) := by
    dsimp only [U]
    rw [(LinearFreeDescriptorsRAM.compile_ok L k).result,LinearFreeDescriptorsRAM.family,Tape.look_tab,if_pos hv]
    rfl
  have hfix : f≤q^L := by
    have hf' : f<q^(L-s) := by
      simpa [q,LinearFreeDescriptorsRAM.outside,LinearFreeDescriptorsRAM.fixedBits,pow_mul] using hf
    exact hf'.le.trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.sub_le ..))
  rw [hF,hD]
  exact prepare_ok L m f c jr ((LinearFreeDescriptorsRAM.lt_live_iff jr).1 hj) hs (SparseMiddleGradesRAM.grade_bound ..) hfix hc

theorem read_member {s k : ℕ} (j : Fin (AdaptiveLinearCondition.roundBudget (k+1) s)) (hj : (active j).Nonempty)
    (L m f : ℕ) (c : Bits (Fin s)) (u : Bits (Fin (s*k))) (dst : Bool) :
    let q := 2^(k+1)
    let z := Z j hj
    let t := FlatLabelConvolutionRAM.pack (s*k) u
    let C := FlatLabelConvolutionRAM.pack s c
    let a := AdaptiveLinearCondition.forms (active j)
    let p := livePivots (active j) hj
    let vc := if dst then c+1 else c
    let digits : Tape ℕ := ⟨s,fun i => LinearChartDescriptorRAM.word
      (LinearCoverScoreRAM.difference (AdaptiveLinearCover.cosetLabel a p vc (LinearCosetDifferenceOrder.coordinates p u) i)) (k+1)⟩
    let x := weave q m L (LinearFreeCosetWordsRAM.join q digits s) f
    (endpoint dst q L m f C z).look t (0,Tape.empty _)=(x,Tape.tab L (ChargedFrameWordsRAM.digit q L x)) := by
  intro q z t C a p vc digits x
  have hb : t<z.len := FlatLabelConvolutionRAM.pack_lt _ _
  let hE := livePivots_least (active j) hj
  have hread := LinearCosetDifferenceRAM.ordered_read a p hE u (Tape.empty _)
  have hzero := LinearCosetDifferenceRAM.ordered_read a p hE 0 (Tape.empty _)
  rw [LinearFreeCosetWordsRAM.flat_zero] at hzero
  have hletters : LinearFreeCosetWordsRAM.letters dst C (z.look t (Tape.empty _)) (z.look 0 (Tape.empty _))=digits := by
    rw [show z.look t (Tape.empty _)=_ from hread,show z.look 0 (Tape.empty _)=_ from hzero]
    apply Tape.ext_look (by rfl) 0
    intro l hl
    let i : Fin s := ⟨l,hl⟩
    rw [Tape.look_of_lt digits _ i.isLt]
    exact LinearFreeCosetWordsRAM.letters_coset a p hE.1 c u i dst
  have hsize : (z.look t (Tape.empty _)).len=s := congrArg Tape.len hread
  have hn : number dst q L m f C z t=x := by
    change weave q m L (LinearFreeCosetWordsRAM.join q _ _) f=_
    rw [hletters,hsize]
  unfold endpoint ChargedFrameWordsRAM.decoded
  rw [Tape.look_tab,if_pos (show t<(ids dst q L m f C z).len from hb),ids,Tape.look_tab,if_pos hb,hn]

end
end AdaptiveDFT.LinearFreeMembersRAM


