-- Prove2me | Definitions.hex_ae.hex_91.Def_DSubmissionAdaptiveNativeLinearFreeDescriptorsRAM
-- name    : DSubmissionAdaptiveNativeLinearFreeDescriptorsRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:06:05.673268+00:00
-- url     : https://prove2.me/theorems/ae915990-d238-5734-ad7b-98adc298b24d
-- title:
--   D module Submission.AdaptiveNative.LinearFreeDescriptorsRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ad.hex_e2.Def_DSubmissionAdaptiveNativeLinearCoverLiveSpectrumRAM
import Definitions.hex_d3.hex_bb.Def_DSubmissionAdaptiveNativeSparseMiddleGradesRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Active free-rectangle descriptors in mixed-radix order

A descriptor records the differing-coordinate mask, the first-hit round,
the common letters outside the mask and the source colours on the mask.
The last two fields are ordinary high-bit-first packed words. Empty spectra
are the exhausted suffix of a colour family. Counting its occupied prefix
once lets all the descriptor lookups use direct mixed-radix addressing.
-/

namespace AdaptiveDFT.LinearFreeDescriptorsRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCondition (Difference rounds roundBudget)
open LinearCoverLiveSpectrumRAM (Spectra spectra active alphabet)
open SparseMiddleGradesRAM (grade grade_len)
noncomputable section

def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork f i) (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) := Code.comp (.fork f g) (.atom (.int o))
def len {s u : Ty} (f : Prog false s (a u)) := Code.comp f (.atom .len)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

def livePrefix (s k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => by classical exact if (rounds (alphabet s k) n).Nonempty then n+1 else livePrefix s k n

def live (s k : ℕ) := livePrefix s k (roundBudget (k+1) s)

theorem livePrefix_le (s k n : ℕ) : livePrefix s k n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [livePrefix]; split <;> omega

theorem live_le (s k : ℕ) : live s k ≤ roundBudget (k+1) s := livePrefix_le ..

theorem earlier {s k i j : ℕ} (hij : i≤j) :
    rounds (alphabet s k) j ⊆ rounds (alphabet s k) i := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact (sdiff_subset (s:=rounds (alphabet s k) j)).trans ih

theorem livePrefix_iff (s k n i : ℕ) (hi : i<n) :
    i<livePrefix s k n ↔ (rounds (alphabet s k) i).Nonempty := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    rw [livePrefix]
    by_cases h : (rounds (alphabet s k) n).Nonempty
    · rw [if_pos h]
      exact ⟨fun _ => h.mono (earlier (by omega)), fun _ => hi⟩
    · rw [if_neg h]
      by_cases hlt : i<n
      · exact ih hlt
      · have he : i=n := by omega
        subst i
        exact ⟨fun hn => False.elim (Nat.not_lt_of_le (livePrefix_le s k n) hn),fun hn => (h hn).elim⟩

theorem lt_live_iff {s k : ℕ} (j : Fin (roundBudget (k+1) s)) :
    j.val<live s k ↔ (active j).Nonempty := livePrefix_iff _ _ _ _ j.isLt

abbrev CountStep := p Spectra (p w w)
def countStep : Prog false CountStep w :=
  .ifz (len (get (.atom .fst) (fst (.atom .snd)))) (snd (.atom .snd))
    (op .add (fst (.atom .snd)) (lit 1))

/-- Read only spectrum lengths, once per prepared round. -/
def count : Prog false Spectra w := .loop (.atom .len) (lit 0) countStep

theorem count_ok (s k : ℕ) :
    (run count (spectra s k)).OK (live s k) (40*(roundBudget (k+1) s+1))
      (2^(s*k)+roundBudget (k+1) s+4) := by
  classical
  let S := spectra s k
  let R := roundBudget (k+1) s
  let cap := 2^(s*k)+R+4
  have hR : R≤cap := by exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hlen : (run (.atom .len : Prog false Spectra w) S).OK R 1 cap := Bill.word_ok hR
  have hstep (i : ℕ) (hi : i<R) : (run countStep (S,i,livePrefix s k i)).OK (livePrefix s k (i+1)) 25 cap := by
    let j : Fin R := ⟨i,hi⟩
    have hb : (S.look i (Tape.empty ℂ)).len =
        if (rounds (alphabet s k) i).Nonempty then 2^(s*k) else 0 := by
      rw [Tape.look_of_lt _ _ hi]
      change (if h : (active j).Nonempty then LinearCoverLiveSpectrumRAM.result j h else Tape.empty ℂ).len = _
      by_cases h : (active j).Nonempty
      · rw [dif_pos h,if_pos h]; rfl
      · rw [dif_neg h,if_neg h]; rfl
    by_cases ha : (rounds (alphabet s k) i).Nonempty <;>
      refine ⟨?_,?_,?_,?_⟩ <;>
      simp [countStep,len,get,fst,snd,op,lit,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay,Ty.blank,livePrefix,hb,ha,cap]
    omega
  have hzero : (run (lit 0 : Prog false Spectra w) S).OK (livePrefix s k 0) 1 cap := Bill.word_ok (Nat.zero_le _)
  have hs := Bill.native_steps_ok (v:=livePrefix s k) (f:=fun i n => run countStep (S,i,n)) (fun _ => 25) R cap hR hstep
  let loop (r : ℕ) := (run (lit 0 : Prog false Spectra w) S).pass fun n => Bill.steps n (fun i v => run countStep (S,i,v)) r
  exact ((hlen.pass (f:=loop) (hzero.pass hs)).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

/-- The chosen support mask, live round, outside word, and source-colour word. -/
abbrev Descriptor := p (p w w) (p w w)
abbrev Spec := p (p (a w) w) (p w w)

def descriptor (G : Tape ℕ) (R F C i : ℕ) : Descriptor.T :=
  ((G.look (i/C/F/R) 0,i/C/F%R),i/C%F,i%C)

def bank (G : Tape ℕ) (R F C : ℕ) : Tape Descriptor.T :=
  Tape.tab (G.len*R*F*C) (descriptor G R F C)

def total : Prog false Spec w :=
  op .mul (op .mul (op .mul (len (fst (.atom .fst))) (snd (.atom .fst))) (fst (.atom .snd))) (snd (.atom .snd))
def cell : Prog false (p Spec w) Descriptor :=
  let A := fst (.atom .fst)
  let B := snd (.atom .fst)
  let c := snd B
  let f := fst B
  let r := snd A
  let t := op .div (.atom .snd) c
  let q := op .div t f
  .fork (.fork (get (fst A) (op .div q r)) (op .mod q r)) (.fork (op .mod t f) (op .mod (.atom .snd) c))

/-- Enumerate the mixed-radix rectangle descriptors into occupied flat storage. -/
def emit : Prog false Spec (a Descriptor) := .tab total cell

theorem emit_ok (G : Tape ℕ) (R F C : ℕ) (hF : 0<F) (hC : 0<C) :
    (run emit ((G,R),F,C)).OK (bank G R F C) (180*(G.len*R*F*C+1))
      (G.len+G.len*R*F*C+3) := by
  let N := G.len*R*F*C
  let cap := G.len+N+3
  let x : Spec.T := ((G,R),F,C)
  have hN : N≤cap := by exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hRF : G.len*R*F ≤ N := Nat.le_mul_of_pos_right _ hC
  have hR : G.len*R ≤ N := (Nat.le_mul_of_pos_right _ hF).trans hRF
  have hl : (run total x).OK N 26 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [total,len,fst,snd,op,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    dsimp [N,cap] at *
    omega
  have hc (i : ℕ) (hi : i<N) : (run cell (x,i)).OK (descriptor G R F C i) 145 cap := by
    have h₁ : i/C ≤ i := Nat.div_le_self _ _
    have h₂ : i/C/F ≤ i/C := Nat.div_le_self _ _
    have h₃ : i/C/F/R ≤ i/C/F := Nat.div_le_self _ _
    have h₄ : i/C/F%R ≤ i/C/F := Nat.mod_le _ _
    have h₅ : i/C%F ≤ i/C := Nat.mod_le _ _
    have h₆ : i%C ≤ i := Nat.mod_le _ _
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [cell,fst,snd,get,op,x,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have ht := Bill.tab_ok (fun _ => 145) N cap Descriptor.blank hN hc
  exact ((hl.pass ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp; dsimp [N]; omega) le_rfl

def rank (R F C g j f c : ℕ) := C*(F*(R*g+j)+f)+c

theorem digit_lt {a b i j : ℕ} (hi : i<a) (hj : j<b) : b*i+j < a*b := by
  have hh := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ,Nat.mul_comm b a] at hh
  omega

theorem rank_lt {G R F C g j f c : ℕ} (hg : g<G) (hr : j<R) (hf : f<F) (hc : c<C) :
    rank R F C g j f c<G*R*F*C := digit_lt (digit_lt (digit_lt hg hr) hf) hc

theorem bank_read (G : Tape ℕ) (R F C g j f c : ℕ) (hg : g<G.len) (hr : j<R) (hf : f<F) (hc : c<C) :
    (bank G R F C).look (rank R F C g j f c) Descriptor.blank=((G.look g 0,j),f,c) := by
  rw [bank,Tape.look_tab,if_pos (rank_lt hg hr hf hc)]
  simp [descriptor,rank,Nat.mul_add_div (Nat.zero_lt_of_lt hc),Nat.mul_add_div (Nat.zero_lt_of_lt hf),
    Nat.mul_add_div (Nat.zero_lt_of_lt hr),Nat.div_eq_of_lt hc,Nat.div_eq_of_lt hf,Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hr]

/-- Every occupied address reconstructs from its digits, including when a
support grade or the active prefix is empty. -/
theorem bank_complete (G : Tape ℕ) (R F C i : ℕ) (hi : i<(bank G R F C).len) :
    ∃ g<G.len, ∃ j<R, ∃ f<F, ∃ c<C, i=rank R F C g j f c := by
  change i<G.len*R*F*C at hi
  have hc : 0<C := by by_contra! nh; simp [Nat.eq_zero_of_le_zero nh] at hi
  have hf : 0<F := by by_contra! nh; simp [Nat.eq_zero_of_le_zero nh] at hi
  have hr : 0<R := by by_contra! nh; simp [Nat.eq_zero_of_le_zero nh] at hi
  have h₁ := (Nat.div_lt_iff_lt_mul hc).2 hi
  have h₂ := (Nat.div_lt_iff_lt_mul hf).2 h₁
  have h₃ := (Nat.div_lt_iff_lt_mul hr).2 h₂
  refine ⟨i/C/F/R,h₃,i/C/F%R,Nat.mod_lt _ hr,i/C%F,Nat.mod_lt _ hf,i%C,Nat.mod_lt _ hc,?_⟩
  simp only [rank,Nat.div_add_mod]

def fixedBits (L k s : ℕ) := (k+1)*(L-s)
def outside (L k s : ℕ) := 2^(fixedBits L k s)
def descriptorCount (L k s : ℕ) := L.choose s * live s k * outside L k s * 2^s
def layer (L k s : ℕ) := bank (grade L s) (live s k) (outside L k s) (2^s)

theorem layer_len (L k s : ℕ) : (layer L k s).len=descriptorCount L k s := by
  simp [layer,bank,descriptorCount,grade_len]

/-- Count all kernel rows on one side of a layer, including repeated visits
to a label across distinct support masks and rounds. -/
theorem incidence (L k s : ℕ) (hs : s≤L) :
    (layer L k s).len * 2^(s*k) = L.choose s * live s k * (2^(k+1))^L := by
  rw [layer_len,descriptorCount,outside, fixedBits,←pow_mul]
  have he : (k+1)*(L-s)+s+s*k=(k+1)*L := by
    have hh := Nat.sub_add_cancel hs
    calc
      _ = (k+1)*((L-s)+s) := by ring
      _ = _ := congrArg _ hh
  rw [Nat.mul_assoc (L.choose s*live s k) (2^((k+1)*(L-s))) (2^s),
    Nat.mul_assoc,←pow_add,←pow_add,he]

abbrev Sizes := p (p w w) w
abbrev Grades := a (a w)
abbrev Family := p LinearCoverFamilyRAM.Colours Spectra
abbrev Cache := p Sizes (p Grades Family)

def ambient : Prog false Sizes w := fst (.atom .fst)
def freeBits : Prog false Sizes w := snd (.atom .fst)
def support : Prog false Sizes w := .atom .snd
def commonBits : Prog false Sizes w :=
  op .mul (op .add freeBits (lit 1)) (op .sub ambient support)
def powTwo {u : Ty} (n : Prog false u w) : Prog false u w :=
  (Code.fork (lit 2) n).comp LinearCoverInitialRAM.power
def radices : Prog false Sizes (p w w) := .fork (powTwo commonBits) (powTwo support)
def supports : Prog false Cache (a w) := get (fst (.atom .snd)) (snd (.atom .fst))
def liveRounds : Prog false Cache w := (snd (snd (.atom .snd))).comp count
def buildSpec : Prog false Cache Spec :=
  .fork (.fork supports liveRounds) ((.atom .fst : Prog false Cache Sizes).comp radices)

/-- Build one layer using the already computed grade table and spectrum family. -/
def enumerate : Prog false Cache (a Descriptor) := buildSpec.comp emit

def cap (L k s : ℕ) := descriptorCount L k s + L.choose s + 2^(s*k) + roundBudget (k+1) s +
  outside L k s + 2^s + fixedBits L k s + L+k+s+10

def work (L k s : ℕ) := 180*(descriptorCount L k s+1)+40*(roundBudget (k+1) s+1)+
  20*(fixedBits L k s+1)+20*(s+1)+80

theorem enumerate_ok (L k s : ℕ) (hs : s≤L) (H : LinearCoverFamilyRAM.Colours.T) :
    (run enumerate (((L,k),s),SparseMiddleGradesRAM.levels L,H,spectra s k)).OK (layer L k s)
      (work L k s) (cap L k s) := by
  let sizes : Sizes.T := ((L,k),s)
  let x : Cache.T := (sizes,SparseMiddleGradesRAM.levels L,H,spectra s k)
  let B := cap L k s
  have h₁ : 2≤B ∧ s≤B ∧ k+1≤B ∧ L-s≤B ∧ fixedBits L k s≤B ∧ outside L k s≤B ∧ 2^s≤B := by
    have h := Nat.sub_le L s
    dsimp [B,cap]
    generalize (2:ℕ)^(s*k) = Hlen, (2:ℕ)^s = C
    omega
  have hbits : (run commonBits sizes).OK (fixedBits L k s) 18 B := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [commonBits,ambient,freeBits,support,lit,op,fst,snd,Code.run,Atom.run,NOp.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,sizes,fixedBits] at h₁ ⊢
    omega
  have hpow {d : Prog false Sizes w} {n charge : ℕ} (h : (run d sizes).OK n charge B)
      (hn : n≤B) (hp : 2^n≤B) : (run (powTwo d) sizes).OK (2^n) (charge+20*(n+1)+3) B := by
    have ha := pair (f:=(lit 2 : Prog false Sizes w)) (x:=sizes) (Bill.word_ok h₁.1) h
    exact (seq ha (LinearCoverInitialRAM.power_ok _ _ _ (by decide) hn hp)).mono (by omega) le_rfl
  have ho := hpow hbits h₁.2.2.2.2.1 h₁.2.2.2.2.2.1
  have hc := hpow (d:=support) (Bill.one_ok s B) h₁.2.1 h₁.2.2.2.2.2.2
  have hrad := seq (f:=(.atom .fst : Prog false Cache Sizes)) (x:=x) (Bill.one_ok sizes B) (pair ho hc)
  have hG : (run supports x).OK (grade L s) 9 B := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [supports,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,
      SparseMiddleGradesRAM.levels,Ty.blank,Tape.look_tab,x,sizes,show s<L+1 by omega]
  have hS : (run (snd (snd (.atom .snd)) : Prog false Cache Spectra) x).OK (spectra s k) 5 B := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hround := seq hS ((count_ok s k).mono le_rfl (show _≤B by dsimp [B,cap]; generalize (2:ℕ)^(s*k) = Hlen, (2:ℕ)^s = C; omega))
  have hb := (emit_ok (grade L s) (live s k) (outside L k s) (2^s) (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  rw [grade_len] at hb
  exact (seq (pair (pair hG hround) hrad) (hb.mono le_rfl (show _≤B by dsimp [B,cap,descriptorCount]; generalize (2:ℕ)^(s*k) = Hlen, (2:ℕ)^s = C; omega))).mono
    (by dsimp [work,descriptorCount]; omega) le_rfl

abbrev LayerInput := p Sizes Grades
abbrev Output := p Family (a Descriptor)
def familyArgs : Prog false LayerInput LinearCoverLiveSpectrumRAM.Shape :=
  .fork (snd (.atom .fst)) (snd (fst (.atom .fst)))
def cache : Prog false LayerInput Cache :=
  .fork (.atom .fst) (.fork (.atom .snd) (familyArgs.comp LinearCoverLiveSpectrumRAM.coverAndSpectra))
def makeLayer : Prog false LayerInput Output :=
  cache.comp (.fork (snd (.atom .snd)) enumerate)

def layerWork (L k s : ℕ) := LinearCoverPlanRAM.work s (k+1)+LinearCoverLiveSpectrumRAM.allWork s k+work L k s+50
def layerCap (L k s : ℕ) := max (max (LinearCoverPlanRAM.peak s (k+1)) (LinearCoverLiveSpectrumRAM.allCap s k))
  (cap L k s)

def output (L k s : ℕ) : Output.T := ((LinearCoverLiveSpectrumRAM.colours s k,spectra s k),layer L k s)

theorem makeLayer_ok (L k s : ℕ) (hs : 0<s) (hL : s≤L) :
    (run makeLayer (((L,k),s),SparseMiddleGradesRAM.levels L)).OK (output L k s)
      (layerWork L k s) (layerCap L k s) := by
  let B := layerCap L k s
  let S : Sizes.T := ((L,k),s)
  let G := SparseMiddleGradesRAM.levels L
  let F : Family.T := (LinearCoverLiveSpectrumRAM.colours s k,spectra s k)
  let x : LayerInput.T := (S,G)
  have hf : (run familyArgs x).OK (s,k) 9 B := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [familyArgs,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have ha := seq hf ((LinearCoverLiveSpectrumRAM.coverAndSpectra_ok s k hs).mono le_rfl (le_max_left _ _))
  have hin := pair (f:=(.atom .fst : Prog false LayerInput Sizes)) (x:=x) (Bill.one_ok S B)
    (pair (f:=(.atom .snd : Prog false LayerInput Grades)) (Bill.one_ok G B) ha)
  have hF : (run (snd (.atom .snd) : Prog false Cache Family) (S,G,F)).OK F 3 B := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (seq hin (pair hF ((enumerate_ok L k s hL F.1).mono le_rfl (le_max_right _ _)))).mono
    (by dsimp [layerWork]; omega) le_rfl

abbrev Config := p w w
abbrev Shared := p Config Grades
def oddSizes : Prog false (p Shared w) Sizes :=
  .fork (fst (.atom .fst)) (op .add (op .mul (lit 2) (.atom .snd)) (lit 1))
def oddInput : Prog false (p Shared w) LayerInput :=
  .fork oddSizes (snd (.atom .fst))
def numLayers : Prog false Shared w :=
  op .div (op .add (fst (.atom .fst)) (lit 1)) (lit 2)
def allLayers : Prog false Shared (a Output) := .tab numLayers (oddInput.comp makeLayer)

/-- Compile the cover, spectra and descriptor bank for each positive odd
support size, sharing a single grade table across the odd layers. -/
def compile : Prog false Config (a Output) :=
  (Code.fork (.atom .id) ((.atom .fst : Prog false Config w).comp SparseMiddleGradesRAM.build)).comp allLayers

def oddCount (L : ℕ) := (L+1)/2
def family (L k : ℕ) := Tape.tab (oddCount L) fun i => output L k (2*i+1)
def totalWork (L k : ℕ) := 1500*(2^L+1)+100+(oddCount L+1)*55+
  ∑ i ∈ range (oddCount L), layerWork L k (2*i+1)
def totalCap (L k : ℕ) := 4*2^L+L+10+∑ i ∈ range (oddCount L), layerCap L k (2*i+1)

theorem compile_ok (L k : ℕ) : (run compile (L,k)).OK (family L k) (totalWork L k) (totalCap L k) := by
  let n := oddCount L
  let x : Shared.T := ((L,k),SparseMiddleGradesRAM.levels L)
  let B := totalCap L k
  have hL : L+2≤B := by dsimp [B,totalCap]; generalize (2:ℕ)^L = t; omega
  have hn : n≤L+1 := Nat.div_le_self _ _
  have hb := seq (f:=(.atom .fst : Prog false Config w)) (x:=(L,k)) (Bill.one_ok L B)
    ((SparseMiddleGradesRAM.build_ok L).mono le_rfl (show 4*2^L+L+4≤B by
      dsimp [B,totalCap]; omega))
  have hinit := pair (f:=(.atom .id : Prog false Config Config)) (x:=(L,k)) (Bill.one_ok (L,k) B) hb
  have hcount : (run numLayers x).OK n 12 B := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [numLayers,op,fst,lit,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,x]
    dsimp [n,oddCount] at hn
    omega
  let charge (i : ℕ) := layerWork L k (2*i+1)+26
  have hrow (i : ℕ) (hi : i<n) : (run (oddInput.comp makeLayer) (x,i)).OK (output L k (2*i+1)) (charge i) B := by
    have hmax : 2*i+1≤L := by dsimp [n,oddCount] at hi; omega
    have hcap : layerCap L k (2*i+1)≤B := (Finset.single_le_sum (f:=fun j => layerCap L k (2*j+1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans (Nat.le_add_left _ _)
    have hargs : (run oddInput (x,i)).OK (((L,k),2*i+1),x.2) 22 B := by
      refine ⟨rfl,?_,?_,?_⟩ <;> simp [oddInput,oddSizes,op,lit,fst,snd,x,Code.run,Atom.run,NOp.run,
        Bill.one,Bill.word,Bill.pass,Bill.pay]
      omega
    exact (seq hargs ((makeLayer_ok L k _ (by omega) hmax).mono le_rfl hcap)).mono (by dsimp [charge]; omega) le_rfl
  have ht := Bill.tab_ok charge n B Output.blank (by omega) hrow
  have h := seq hinit (g:=allLayers) ((hcount.pass (f:=fun t => Bill.tab t Output.blank (fun i => run (oddInput.comp makeLayer) (x,i))) ht).pay
    (t:=1) (Nat.zero_le B))
  exact h.mono (by simp [charge,totalWork,n,Finset.sum_add_distrib]; omega) le_rfl

theorem support_rank {L s : ℕ} (A : Finset ℕ) (hA : A⊆range L) (hs : A.card=s) :
    ∃! g : Fin (grade L s).len, (grade L s).look g.val 0=SparseMiddleGradesRAM.encode A := by
  have hm : SparseMiddleGradesRAM.encode A ∈ SparseMiddleGradesRAM.masks L s := List.mem_map_of_mem ((SparseMiddleGradesRAM.mem_subsets L s A).2 ⟨hA,hs⟩)
  obtain ⟨g,hg,he⟩ := List.mem_iff_getElem.mp hm
  have heq : (grade L s).look g 0=SparseMiddleGradesRAM.encode A := by
    simpa [SparseMiddleGradesRAM.grade,SparseMiddleGradesRAM.tape,Tape.look_tab,hg,List.getElem?_eq_getElem hg] using he
  refine ⟨⟨g,hg⟩,heq,?_⟩
  intro j hj
  exact Fin.ext (SparseMiddleGradesRAM.grade_unique L s _ j.isLt _ hg (hj.trans heq.symm))

/-- Read from the actual compiled tape at the rank of any occupied rectangle. -/
theorem compile_read (L k i g j f c : ℕ) (hi : i<oddCount L)
    (hg : g<L.choose (2*i+1)) (hj : j<live (2*i+1) k)
    (hf : f<outside L k (2*i+1)) (hc : c<2^(2*i+1)) :
    let s := 2*i+1
    (((run compile (L,k)).val.look i Output.blank).2).look
      (rank (live s k) (outside L k s) (2^s) g j f c) Descriptor.blank =
      (((grade L s).look g 0,j),f,c) := by
  intro s
  rw [(compile_ok L k).result,family,Tape.look_tab,if_pos hi]
  exact bank_read _ _ _ _ _ _ _ _ (by simpa only [grade_len] using hg) hj hf hc

/-- The compiled odd layers exhaust the positive odd support sizes. -/
theorem odd_sizes (L : ℕ) :
    (range (oddCount L)).image (fun i => 2*i+1)=(range (L+1)).filter Odd := by
  ext s
  simp only [Finset.mem_image,Finset.mem_range,Finset.mem_filter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    dsimp [oddCount] at hi
    exact ⟨by omega,⟨i,rfl⟩⟩
  · rintro ⟨hs,i,rfl⟩
    exact ⟨i,by dsimp [oddCount]; omega,rfl⟩

/-- Total occupied source rows over all emitted descriptor banks. The same
bound applies to destination rows. -/
theorem total_incidence (L k : ℕ) :
    (∑ i ∈ range (oddCount L), (layer L k (2*i+1)).len * 2^((2*i+1)*k)) ≤
      3^L*(L*(k+1)+1)*(2^(k+1))^L := by
  classical
  let w := (2^(k+1))^L
  let f (s : ℕ) := L.choose s*roundBudget (k+1) s
  calc
    _ ≤ ∑ i ∈ range (oddCount L), f (2*i+1)*w := by
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      dsimp [oddCount] at h
      rw [incidence L k _ (by omega)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (live_le _ _))
    _ = (∑ s ∈ (range (L+1)).filter Odd, f s)*w := by
      rw [←Finset.sum_mul,←odd_sizes,Finset.sum_image]
      intro i _ j _ hv
      change 2*i+1=2*j+1 at hv
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (AdaptiveLinearCondition.incidence L (k+1))

end
end AdaptiveDFT.LinearFreeDescriptorsRAM


