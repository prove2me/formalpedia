-- Prove2me | Definitions.hex_ad.hex_e2.Def_DSubmissionAdaptiveNativeLinearCoverLiveSpectrumRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverLiveSpectrumRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:04:01.804168+00:00
-- url     : https://prove2.me/theorems/ade29f5f-ea0c-53ec-9029-835c0d2d7dca
-- title:
--   D module Submission.AdaptiveNative.LinearCoverLiveSpectrumRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_5d.hex_14.Def_DSubmissionAdaptiveNativeLinearCosetDifferenceRAM
import Definitions.hex_79.hex_64.Def_DSubmissionAdaptiveNativeLinearCoverSpectrumRAM
import Definitions.hex_5b.hex_3e.Def_DSubmissionAdaptiveNativeLinearCoverPlanRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Build an active round's signed convolution spectrum from its colour history

The programme reads the current coefficient bank from the even/odd cover
history, enumerates its translated kernel rows, and classifies and transforms
those rows once. It needs only the round index, sizes and planner history. -/

namespace AdaptiveDFT.LinearCoverLiveSpectrumRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover (Bits Tuple FreeBit cosetLabel)
open AdaptiveLinearCondition (Difference filled forms rounds roundBudget hitTuples)
open LinearCoverFamilyRAM (Colours history)
open LinearCoverScoreRAM (tupleDifference tupleCoefficients coefficients)
open LinearCosetDifferenceOrder (order translated)
open LinearCosetDifferenceRAM (livePivots livePivots_least)
open LinearCoverSpectrumRAM (spectrum packed firstMask fromDifferences)
noncomputable section

abbrev Input := p (p w w) (p w Colours)
def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork f i) (.atom .look)
def mul {s : Ty} (f g : Prog false s w) := Code.comp (.fork f g) (.atom (.int .mul))
def ell : Prog false Input w := mul (fst (.atom .fst)) (snd (.atom .fst))
def formArgs : Prog false Input LinearCosetDifferenceRAM.Generator :=
  .fork (snd (.atom .fst)) (get (snd (.atom .snd)) (fst (.atom .snd)))
def rows : Prog false Input LinearCoverScoreRAM.DifferenceBank :=
  .comp formArgs LinearCosetDifferenceRAM.enumerate

/-- Compute a round's normalized first-hit spectrum with physical history lookups. -/
def prepare : Prog false Input (a sc) :=
  .comp (.fork ell (.fork (.atom .snd) rows)) fromDifferences

def Work (s k : ℕ) := LinearCosetDifferenceRAM.Work s k + LinearCoverSpectrumRAM.setupWork (s*k) s (k+1)+40
def Cap (s k : ℕ) := max (LinearCosetDifferenceRAM.Cap s k) (LinearCoverSpectrumRAM.setupCap (s*k) s (k+1))

abbrev alphabet (s k : ℕ) := (univ : Finset (Difference s (k+1)))
abbrev active {s k : ℕ} (j : Fin (roundBudget (k+1) s)) := rounds (alphabet s k) j.val
abbrev colours (s k : ℕ) := history (alphabet s k) (roundBudget (k+1) s)
abbrev label {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (hj : (active j).Nonempty) :=
  translated (forms (active j)) (livePivots _ hj) (livePivots_least _ hj).1
abbrev result {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (hj : (active j).Nonempty) :=
  spectrum (s*k) (packed (s*k) (firstMask j (label j hj)))

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

theorem prepare_ok {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (hj : (active j).Nonempty) :
    (run prepare ((s,k),j.val,colours s k)).OK (result j hj) (Work s k) (Cap s k) := by
  let x : Input.T := ((s,k),j.val,colours s k)
  let U := active j
  let D := LinearCosetDifferenceRAM.ordered (forms U) (livePivots U hj) (livePivots_least U hj)
  let cap := Cap s k
  have hc : LinearCosetDifferenceRAM.Cap s k ≤ cap := le_max_left _ _
  have hs : LinearCoverSpectrumRAM.setupCap (s*k) s (k+1) ≤ cap := le_max_right _ _
  have hH : (colours s k).look j.val (Tape.empty _) = tupleCoefficients (filled U) := by
    simp [colours,history, Tape.look_tab,j.isLt,U,active]
  have hargs : (run formArgs x).OK (k,tupleCoefficients (filled U)) 20 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [formArgs,fst,snd,get,x,Ty.blank,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,hH]
  have hd := seq hargs ((LinearCosetDifferenceRAM.enumerate_live U hj).mono le_rfl hc)
  have hwidth : (run ell x).OK (s*k) 10 cap := by
    have hpos := Nat.two_pow_pos (s*k)
    unfold LinearCosetDifferenceRAM.Cap at hc
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [ell,mul,x,fst,snd,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hx := pair hwidth (pair (s:=Input) (x:=x) (f:=.atom .snd) (Bill.one_ok (j.val,colours s k) cap) hd)
  have hspec := (LinearCoverSpectrumRAM.fromDifferences_ok j (label j hj) D rfl
    (fun u => LinearCosetDifferenceRAM.ordered_read _ _ _ u _)).mono le_rfl hs
  exact (seq hx hspec).mono (by unfold Work; omega) le_rfl

def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def integerOp {s : Ty} (op : NOp) (f g : Prog false s w) : Prog false s w :=
  .comp (.fork f g) (.atom (.int op))
abbrev CodeAt := p (a w) (p w w)
def bump : Prog false CodeAt w :=
  integerOp .add (snd (.atom .snd))
    (integerOp .sub (get (.atom .fst) (fst (.atom .snd))) (lit 1))
def countOnes : Prog false (a w) w := .loop (.atom .len) (lit 0) bump
def firstRow : Prog false Input (a w) :=
  .comp formArgs (get (.atom .snd) (lit 0))

/-- The first row detects an occupied round whenever the differing-coordinate
set is nonempty. Every row has a pivot while there are pending tuples. -/
def activity : Prog false Input w := firstRow.comp countOnes

def prefixOnes {b : ℕ} (x : AdaptiveLinearCover.Letter b) (i : ℕ) :=
  ∑ j ∈ Finset.range i, ((coefficients (fun j => some (x j))).look j 0 - 1)

theorem countOnes_ok {b cap : ℕ} (x : AdaptiveLinearCover.Letter b)
    (hcap : b+3 ≤ cap) :
    (run countOnes (coefficients (fun j => some (x j)))).OK (∑ j, (x j).val)
      (40*(b+1)) cap := by
  let X := coefficients (fun j => some (x j))
  let f (i v : ℕ) := run bump (X,i,v)
  have hrow (i : ℕ) (hi : i<b) : X.look i 0 = (x ⟨i,hi⟩).val+1 :=
    Tape.look_of_lt _ _ hi
  have hb (i : ℕ) (hi : i≤b) : prefixOnes x i ≤ i := by
    unfold prefixOnes
    calc
      _ ≤ ∑ _j ∈ Finset.range i, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        have hjb := (Finset.mem_range.mp hj).trans_le hi
        rw [hrow j hjb, Nat.add_sub_cancel]
        exact Nat.le_of_lt_succ (x ⟨j,hjb⟩).val_lt
      _ = _ := by simp
  have hs (i : ℕ) (hi : i<b) :
      (f i (prefixOnes x i)).OK (prefixOnes x (i+1)) 27 cap := by
    have hiw := (x ⟨i,hi⟩).val_lt
    have hstep : prefixOnes x (i+1) = prefixOnes x i + (x ⟨i,hi⟩).val := by
      unfold prefixOnes
      rw [Finset.sum_range_succ, hrow i hi, Nat.add_sub_cancel]
    have hprev := hb i hi.le
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [f,bump,integerOp,get,fst,snd,lit,run,Code.run,Atom.run,NOp.run,Bill.word,
        Bill.one,Bill.pass,Bill.pay,Ty.blank,hrow i hi,hstep]
    omega
  have hl : (run (.atom .len : Prog false (a w) w) X).OK b 1 cap :=
    Bill.word_ok (show b≤cap by omega)
  have hz : (run (lit 0 : Prog false (a w) w) X).OK (prefixOnes x 0) 1 cap := by
    simp only [prefixOnes, Finset.range_zero, Finset.sum_empty]
    exact Bill.word_ok (Nat.zero_le cap)
  have hh := Bill.native_steps_ok (v := prefixOnes x) (f := f) (fun _ => 27) b cap (by omega) hs
  let loop (n : ℕ) := (run (lit 0 : Prog false (a w) w) X).pass (fun y => Bill.steps y f n)
  have hEq : prefixOnes x b = ∑ j, (x j).val := by
    change (∑ j ∈ Finset.range b, (X.look j 0 - 1)) = _
    rw [← Fin.sum_univ_eq_sum_range (fun j => X.look j 0 - 1)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hrow i i.isLt, Nat.add_sub_cancel]
  rw [hEq] at hh
  exact (((hl.pass (f := loop) (hz.pass hh)).pay (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl)

def activeCount {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (h : 0<s) :=
  ∑ t, (forms (active j) ⟨0,h⟩ t).val

theorem activeCount_zero_iff {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (h : 0<s) :
    activeCount j h=0 ↔ ¬(active j).Nonempty := by
  classical
  constructor
  · intro hz hn
    obtain ⟨t,ht⟩ := AdaptiveLinearCondition.pivot_of_pending (active j) hn ⟨0,h⟩
    have hp : (forms (active j) ⟨0,h⟩ t).val=0 := (Finset.sum_eq_zero_iff.mp hz) t (Finset.mem_univ _)
    rw [ht] at hp
    exact (by decide : (1 : AdaptiveLinearCover.Bit).val ≠ 0) hp
  · intro he
    have hn : active j = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    unfold activeCount
    simp [hn,AdaptiveLinearCondition.forms_empty]

theorem activity_ok {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (h : 0<s) :
    (run activity ((s,k),j.val,colours s k)).OK (activeCount j h) (60*(k+2)) (k+5) := by
  let x : Input.T := ((s,k),j.val,colours s k)
  let U := active j
  let v := forms U ⟨0,h⟩
  let cap := k+5
  have hlook : (colours s k).look j.val (Tape.empty _) = tupleCoefficients (filled U) := by
    simp [colours, history, Tape.look_tab, j.isLt, U, active]
  have ha : (run formArgs x).OK (k,tupleCoefficients (filled U)) 20 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [formArgs,fst,snd,get,x,Ty.blank,Code.run,
      Atom.run,Bill.one,Bill.pass,Bill.pay,hlook]
  have hf : (tupleCoefficients (filled U)).look 0 (Tape.empty _) =
      coefficients (fun t => some (v t)) := by
    rw [Tape.look_of_lt _ _ h, AdaptiveLinearCondition.filled_eq_some_forms U]
    rfl
  have hg : (run (get (.atom .snd) (lit 0) : Prog false LinearCosetDifferenceRAM.Generator (a w))
      (k,tupleCoefficients (filled U))).OK (coefficients (fun t => some (v t))) 5 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [get,lit,run,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,Ty.blank,hf]
  exact (seq (seq ha hg) (countOnes_ok v (by omega))).mono (by omega) le_rfl

/-- A fixed all-round interface. An empty spectrum signifies an inactive round. -/
def prepareIfActive : Prog false Input (a sc) :=
  .ifz activity (.tab (lit 0) (.atom (.cz .scalar))) prepare

theorem prepareIfActive_ok {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (hs : 0<s) :
    (run prepareIfActive ((s,k),j.val,colours s k)).OK
      (by classical exact if h : (active j).Nonempty then result j h else Tape.empty ℂ)
      (Work s k + 60*(k+2)+6) (max (k+5) (Cap s k)) := by
  classical
  let x : Input.T := ((s,k),j.val,colours s k)
  let cap := max (k+5) (Cap s k)
  let empty : Prog false Input (a sc) := .tab (lit 0) (.atom (.cz .scalar))
  let branch (u : ℕ) := if u=0 then run empty x else run prepare x
  have hd := (activity_ok j hs).mono le_rfl (le_max_left (k+5) (Cap s k))
  have ht : (branch (activeCount j hs)).OK
      (if h : (active j).Nonempty then result j h else Tape.empty ℂ) (Work s k + 4) cap := by
    by_cases h : (active j).Nonempty
    · have hh : activeCount j hs ≠ 0 := fun he => (activeCount_zero_iff j hs).mp he h
      simpa only [branch,if_neg hh,dif_pos h] using
        (prepare_ok j h).mono (Nat.le_add_right _ _) (le_max_right (k+5) (Cap s k))
    · have hh := (activeCount_zero_iff j hs).2 h
      have he : (run empty x).OK (Tape.empty ℂ) 4 cap := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [empty,lit,run,Code.run,Atom.run,Bill.tab,Bill.sow,Bill.steps,Bill.word,
            Bill.one,Bill.pass,Bill.pay,Ty.blank,Tape.empty,Tape.tab]
        funext i
        exact Fin.elim0 i
      simpa only [branch,if_pos hh,dif_neg h] using he.mono (Nat.le_add_left _ _) le_rfl
  exact ((hd.pass (f := branch) ht).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl

abbrev Shape := p w w
abbrev WithHistory := p Shape Colours
abbrev Spectra := a (a sc)
def roundsLength : Prog false WithHistory w := .comp (.atom .snd) (.atom .len)
def spectrumInput : Prog false (p WithHistory w) Input :=
  .fork (fst (.atom .fst)) (.fork (.atom .snd) (snd (.atom .fst)))
def prepareOne : Prog false (p WithHistory w) (a sc) :=
  .comp spectrumInput prepareIfActive

/-- Prepare every spectrum once. Rectangles sharing the same round can
all use the same entry in this tape. -/
def prepareAll : Prog false WithHistory Spectra := .tab roundsLength prepareOne

def spectra (s k : ℕ) : Tape (Tape ℂ) :=
  by classical exact ⟨roundBudget (k+1) s,
    fun j => if h : (active j).Nonempty then result j h else Tape.empty ℂ⟩

def allCap (s k : ℕ) := max (roundBudget (k+1) s) (max (k+5) (Cap s k))
def allWork (s k : ℕ) := (roundBudget (k+1) s+1)*(Work s k+60*(k+2)+26)

theorem prepareAll_ok (s k : ℕ) (hs : 0<s) :
    (run prepareAll ((s,k),colours s k)).OK (spectra s k) (allWork s k) (allCap s k) := by
  classical
  let R := roundBudget (k+1) s
  let cap := allCap s k
  let x : WithHistory.T := ((s,k),colours s k)
  have hR : R ≤ cap := le_max_left _ _
  have hC : max (k+5) (Cap s k) ≤ cap := le_max_right _ _
  have hlen : (run roundsLength x).OK R 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [roundsLength,colours,history,run,Code.run,Atom.run,
      Bill.one,Bill.word,Bill.pass,Bill.pay,x,R,hR]
  have hrow (j : ℕ) (hj : j<R) : (run prepareOne (x,j)).OK ((spectra s k).look j (Tape.empty ℂ))
      (Work s k+60*(k+2)+17) cap := by
    have hr : (run spectrumInput (x,j)).OK ((s,k),j,colours s k) 9 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [spectrumInput, fst, snd, x, run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    rw [Tape.look_of_lt _ _ hj]
    exact (seq hr ((prepareIfActive_ok ⟨j,hj⟩ hs).mono le_rfl hC)).mono (by omega) le_rfl
  have ht := Bill.tab_ok (fun _ => Work s k+60*(k+2)+17) R cap
    (Tape.empty ℂ) hR hrow
  have he : Tape.tab R (fun j => (spectra s k).look j (Tape.empty ℂ)) = spectra s k := by
    apply Tape.ext_look (by rfl) (Tape.empty ℂ)
    intro i hi
    change i<R at hi
    rw [Tape.look_tab,if_pos hi]
  rw [he] at ht
  have h := (hlen.pass (f := fun n => Bill.tab n (Tape.empty ℂ) fun j => run prepareOne (x,j))
    ht).pay (t := 1) (Nat.zero_le cap)
  exact h.mono (by
    change 3+(1+∑ _j ∈ range R, (Work s k+60*(k+2)+17+3)+(1+R))+1 ≤
      (R+1)*(Work s k+60*(k+2)+26)
    simp only [sum_const, card_range, Nat.nsmul_eq_mul]
    ring_nf
    omega) le_rfl

def coverSizes : Prog false Shape Shape :=
  .fork (.atom .fst) (integerOp .add (.atom .snd) (lit 1))

/-- Compile the family and all its spectra from the differing-coordinate
count and the number of free bits in each letter. -/
def coverAndSpectra : Prog false Shape (p Colours Spectra) :=
  .comp (.fork (.atom .id) (coverSizes.comp LinearCoverPlanRAM.compile))
    (.fork (.atom .snd) prepareAll)

theorem coverAndSpectra_ok (s k : ℕ) (hs : 0<s) :
    (run coverAndSpectra (s,k)).OK (colours s k,spectra s k)
      (LinearCoverPlanRAM.work s (k+1) + allWork s k + 20)
      (max (LinearCoverPlanRAM.peak s (k+1)) (allCap s k)) := by
  let cap := max (LinearCoverPlanRAM.peak s (k+1)) (allCap s k)
  have hCaps : k+5 ≤ cap := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hSize : (run coverSizes (s,k)).OK (s,k+1) 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [coverSizes,integerOp,lit,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay]
    omega
  have hCover := seq hSize
    ((LinearCoverPlanRAM.compile_ok s (k+1) (by omega)).mono le_rfl (le_max_left _ _))
  have hid : (run (.atom .id : Prog false Shape Shape) (s,k)).OK (s,k) 1 cap :=
    Bill.one_ok _ _
  have hRef : (run (.atom .snd : Prog false WithHistory Colours) ((s,k),colours s k)).OK
      (colours s k) 1 cap := Bill.one_ok _ _
  exact (seq (pair hid hCover) (pair hRef
    ((prepareAll_ok s k hs).mono le_rfl (le_max_right _ _)))).mono (by omega) le_rfl

/-- Applying the generated spectrum implements the opposite-coset matrix on every occupied row. -/
theorem mix_chart {s k : ℕ} (j : Fin (roundBudget (k+1) s)) (hj : (active j).Nonempty)
    (c : Bits (Fin s)) (cl : Paint) (V : ℕ) (X : Tape ℂ) (hX : X.len=2^(s*k)*V)
    (x : ℕ) (hx : x<V) (t : Bits (Fin (s*k))) :
    let p := livePivots _ hj
    let coords := (order p).symm
    let a := AdaptiveLinearCondition.family s (k+1) j
    let spec := (run prepare ((s,k),j.val,colours s k)).val
    (run (FlatLabelConvolutionRAM.mix cl) ((s*k,V),spec,X)).val.look (FlatLabelConvolutionRAM.pack _ t*V+x) 0 =
      ∑ u : Bits (Fin (s*k)), (if cosetLabel a p c (u ∘ coords) + cosetLabel a p (c+1) (t ∘ coords)
        ∈ hitTuples s (k+1) j then (1:ℂ) else 0) * X.look (FlatLabelConvolutionRAM.pack _ u*V+x) 0 := by
  classical
  intro p coords a spec
  let D := LinearCosetDifferenceRAM.ordered (forms (active j)) p (livePivots_least _ hj)
  have he : spec = (run fromDifferences ((s*k),(j.val,colours s k),D)).val :=
    (prepare_ok j hj).result.trans ((LinearCoverSpectrumRAM.fromDifferences_ok j (label j hj) D rfl
      (fun u => LinearCosetDifferenceRAM.ordered_read _ _ _ u _)).result.symm)
  rw [he]
  exact LinearCoverSpectrumRAM.mix_chart j p (livePivots_least _ hj).1 coords D rfl
    (fun u => LinearCosetDifferenceRAM.ordered_read _ _ _ u _) c cl V X hX x hx t

end
end AdaptiveDFT.LinearCoverLiveSpectrumRAM


