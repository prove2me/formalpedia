-- Prove2me | Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
-- name    : DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:20:34.36951+00:00
-- url     : https://prove2.me/theorems/52b09f3f-433c-5b5a-a4d1-b3bafdff3491
-- title:
--   D module Submission.AdaptiveNative.AdaptiveRootFreeDriver
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_f5.hex_9d.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAM
import Definitions.hex_4d.hex_c4.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAMB
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Close a charged open Walsh step into a single root-free RAM program

The local contract exposes the ordinary bill and adds one supplied price
per indexed recursive invocation. The closure pays for bounded descent
and checks the finite cutoff against a direct Walsh program.
-/

namespace AdaptiveDFT.AdaptiveRootFreeDriver
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveAxisPassRAM (Signal ChildPort)
open AdaptiveWalshRecurrence (logWidth squareRootEnvelope closeLinearMiddleTight)
open Finset Filter Matrix
noncomputable section

abbrev Input := p w Signal
abbrev OpenWalsh := Code false ChildPort Input Signal
abbrev ClosedWalsh := Prog false Input Signal

def input (k : ℕ) (v : Binary.Bits k → ℂ) : Input.T :=
  (k, (Binary.bits k).tape v)

def output (k : ℕ) (v : Binary.Bits k → ℂ) : Signal.T :=
  (Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v)

/-- The ordinary term covers setup, data movement and the local RAM
instructions around the callbacks. Recursive prices are billed separately. -/
structure Ledger where
  ordinary : ℕ → ℕ
  count : ℕ → ℕ
  width : ℕ → ℕ → ℕ
  descends : ∀ k i, i < count k → width k i < k

def Ledger.charge (L : Ledger) (price : ℕ → ℕ) (k : ℕ) :=
  L.ordinary k + ∑ i ∈ range (L.count k), price (L.width k i)

def peak (degree k : ℕ) := (2^k+2)^degree

/-- Check the open step against arbitrary correct recursive handlers. The
guarantees are needed only at the widths of that step's billed invocations. -/
def LocalStep (step : OpenWalsh) (L : Ledger) (degree : ℕ) : Prop :=
  ∀ k (v : Binary.Bits k → ℂ) (use : Handler ChildPort) (price : ℕ → ℕ) (cap : ℕ),
    peak degree k ≤ cap →
    (∀ i < L.count k, ∀ x : Binary.Bits (L.width k i) → ℂ,
      (use ((Binary.bits (L.width k i)).tape x)).OK
        (output (L.width k i) x) (price (L.width k i)) cap) →
    (step.run use (input k v)).OK (output k v) (L.charge price k) cap

def lit {r s} (n : ℕ) : Code false r s w := .atom (.lit n)
def op {r s} (o : NOp) (f g : Code false r s w) :=
  Code.comp (.fork f g) (.atom (.int o))

/-- Dispatch to direct butterflies below one fixed width cutoff. -/
def guarded (cutoff : ℕ) (step : OpenWalsh) : OpenWalsh :=
  .ifz (op .lt (.atom .fst) (lit cutoff)) step (.importClosed FlatMiddleCanonicalRAM.direct)

def Ledger.withCutoff (L : Ledger) (K : ℕ) : Ledger where
  ordinary k := if k < K then 100*(2^k+1)*(k+1)+7 else L.ordinary k+6
  count k := if k < K then 0 else L.count k
  width := L.width
  descends k i h := by
    by_cases hk : k < K
    · simp [hk] at h
    · exact L.descends k i (by simpa [hk] using h)

theorem inputWidth_le (k : ℕ) : k+1 ≤ 2^k := Nat.lt_two_pow_self

theorem direct_peak (degree k : ℕ) (hd : 2 ≤ degree) : 2*2^k+k+4 ≤ peak degree k := by
  have hN := Nat.two_pow_pos k
  have hK := inputWidth_le k
  have hc : (2^k+2)^2 ≤ peak degree k := Nat.pow_le_pow_right (by positivity) hd
  exact (show 2*2^k+k+4 ≤ (2^k+2)^2 by nlinarith only [hN,hK]).trans hc

theorem guarded_ok (cutoff : ℕ) (step : OpenWalsh) (L : Ledger) (degree : ℕ)
    (hd : 2 ≤ degree) (hcutoff : cutoff ≤ peak degree 0)
    (hstep : ∀ k, cutoff ≤ k →
      ∀ (v : Binary.Bits k → ℂ) (use : Handler ChildPort) (price : ℕ → ℕ) (cap : ℕ),
      peak degree k ≤ cap →
      (∀ i < L.count k, ∀ x : Binary.Bits (L.width k i) → ℂ,
        (use ((Binary.bits (L.width k i)).tape x)).OK
          (output (L.width k i) x) (price (L.width k i)) cap) →
      (step.run use (input k v)).OK (output k v) (L.charge price k) cap) :
    LocalStep (guarded cutoff step) (L.withCutoff cutoff) degree := by
  intro k v use price cap hp hk
  have hm : peak degree 0 ≤ peak degree k := by
    unfold peak
    exact Nat.pow_le_pow_left (by have h := Nat.two_pow_pos k; simp; omega) _
  have hc := hcutoff.trans (hm.trans hp)
  have hpD := (direct_peak degree k hd).trans hp
  have h1 : 1 ≤ cap := by omega
  let test : Code false ChildPort Input w := op .lt (.atom .fst) (lit cutoff)
  have ht : (test.run use (input k v)).OK (if k<cutoff then 1 else 0) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [test,op,lit,input,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,
        Bill.pay,hc,show (if k<cutoff then 1 else 0) ≤ cap by split <;> omega]
  let branch (n : ℕ) := if n=0 then step.run use (input k v) else
    (run FlatMiddleCanonicalRAM.direct (input k v)).pay 1 0
  by_cases h : k<cutoff
  · have hD :
        (branch (if k<cutoff then 1 else 0)).OK (output k v) (100*(2^k+1)*(k+1)+1) cap := by
      simpa only [branch,if_pos h,show (1:ℕ) ≠ 0 by decide,ite_false,input,output] using
        ((FlatMiddleCanonicalRAM.direct_ok k v).mono le_rfl hpD).pay (t := 1) (Nat.zero_le cap)
    exact ((ht.pass (f := branch) hD).pay (t := 1) (Nat.zero_le cap)).mono
      (by simp [Ledger.charge,Ledger.withCutoff,h]; omega) le_rfl
  · have hh : ∀ i < L.count k, ∀ x : Binary.Bits (L.width k i) → ℂ,
        (use ((Binary.bits (L.width k i)).tape x)).OK
          (output (L.width k i) x) (price (L.width k i)) cap := by
      simpa [Ledger.withCutoff,h] using hk
    have hA :
        (branch (if k<cutoff then 1 else 0)).OK (output k v) (L.charge price k) cap := by
      simpa only [branch,if_neg h,ite_true] using hstep k (Nat.le_of_not_gt h) v use price cap hp hh
    exact ((ht.pass (f := branch) hA).pay (t := 1) (Nat.zero_le cap)).mono
      (by simp [Ledger.charge,Ledger.withCutoff,h]; omega) le_rfl

def fst {r s a b} (f : Code false r s (p a b)) := f.comp (.atom .fst)
def snd {r s a b} (f : Code false r s (p a b)) := f.comp (.atom .snd)
abbrev WidthState := p w w
abbrev WidthLoop := p Signal (p w WidthState)
def cur : Code false none WidthLoop WidthState := snd (.atom .snd)
def remaining : Prog false WidthLoop w := fst cur
def seen : Prog false WidthLoop w := snd cur
def halve : Prog false WidthLoop WidthState :=
  .ifz (op .lt remaining (lit 2))
    (.fork (op .div remaining (lit 2)) (op .add seen (lit 1))) cur
def inferWidth : Prog false Signal w :=
  snd (.loop (.atom .len) (.fork (.atom .len) (lit 0)) halve)
def tapeInput : Prog false Signal Input := .fork inferWidth (.atom .id)

def widthState (k i : ℕ) : WidthState.T := (2^(k-i),min i k)

theorem inferWidth_ok (k : ℕ) (X : Signal.T) (hX : X.len=2^k) :
    (run tapeInput X).OK (k,X) (60*(2^k+1)) (2^k+2) := by
  let N := 2^k
  let cap := N+2
  let q (i : ℕ) (x : WidthState.T) := run halve (X,i,x)
  have hK : k ≤ N := (inputWidth_le k).trans' (Nat.le_succ k)
  have hs (i : ℕ) (_hi : i<N) : (q i (widthState k i)).OK (widthState k (i+1)) 42 cap := by
    let z : WidthLoop.T := (X,i,widthState k i)
    let r := 2^(k-i)
    have hr : r ≤ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hr0 : r ≤ cap := hr.trans (Nat.le_add_right _ _)
    have hc : 2 ≤ cap := Nat.le_add_left _ _
    have ht : (run (op .lt remaining (lit 2)) z).OK (if r<2 then 1 else 0) 9 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [op,remaining,cur,fst,snd,z,lit,widthState,run,Code.run,Atom.run,NOp.run,
          Bill.one,Bill.word,Bill.pass,Bill.pay,hc]
      split <;> omega
    let step : Prog false WidthLoop WidthState :=
      .fork (op .div remaining (lit 2)) (op .add seen (lit 1))
    let branch (u : ℕ) := if u=0 then run step z else run cur z
    have hbranch : (branch (if r<2 then 1 else 0)).OK (widthState k (i+1)) 29 cap := by
      by_cases hi : i<k
      · have hPow : k-i=(k-(i+1))+1 := by omega
        have hdl : r/2=2^(k-(i+1)) := by
          dsimp only [r]
          rw [hPow,pow_succ,Nat.mul_div_cancel _ (by decide)]
        have hlarge : ¬r<2 := Nat.not_lt.mpr
          (show 2^1 ≤ r from Nat.pow_le_pow_right (by decide) (by omega))
        simp only [branch,if_neg hlarge,ite_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [step,op,remaining,seen,cur,fst,snd,lit,z,widthState,run,Code.run,Atom.run,NOp.run,
            Bill.one,Bill.word,Bill.pass,Bill.pay,r,hdl,min_eq_left hi.le,
            min_eq_left (show i+1≤k by omega),hc]
        omega
      · have hmin : k ≤ i := by omega
        have hlarge : r<2 := by simp [r,Nat.sub_eq_zero_of_le hmin]
        simp only [branch,if_pos hlarge,show (1:ℕ) ≠ 0 by decide,ite_false]
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [cur,snd,z,widthState,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,
            Nat.sub_eq_zero_of_le hmin,Nat.sub_eq_zero_of_le (hmin.trans (Nat.le_succ i)),
            min_eq_right hmin,min_eq_right (hmin.trans (Nat.le_succ i))]
    exact ((ht.pass (f := branch) hbranch).pay (t := 1) (Nat.zero_le cap)).mono (by decide) le_rfl
  have hcap : N ≤ cap := Nat.le_add_right _ _
  have hLen : (run (.atom .len : Prog false Signal w) X).OK N 1 cap := by
    change (Bill.word X.len).OK N 1 cap
    rw [hX]
    exact Bill.word_ok hcap
  have hInit : (run (.fork (.atom .len) (lit 0) : Prog false Signal WidthState) X).OK
      (widthState k 0) 3 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [widthState,lit,run,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,hX,N,hcap]
  have hSteps := Bill.native_steps_ok (v := widthState k) (f := q) (fun _ => 42) N cap hcap hs
  let iterate (n : ℕ) := (run (.fork (.atom .len) (lit 0) : Prog false Signal WidthState) X).pass
    (fun y => Bill.steps y q n)
  have hLoop := (hLen.pass (f := iterate) (hInit.pass hSteps)).pay (t := 1) (Nat.zero_le cap)
  have he : (widthState k N).2=k := min_eq_right hK
  have hh := (hLoop.pass (f := fun y => Bill.one y.2) (Bill.one_ok (widthState k N).2 cap)).pay (t := 1)
    (Nat.zero_le cap)
  rw [he] at hh
  exact (hh.pass (f := fun k => Bill.one X |>.pass fun y => Bill.one (k,y))
    ((Bill.one_ok X cap).pass (Bill.one_ok (k,X) cap))).mono (by simp; omega) le_rfl

/-- An entry receives a tape from the existing callback port. Its length
gives the width, with linear work in the tape volume. Include the scalar
dispatch and the depth instruction in the same local toll. -/
def entryToll (k : ℕ) := 60*(2^k+1)+3

/-- Natural bill including width recovery and the depth instruction. -/
def fullWork (L : Ledger) (k : ℕ) : ℕ :=
  L.ordinary k + (∑ i ∈ range (L.count k),
    if _h : i<L.count k then fullWork L (L.width k i) else 0) + entryToll k
termination_by k
decreasing_by exact L.descends k i _h

theorem fullWork_eq (L : Ledger) (k : ℕ) :
    fullWork L k = L.charge (fullWork L) k+entryToll k := by
  rw [fullWork]
  unfold Ledger.charge
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [dif_pos (mem_range.mp hi)]

def fuel : Prog false Input w := op .add (.atom .fst) (lit 1)
def entry (step : OpenWalsh) : Code false ChildPort Signal Signal :=
  .comp (.importClosed tapeInput) step
def base : Prog false Signal Signal := tapeInput.comp FlatMiddleCanonicalRAM.direct

/-- One fixed solver with k+1 fuel for every descending width chain. -/
def close (step : OpenWalsh) : ClosedWalsh :=
  .comp (.fork fuel (.atom .snd)) (.descend base (entry step))

theorem peak_mono (degree : ℕ) : Monotone (peak degree) := by
  intro u k h
  unfold peak
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) h) _) _

theorem fuel_le_peak (degree k : ℕ) (hd : 1 ≤ degree) :
    k+1 ≤ peak degree k := by
  apply (inputWidth_le k).trans
  apply (Nat.le_add_right _ 2).trans
  unfold peak
  simpa only [pow_one] using (Nat.pow_le_pow_right (show 0<2^k+2 by positivity) hd)

theorem close_ok (step : OpenWalsh) (L : Ledger) (degree : ℕ) (hd : 1 ≤ degree)
    (hstep : LocalStep step L degree) (k : ℕ) (v : Binary.Bits k → ℂ) :
    (run (close step) (input k v)).OK (output k v) (fullWork L k+9) (peak degree k) := by
  let go := depthRun (base.run ()) (entry step).run
  have hr (n k : ℕ) (hn : k<n) (v : Binary.Bits k → ℂ) :
      (go n ((Binary.bits k).tape v)).OK (output k v) (fullWork L k) (max (peak degree k) n) := by
    induction n generalizing k with
    | zero => omega
    | succ n ih =>
      let cap := max (peak degree k) (n+1)
      have hchild (i : ℕ) (hi : i<L.count k) (x : Binary.Bits (L.width k i) → ℂ) :
          (go n ((Binary.bits (L.width k i)).tape x)).OK (output (L.width k i) x)
            (fullWork L (L.width k i)) cap := by
        have hi' := L.descends k i hi
        exact (ih (L.width k i) (by omega) x).mono le_rfl
          (max_le_max (peak_mono degree hi'.le) (Nat.le_succ n))
      have hs := hstep k v (go n) (fullWork L) cap (le_max_left _ _) hchild
      have hc : 2^k+2 ≤ cap := by
        apply le_trans _ (le_max_left (peak degree k) (n+1))
        unfold peak
        simpa only [pow_one] using (Nat.pow_le_pow_right (show 0<2^k+2 by positivity) hd)
      have hI := (inferWidth_ok k ((Binary.bits k).tape v) rfl).mono le_rfl hc
      have hE := ((hI.pay (t := 1) (Nat.zero_le cap)).pass (f := step.run (go n)) hs).pay
        (t := 1) (Nat.zero_le cap)
      rw [fullWork_eq]
      exact (hE.pay (t := 1) (le_max_right _ _)).mono (by unfold entryToll; omega) le_rfl
  let P := peak degree k
  have hf : k+1 ≤ P := fuel_le_peak degree k hd
  have hFuel : (run fuel (input k v)).OK (k+1) 5 P := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [fuel,op,lit,input,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,
        Bill.pay,hf]
  let X := (Binary.bits k).tape v
  have hIn := hFuel.pass (f := fun n => (Bill.one X).pass fun a => Bill.one (n,a))
    ((Bill.one_ok X P).pass (Bill.one_ok (k+1,X) P))
  have hGo := hr (k+1) k (by omega) v
  change (go (k+1) X).OK (output k v) _ (max P (k+1)) at hGo
  rw [max_eq_left hf] at hGo
  let perform (x : (p w Signal).T) := (go x.1 x.2).pay 1 x.1
  exact ((hIn.pass (f := perform) (hGo.pay (t := 1) hf)).pay (t := 1)
    (Nat.zero_le P)).mono (by omega) le_rfl

def scale (k : ℕ) : ℝ := ((2^k : ℕ) : ℝ) * Real.sqrt ((k : ℝ)+1)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

/-- The charged child has the volume and square-root width of its actual
recursive tape. -/
def Ledger.weight (L : Ledger) (k i : ℕ) : ℝ :=
  scale (L.width k i) / scale k

/-- The ordinary allowance includes width recovery and the depth instruction.
The local step accounts for the dispatch and call instructions. -/
def Margins (L : Ledger) : Prop :=
  ∀ᶠ k : ℕ in atTop,
    ((L.ordinary k+entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope (5/8) k ∧
    (∀ i < L.count k, logWidth (L.width k i) ≤ (67/100) * logWidth k) ∧
    (∑ i ∈ range (L.count k), L.weight k i) ≤ squareRootEnvelope (39/32) k

/-- The finite direct branch leaves the asymptotic ledger unchanged.
The raw large-width allowance includes the six units of branch dispatch
and the charged entry toll. -/
theorem cutoff_margins (L : Ledger) (cutoff : ℕ)
    (h : ∀ᶠ k : ℕ in atTop,
      ((L.ordinary k+6+entryToll k : ℕ) : ℝ) ≤ scale k * squareRootEnvelope (5/8) k ∧
      (∀ i < L.count k, logWidth (L.width k i) ≤ (67/100) * logWidth k) ∧
      (∑ i ∈ range (L.count k), L.weight k i) ≤ squareRootEnvelope (39/32) k) :
    Margins (L.withCutoff cutoff) := by
  filter_upwards [h, eventually_ge_atTop cutoff] with k hk hc
  simpa [Ledger.withCutoff, Ledger.weight, show ¬k<cutoff by omega] using hk

def normalized (L : Ledger) (k : ℕ) : ℝ := (fullWork L k : ℝ) / scale k

theorem normalized_eq (L : Ledger) (k : ℕ) :
    normalized L k = ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k +
      ∑ i ∈ range (L.count k), L.weight k i * normalized L (L.width k i) := by
  have hx (i : ℕ) : (fullWork L (L.width k i) : ℝ) / scale k =
      L.weight k i * normalized L (L.width k i) := by
    unfold Ledger.weight normalized
    field_simp [ne_of_gt (scale_pos _)]
  unfold normalized at ⊢
  rw [fullWork_eq, Ledger.charge]
  push_cast
  rw [add_right_comm, add_div, Finset.sum_div]
  apply congrArg (fun y => (((L.ordinary k : ℝ) + (entryToll k : ℝ)) / scale k) + y)
  apply sum_congr rfl
  intro i _
  change _ = L.weight k i * normalized L (L.width k i)
  exact hx i

theorem normalized_bound (L : Ledger) (h : Margins L) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k, normalized L k ≤ M * squareRootEnvelope (6717/1000) k := by
  apply closeLinearMiddleTight (normalized L) L.count L.width L.weight
  filter_upwards [h] with k hk
  rcases hk with ⟨hOrd,hWidth,hSum⟩
  refine ⟨?_, ?_, hSum⟩
  · rw [normalized_eq]
    have hx : ((L.ordinary k+entryToll k : ℕ) : ℝ) / scale k ≤ squareRootEnvelope (5/8) k :=
      (div_le_iff₀ (scale_pos k)).mpr (by rw [mul_comm]; exact hOrd)
    exact add_le_add_left hx _
  · intro i hi
    have hin := mem_range.mp hi
    exact ⟨div_nonneg (scale_pos _).le (scale_pos _).le, L.descends k i hin, hWidth i hin⟩

/-- The natural-valued cell rate expected by the all-length transfer. -/
def cellRate (k : ℕ) : ℕ :=
  ⌈Real.sqrt ((k:ℝ)+1) * squareRootEnvelope (6717/1000) k⌉₊

theorem charged_bound (L : Ledger) (h : Margins L) :
    ∃ C : ℕ, ∀ k, fullWork L k+9 ≤ C*(2^k * cellRate k+1) := by
  obtain ⟨M,hM,hBound⟩ := normalized_bound L h
  let C : ℕ := ⌈M⌉₊
  have hC : M ≤ (C : ℝ) := Nat.le_ceil M
  refine ⟨C+9, fun k => ?_⟩
  have hX : (fullWork L k : ℝ) ≤ (M * squareRootEnvelope (6717/1000) k) * scale k :=
    (div_le_iff₀ (scale_pos k)).mp (hBound k)
  have hR : Real.sqrt ((k:ℝ)+1) * squareRootEnvelope (6717/1000) k ≤ (cellRate k : ℝ) :=
    Nat.le_ceil _
  have hN : (fullWork L k : ℝ) ≤ (C : ℝ) * (((2^k : ℕ) : ℝ) * (cellRate k : ℝ)) := by
    calc
      _ ≤ (M * squareRootEnvelope (6717/1000) k) * scale k := hX
      _ = M * (((2^k : ℕ) : ℝ) * (Real.sqrt ((k:ℝ)+1) * squareRootEnvelope (6717/1000) k)) := by
        unfold scale
        ring
      _ ≤ _ := by
        gcongr
        unfold squareRootEnvelope
        positivity
  have hNat : fullWork L k ≤ C * (2^k * cellRate k) := by exact_mod_cast hN
  exact (Nat.add_le_add_right hNat 9).trans (by
    rw [Nat.add_mul, Nat.mul_add C]
    have h9 : 9 ≤ 9*(2^k*cellRate k+1) := by omega
    omega)

/-- A single witness serves all widths and inputs, with exactly the
rounded rate required for the tight root-free transfer. -/
theorem closed_tight (step : OpenWalsh) (L : Ledger) (degree : ℕ) (hd : 1 ≤ degree)
    (hstep : LocalStep step L degree) (margins : Margins L) :
    ∃ C : ℕ, ∀ k (v : Binary.Bits k → ℂ),
      (run (close step) (input k v)).OK (output k v)
        (C*(2^k*cellRate k+1)) (peak degree k) := by
  obtain ⟨C,hC⟩ := charged_bound L margins
  exact ⟨C, fun k v => (close_ok step L degree hd hstep k v).mono (hC k) le_rfl⟩

end
end AdaptiveDFT.AdaptiveRootFreeDriver


