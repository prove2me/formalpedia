-- Prove2me | Definitions.hex_79.hex_64.Def_DSubmissionAdaptiveNativeLinearCoverSpectrumRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverSpectrumRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:01:11.698867+00:00
-- url     : https://prove2.me/theorems/7964a1d7-3395-5280-9a09-fa0070308268
-- title:
--   D module Submission.AdaptiveNative.LinearCoverSpectrumRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_64.hex_48.Def_DSubmissionAdaptiveNativeFlatLabelConvolutionRAM
import Definitions.hex_b7.hex_66.Def_DSubmissionAdaptiveNativeMiddleGradeInjectionRAM
import Definitions.hex_ca.hex_16.Def_DSubmissionAdaptiveNativeLinearCoverTapRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Preparation of a flat first-hit spectrum

The fixed RAM code performs one stride-one Walsh transform, constructs the
scalar tape length by charged unit additions, inverts it once, and scales
each occupied entry. The tap classifier can supply the input tape from a
packed bank of translated difference tuples.
-/

namespace AdaptiveDFT.LinearCoverSpectrumRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveSignedRoutingRAM.Butterfly (direct direct_ok iterLayers iterLayers_len)
open FlatLabelConvolutionRAM (pack pack_lt packEquiv flat_walsh)
open AdaptiveLinearCover (Bits walsh convolution)
noncomputable section

abbrev Input := p w (a sc)
abbrev ScaleInput := p sc (a sc)
def fst {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .fst)
def snd {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .snd)
def get {u v : Ty} (f : Prog false u (a v)) (i : Prog false u w) :=
  Code.comp (.fork f i) (.atom .look)
def length {u v : Ty} (f : Prog false u (a v)) := Code.comp f (.atom .len)
theorem seq {u v t : Ty} {f : Prog false u v} {g : Prog false v t}
    {x : u.T} {y : v.T} {z : t.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g y).OK z l cap) : (run (f.comp g) x).OK z (k+l+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)
theorem pair {u v t : Ty} {f : Prog false u v} {g : Prog false u t}
    {x : u.T} {y : v.T} {z : t.T} {k l cap : ℕ} (hf : (run f x).OK y k cap)
    (hg : (run g x).OK z l cap) : (run (f.fork g) x).OK (y,z) (k+(l+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ _))

def denominator : Prog false Input sc :=
  (length (.atom .snd)).comp (MiddleGradeInjectionRAM.integer.comp (.atom .inv))
def transformed : Prog false Input (a sc) :=
  (.fork (.atom .fst) (.fork (.atom (.lit 1)) (.atom .snd)) : Prog false Input
    (AdaptiveSignedRoutingRAM.Butterfly.DirectInput .scalar)).comp direct
def scaleCell : Prog false (p ScaleInput w) sc :=
  (Code.fork (fst (.atom .fst)) (get (snd (.atom .fst)) (.atom .snd))).comp (.atom (.scale .scalar))
def scale : Prog false ScaleInput (a sc) := .tab (length (.atom .snd)) scaleCell

/-- Normalize the scalar Walsh transform of an occupied tap tape. -/
def prepare : Prog false Input (a sc) := (denominator.fork transformed).comp scale

def spectrum (ell : ℕ) (taps : Tape ℂ) : Tape ℂ :=
  Tape.tab taps.len fun i => (taps.len : ℂ)⁻¹ * (iterLayers 1 taps ell).look i 0

theorem scale_ok (d : ℂ) (Y : Tape ℂ) (cap : ℕ) (hY : Y.len ≤ cap) :
    (run scale (d,Y)).OK (Tape.tab Y.len fun i => d*Y.look i 0) (20*(Y.len+1)) cap := by
  have hn : (run (length (.atom .snd) : Prog false ScaleInput w) (d,Y)).OK Y.len 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [length,Code.run,Atom.run,Bill.word,Bill.one,Bill.pass,Bill.pay,hY]
  have hc (i : ℕ) (_hi : i<Y.len) : (run scaleCell ((d,Y),i)).OK (d*Y.look i 0) 13 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [scaleCell,get,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have ht := Bill.tab_ok (fun _ => 13) Y.len cap (0:ℂ) hY hc
  exact ((hn.pass ht).pay (t:=1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl

theorem prepare_ok (ell : ℕ) (taps : Tape ℂ) (hsize : taps.len=2^ell) :
    (run prepare (ell,taps)).OK (spectrum ell taps)
      (150*(taps.len+1)*(ell+1)) (2*taps.len+ell+4) := by
  let cap := 2*taps.len+ell+4
  let d := (taps.len : ℂ)⁻¹
  let Y := iterLayers 1 taps ell
  have hY : Y.len=taps.len := iterLayers_len ..
  have hn : taps.len ≤ cap := by dsimp [cap]; omega
  have hp : 0<taps.len := hsize ▸ Nat.two_pow_pos ell
  have hl : (run (length (.atom .snd) : Prog false Input w) (ell,taps)).OK taps.len 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [length,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hn]
  have hi : (run (.atom .inv : Prog false sc sc) (taps.len:ℂ)).OK d 1 cap := by
    exact ⟨rfl,le_rfl,Nat.zero_le _,by change (taps.len : ℂ) ≠ 0; exact_mod_cast hp.ne'⟩
  have hd := seq hl (seq (MiddleGradeInjectionRAM.integer_ok taps.len cap hn) hi)
  have hargs : (run (.fork (.atom .fst) (.fork (.atom (.lit 1)) (.atom .snd)) :
      Prog false Input (AdaptiveSignedRoutingRAM.Butterfly.DirectInput .scalar)) (ell,taps)).OK
      (ell,1,taps) 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,cap]
  have hdir := (direct_ok .scalar 1 taps ell).mono le_rfl (show taps.len+1*2^ell+ell+4≤cap by
    rw [←hsize,one_mul]; dsimp [cap]; omega)
  have h := seq (pair hd (seq hargs hdir)) (scale_ok d Y cap (hY ▸ hn))
  change (run prepare (ell,taps)).OK _ _ _
  simpa only [prepare,denominator,transformed,spectrum,cap,d,Y,iterLayers_len] using h.mono (show _ ≤ 150*(taps.len+1)*(ell+1) by rw [hY]; ring_nf; omega) le_rfl

/-- The prepared entries satisfy the exact hypothesis of the flat convolution. -/
theorem prepare_hspec (ell : ℕ) (taps : Tape ℂ) (hsize : taps.len=2^ell)
    (mask : Bits (Fin ell) → ℂ) (hmask : ∀ u, taps.look (pack ell u) 0=mask u)
    (u : Bits (Fin ell)) :
    (run prepare (ell,taps)).val.look (pack ell u) 0 = walsh mask u / Fintype.card (Bits (Fin ell)) := by
  rw [(prepare_ok ell taps hsize).result,spectrum,Tape.look_tab,if_pos (hsize ▸ pack_lt ell u)]
  have hw := flat_walsh ell 1 taps (by simp [hsize]) 0 (by decide) u
  simp only [mul_one,add_zero] at hw
  rw [hw,funext hmask,hsize,div_eq_inv_mul]
  simp [Bits,ZMod.card]

/-- Canonical label-major storage, indexed by the consumer's bit packing. -/
def packed {α : Type} (ell : ℕ) (f : Bits (Fin ell) → α) : Tape α :=
  ⟨2^ell,fun i => f ((packEquiv ell).symm i)⟩

theorem packed_read {α : Type} (ell : ℕ) (f : Bits (Fin ell) → α) (u : Bits (Fin ell)) (default : α) :
    (packed ell f).look (pack ell u) default=f u := by
  rw [Tape.look_of_lt _ _ (pack_lt ell u)]
  change f ((packEquiv ell).symm ((packEquiv ell) u))=f u
  simp

open AdaptiveLinearCondition (Difference values roundBudget hitTuples)
open LinearCoverScoreRAM (Rows DifferenceBank Pending tupleDifference)
open LinearCoverFamilyRAM (Colours history)

abbrev TapInput := p (p w Colours) DifferenceBank
def tapArgs : Prog false (p TapInput w) LinearCoverTapRAM.AtTap :=
  .fork (fst (fst (.atom .fst))) (.fork (snd (fst (.atom .fst))) (get (snd (.atom .fst)) (.atom .snd)))
def taps : Prog false TapInput (a sc) :=
  .tab (length (.atom .snd)) (tapArgs.comp LinearCoverTapRAM.tap)

/-- Materialize the first-hit scalars and pass the new tape to spectral preparation. -/
def fromDifferences : Prog false (p w TapInput) (a sc) :=
  (Code.fork (.atom .fst) ((.atom .snd : Prog false (p w TapInput) TapInput).comp taps)).comp prepare

def firstMask {ell s b : ℕ} (j : Fin (roundBudget b s)) (z : Bits (Fin ell) → Difference s b)
    (u : Bits (Fin ell)) : ℂ := by classical exact if values (z u) ∈ hitTuples s b j then 1 else 0

def setupWork (ell s b : ℕ) : ℕ :=
  (2^ell+1)*((roundBudget b s+1)*(150*(s+1)*(b+1)+55)+100) + 150*(2^ell+1)*(ell+1)+6

def setupCap (ell s b : ℕ) : ℕ :=
  max (s+b+2^s+roundBudget b s+6) (2*2^ell+ell+4)

theorem taps_ok {ell s b : ℕ} (j : Fin (roundBudget b s)) (z : Bits (Fin ell) → Difference s b)
    (D : Pending) (hsize : D.len=2^ell)
    (hpack : ∀ u, D.look (pack ell u) (Tape.empty _)=tupleDifference (z u)) :
    (run taps ((j.val,history (Finset.univ : Finset (Difference s b)) (roundBudget b s)),D)).OK
      (packed ell (firstMask j z)) ((2^ell+1)*((roundBudget b s+1)*(150*(s+1)*(b+1)+55)+100))
      (setupCap ell s b) := by
  let H := history (Finset.univ : Finset (Difference s b)) (roundBudget b s)
  let x : TapInput.T := ((j.val,H),D)
  let cap := setupCap ell s b
  let T := packed ell (firstMask j z)
  let cost := (roundBudget b s+1)*(150*(s+1)*(b+1)+55)+80
  have hc : s+b+2^s+roundBudget b s+6≤cap := le_max_left _ _
  have hd : 2*2^ell+ell+4≤cap := le_max_right _ _
  have hl : (run (length (.atom .snd) : Prog false TapInput w) x).OK (2^ell) 3 cap := by
    refine ⟨?_,?_,?_,?_⟩ <;> simp [length,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,x,hsize]
    omega
  have hcell (i : ℕ) (hi : i<2^ell) : (run (tapArgs.comp LinearCoverTapRAM.tap) (x,i)).OK
      (T.look i 0) cost cap := by
    let u := (packEquiv ell).symm ⟨i,hi⟩
    have hu : pack ell u=i := congrArg Fin.val ((packEquiv ell).apply_symm_apply ⟨i,hi⟩)
    have hD : D.look i (Tape.empty _)=tupleDifference (z u) := hu ▸ hpack u
    have ha : (run tapArgs (x,i)).OK (j.val,H,tupleDifference (z u)) 19 cap := by
      refine ⟨?_,?_,?_,?_⟩ <;> simp [tapArgs,fst,snd,get,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay,Ty.blank,x,hD]
    have ht := (LinearCoverTapRAM.tap_ok (z u) j).mono le_rfl hc
    have he : T.look i 0 = firstMask j z u := hu ▸ packed_read ell (firstMask j z) u 0
    rw [he]
    exact (seq ha ht).mono (by dsimp [cost]; omega) le_rfl
  have ht := Bill.tab_ok (fun _ => cost) (2^ell) cap (0:ℂ) (by omega) hcell
  have he : (Tape.tab (2^ell) fun i => T.look i 0)=T := by
    apply Tape.ext_look (a:=Tape.tab (2^ell) fun i => T.look i 0) (b:=T) rfl (0:ℂ)
    intro i hi
    change i<2^ell at hi
    rw [Tape.look_tab,if_pos hi]
  rw [he] at ht
  have h := (hl.pass (f:= fun n => Bill.tab n (0:ℂ) (fun i => run (tapArgs.comp LinearCoverTapRAM.tap) (x,i))) ht).pay (t:=1) (Nat.zero_le cap)
  exact h.mono (by simp [cost]; ring_nf; omega) le_rfl

theorem fromDifferences_ok {ell s b : ℕ} (j : Fin (roundBudget b s)) (z : Bits (Fin ell) → Difference s b)
    (D : Pending) (hsize : D.len=2^ell)
    (hpack : ∀ u, D.look (pack ell u) (Tape.empty _)=tupleDifference (z u)) :
    (run fromDifferences (ell,(j.val,history (Finset.univ : Finset (Difference s b)) (roundBudget b s)),D)).OK
      (spectrum ell (packed ell (firstMask j z))) (setupWork ell s b) (setupCap ell s b) := by
  let H := history (Finset.univ : Finset (Difference s b)) (roundBudget b s)
  let x : (p w TapInput).T := (ell,(j.val,H),D)
  let T := packed ell (firstMask j z)
  let cap := setupCap ell s b
  have ht := seq (f:=(.atom .snd : Prog false (p w TapInput) TapInput)) (x:=x)
    (Bill.one_ok x.2 cap) (taps_ok j z D hsize hpack)
  have ha := pair (f:=(.atom .fst : Prog false (p w TapInput) w)) (x:=x) (Bill.one_ok ell cap) ht
  have hp := (prepare_ok ell T rfl).mono le_rfl (show 2*T.len+ell+4 ≤ cap from le_max_right _ _)
  exact (seq ha hp).mono (by dsimp [setupWork,T,packed]; omega) le_rfl

/-- The actual output of first-hit classification and preparation can be given
directly to the flat query mixer. -/
theorem fromDifferences_hspec {ell s b : ℕ} (j : Fin (roundBudget b s)) (z : Bits (Fin ell) → Difference s b)
    (D : Pending) (hsize : D.len=2^ell)
    (hpack : ∀ u, D.look (pack ell u) (Tape.empty _)=tupleDifference (z u)) (t : Bits (Fin ell)) :
    (run fromDifferences (ell,(j.val,history (Finset.univ : Finset (Difference s b)) (roundBudget b s)),D)).val.look
      (pack ell t) 0 = walsh (firstMask j z) t / Fintype.card (Bits (Fin ell)) := by
  rw [(fromDifferences_ok j z D hsize hpack).result]
  let T := packed ell (firstMask j z)
  exact (congrArg (fun Y : Tape ℂ => Y.look (pack ell t) 0) (prepare_ok ell T rfl).result).symm.trans
    (prepare_hspec ell T rfl _ (fun u => packed_read ell _ u 0) t)

open AdaptiveLinearCover (Tuple FreeBit pivotChart representative cosetLabel cosetColour)

/-- Every translated kernel label is a genuine difference when the chosen
pivot has coefficient one in each coordinate. -/
def chartDifference {s b : ℕ} (a : Tuple s b) (p : Fin s → Fin b)
    (hp : ∀ i, a i (p i)=1) (u : Bits (FreeBit p)) : Difference s b :=
  fun i => ⟨(pivotChart a p u + representative p) i,by
    intro hz
    have hc := congrFun (AdaptiveLinearCover.colour_of_label a p hp 1 u) i
    change AdaptiveLinearCover.dot (a i) (cosetLabel a p 1 u i) = 1 at hc
    have he : cosetLabel a p 1 u i = (pivotChart a p u+representative p) i := by
      funext k
      simp [cosetLabel,AdaptiveLinearCover.shift]
    simp [he,hz,AdaptiveLinearCover.dot] at hc⟩

theorem firstMask_chart {ell s b : ℕ} (j : Fin (roundBudget b s)) (p : Fin s → Fin b)
    (hp : ∀ i, AdaptiveLinearCondition.family s b j i (p i)=1)
    (coords : FreeBit p ≃ Fin ell) (u : Bits (Fin ell)) :
    firstMask j (fun v => chartDifference (AdaptiveLinearCondition.family s b j) p hp (v ∘ coords)) u =
      AdaptiveLinearCover.tap (AdaptiveLinearCondition.family s b) j (representative p)
        (pivotChart (AdaptiveLinearCondition.family s b j) p) (u ∘ coords) := by
  classical
  simp only [firstMask,AdaptiveLinearCover.tap,AdaptiveLinearCondition.hitTuples_iff]
  rfl

/-- For occupied opposite cosets, the mixed row from the computed spectrum is
the sum over exactly the source labels assigned to this round. -/
theorem mix_chart {ell s b : ℕ} (j : Fin (roundBudget b s)) (p : Fin s → Fin b)
    (hp : ∀ i, AdaptiveLinearCondition.family s b j i (p i)=1)
    (coords : FreeBit p ≃ Fin ell) (D : Pending) (hsize : D.len=2^ell)
    (hpack : ∀ u, D.look (pack ell u) (Tape.empty _)=tupleDifference
      (chartDifference (AdaptiveLinearCondition.family s b j) p hp (u ∘ coords)))
    (c : Bits (Fin s)) (cl : Paint) (V : ℕ) (X : Tape ℂ) (hX : X.len=2^ell*V)
    (x : ℕ) (hx : x<V) (t : Bits (Fin ell)) :
    let a := AdaptiveLinearCondition.family s b j
    let spec := (run fromDifferences (ell,(j.val,history (Finset.univ : Finset (Difference s b))
      (roundBudget b s)),D)).val
    (run (FlatLabelConvolutionRAM.mix cl) ((ell,V),spec,X)).val.look (pack ell t*V+x) 0 =
      ∑ u : Bits (Fin ell), (if cosetLabel a p c (u ∘ coords) + cosetLabel a p (c+1) (t ∘ coords)
        ∈ hitTuples s b j then (1:ℂ) else 0) * X.look (pack ell u*V+x) 0 := by
  classical
  intro a spec
  let z (u : Bits (Fin ell)) := chartDifference a p hp (u ∘ coords)
  rw [FlatLabelConvolutionRAM.mix_convolution cl ell V spec X hX (firstMask j z)
    (fromDifferences_hspec j z D hsize hpack) x hx t,convolution]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (· * X.look (pack ell u*V+x) 0)
  rw [show firstMask j z (t+u)=_ from firstMask_chart j p hp coords (t+u)]
  have he : (t+u) ∘ coords = u ∘ coords + t ∘ coords := by rw [add_comm t u]; rfl
  rw [he,←AdaptiveLinearCover.firstHit_matrix _ _ _ _ c]
  simp only [cosetLabel,AdaptiveLinearCondition.hitTuples_iff,a]

end
end AdaptiveDFT.LinearCoverSpectrumRAM


