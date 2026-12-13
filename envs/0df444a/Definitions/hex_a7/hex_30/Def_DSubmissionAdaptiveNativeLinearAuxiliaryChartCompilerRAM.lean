-- Prove2me | Definitions.hex_a7.hex_30.Def_DSubmissionAdaptiveNativeLinearAuxiliaryChartCompilerRAM
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryChartCompilerRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:08:33.991054+00:00
-- url     : https://prove2.me/theorems/a7303f23-0baa-523e-9a90-7b4ba4884b09
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryChartCompilerRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_80.hex_87.Def_DSubmissionAdaptiveNativeLinearAuxiliaryNativeRAM
import Definitions.hex_17.hex_49.Def_DSubmissionAdaptiveNativeLinearAuxiliaryPivotMasksRAM
import Definitions.hex_05.hex_f4.Def_DSubmissionAdaptiveNativeLinearAuxiliaryTransposeRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compile the free auxiliary charts from physical endpoint letters

The program reads the orientation-specific canonical endpoint coordinates, scans
for the pivot, and constructs the two packed short matrices from the native
primal and dual frame columns. Their signed column lift consumes these matrices
directly. -/
namespace AdaptiveDFT.LinearAuxiliaryChartCompilerRAM
open OAI.PowerSaving hiding Vec
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLabelFrames AdaptiveProductChart
open scoped Matrix
open LinearCanonicalLabelRAM (Slot slotWords flat ordered slotTag numberedChart)
open LinearAuxiliaryMatrixRAM (Vec Mat masks seq pair)
open LinearAuxiliaryNativeRAM (width native directory)
noncomputable section

abbrev Bits := Ty.a w
abbrev Banks := p LinearAuxiliaryNativeRAM.Data LinearAuxiliaryNativeRAM.Data
abbrev Plan := p (p LinearCanonicalLabelRAM.Source Bits) w
abbrev Header := LinearChartDescriptorRAM.Input
abbrev Setup := p Header Banks
abbrev Ready := p (p w Bits) Banks
def fst {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := f.comp (.atom .snd)

def endpoint (dual : Bool) : Prog false Plan (p Bits Bits) :=
  (Code.fork (.atom .fst) (.atom (.lit dual.toNat))).comp LinearCanonicalLabelRAM.prepareFlat
def nativeArgs : Prog false Plan LinearAuxiliaryNativeRAM.Input :=
  let src := fst (.atom .fst)
  let words := snd src
  let fields := snd words
  let ao := (fst src).fork (fst fields)
  let rest := (fst (snd fields)).fork ((snd (snd fields)).fork (snd (.atom .fst)))
  (ao.fork rest).fork (fst words)
def setup (dual : Bool) : Prog false Plan Setup :=
  ((Code.atom .snd).fork (endpoint dual)).fork (nativeArgs.comp (LinearAuxiliaryNativeRAM.generate dual))
def ready : Prog false Setup Ready :=
  (((.atom .fst : Prog false Setup Header).comp LinearChartDescriptorRAM.scan).fork (fst (snd (.atom .fst)))).fork (.atom .snd)
def one (dualNative : Bool) : Prog false Ready Bits :=
  (Code.fork (.atom .fst) (if dualNative then snd (.atom .snd) else fst (.atom .snd))).comp LinearAuxiliaryPivotMasksRAM.generate
def generate (dual : Bool) : Prog false Plan (p Bits Bits) :=
  (setup dual).comp (ready.comp ((one false).fork (one true)))

def physical {L a n d : ℕ} (v A o : Anchors L a) (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (h : ℕ) : Plan.T :=
  ((LinearCanonicalLabelRAM.physical v A o order,slotWords s),h)
def tapes {L a n d : ℕ} (v A o : Anchors L a) (order : Fin n → LocalTag A o) (s : Fin d → Slot n) (dual : Bool) :=
  ordered dual (flat order s (coordinates A o (label v))) (flat order s (LinearCanonicalLabelRAM.pairing v A o))
def chart {L a d : ℕ} (ha : Even a) (A o : Anchors L a) (ho : ∀ i,A i≠o i) (e : Fin d ≃ Tag A o) (dual : Bool) :=
  let B := numberedChart ha A o ho e
  if dual then LinearAdaptedPivot.dualChart B ha else B
def matrix {L a : ℕ} (ha : Even a) (v : Anchors L a) (D : Vec (width L a+1) ≃ₗ[Bit] Ambient L a)
    (p : Fin (width L a+1)) (r : Bool) : Mat (width L a) :=
  LinearAuxiliaryPivotMasksRAM.matrix p (D.symm (label v)) (fun j => D.symm (native ha v j r))
def Work (L a n : ℕ) :=
  let d := width L a+1
  LinearAuxiliaryNativeRAM.Work L a n d+4000*(L+1)*(a+3)+600*(n+1)+290*(d+1)+470*d^2+300
def Cap (L a n : ℕ) :=
  LinearAuxiliaryNativeRAM.Cap L a n (width L a+1)+2^(width L a)+width L a+10

theorem generate_ok {L a n : ℕ} (ha : Even a) (v A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (order : Fin n → LocalTag A o) (s : Fin (width L a+1) → Slot n) (e : Fin (width L a+1) ≃ Tag A o)
    (he : ∀ i,slotTag order (s i)=e i) (dual : Bool) (h : ℕ) (p : Fin (width L a+1))
    (hp : LinearChartDescriptorRAM.First (tapes v A o order s dual).1 h p.val) :
    let D := chart ha A o ho e dual
    (run (generate dual) (physical v A o order s h)).OK
      (masks (matrix ha v D p false),masks (matrix ha v D p true)) (Work L a n) (Cap L a n) := by
  intro D
  let w' := width L a
  let d := w'+1
  let cap := Cap L a n
  let x := physical v A o order s h
  let T := tapes v A o order s dual
  let dirs (r : Bool) := directory ha v A o order s dual r
  let y : Setup.T := ((h,T),dirs false,dirs true)
  let z : Ready.T := ((p.val,T.1),dirs false,dirs true)
  have hc : LinearAuxiliaryNativeRAM.Cap L a n d≤cap := by exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have hc' : Preparation.wordBound a L+L*a+L+a+n+d+30≤cap := by
    unfold LinearAuxiliaryNativeRAM.Cap LinearAuxiliaryCanonicalRAM.ReadCap at hc; omega
  have hlen : T.1.len=d := by cases dual <;> rfl
  have harg : (run (Code.fork (.atom .fst) (.atom (.lit dual.toNat)) : Prog false Plan LinearCanonicalLabelRAM.FlatSource) x).OK
      ((LinearCanonicalLabelRAM.physical v A o order,slotWords s),dual.toNat) 3 cap := by
    cases dual <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.word,Bill.pass]
    omega
  have hv := seq harg ((LinearCanonicalLabelRAM.prepareFlat_ok ha v A o order s dual).mono le_rfl hc')
  have hept := pair (s:=Plan) (x:=x) (f:=.atom .snd) (Bill.one_ok h cap) hv
  have harg' : (run nativeArgs x).OK
      (LinearAuxiliaryCanonicalRAM.metaWords A o order s,Preparation.letters v) 100 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [nativeArgs,fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hsetup := pair hept (seq harg' ((LinearAuxiliaryNativeRAM.generate_ok ha v A o order s dual).mono le_rfl hc))
  have hs := (LinearChartDescriptorRAM.scan_ok h p.val T.1 T.2 hp).mono le_rfl (by omega : T.1.len+3≤cap)
  have hscan := seq (s:=Setup) (x:=y) (f:=.atom .fst) (Bill.one_ok (h,T) cap) hs
  have hproj : (run (fst (snd (.atom .fst)) : Prog false Setup Bits) y).OK T.1 6 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hready := pair (pair hscan hproj) (g:=.atom .snd) (Bill.one_ok (dirs false,dirs true) cap)
  have hvcoord (i : Fin d) : T.1.look i 0=(D.symm (label v) i).val := by
    have u := LinearAuxiliaryCanonicalRAM.coordinate ha A o ho (label v) order s e he dual i
    cases dual <;> exact u
  have hone (r : Bool) : (run (one r) z).OK (masks (matrix ha v D p r)) (235*d^2+12) cap := by
    have hdir (j : Fin w') (k : Fin d) : ((dirs r).look j (Tape.empty _)).look k 0=(D.symm (native ha v j r) k).val := by
      rw [Tape.look_of_lt (dirs r) (Tape.empty _) j.isLt]
      exact LinearAuxiliaryCanonicalRAM.coordinate ha A o ho _ order s e he dual k
    have hu := LinearAuxiliaryPivotMasksRAM.generate_ok p (D.symm (label v)) (fun j => D.symm (native ha v j r))
      T.1 (dirs r) cap (by dsimp [cap,Cap]; omega) rfl hvcoord hdir
    have hread : (run (Code.fork (.atom .fst) (if r then snd (.atom .snd) else fst (.atom .snd)) :
          Prog false Ready LinearAuxiliaryPivotMasksRAM.Input) z).OK ((p.val,T.1),dirs r) 8 cap := by
      cases r <;> refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
    exact (seq hread hu).mono (by dsimp only [d,w']; omega) le_rfl
  exact (seq hsetup (seq hready (pair (hone false) (hone true)))).mono
    (by unfold Work; dsimp only [d,w'] at *; rw [hlen]; omega) le_rfl

abbrev Input := p (p (p w w) w) Plan
/-- Signed ingress in the direct case, and chirp-free transpose in the shared
destination case. The input contains the two radices and column count. -/
def compile (shared dual : Bool) : Prog false Input MiddleGaugeTableRAM.Gauge :=
  let rows := (.atom .snd : Prog false Input Plan).comp (generate dual)
  let args := ((fst (.atom .fst)).fork rows).fork (snd (.atom .fst))
  args.comp (if shared then LinearAuxiliaryTransposeRAM.compile else LinearAuxiliaryEndpointRAM.compile true)
def table {n : ℕ} (shared : Bool) (m f : ℕ) (P Q : Mat n) :=
  if shared then LinearAuxiliaryEndpointRAM.table false m f Pᵀ Qᵀ else LinearAuxiliaryEndpointRAM.table true m f P Q
def CompleteWork (L a n m f : ℕ) := Work L a n + LinearAuxiliaryEndpointRAM.Work m (width L a) f+310*(width L a+1)^2+60
def CompleteCap (L a n m f : ℕ) := max (Cap L a n) (LinearAuxiliaryEndpointRAM.Cap m (width L a) f)

theorem compile_ok {L a n : ℕ} (ha : Even a) (v A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (order : Fin n → LocalTag A o) (s : Fin (width L a+1) → Slot n) (e : Fin (width L a+1) ≃ Tag A o)
    (he : ∀ i,slotTag order (s i)=e i) (shared dual : Bool) (m f h : ℕ) (p : Fin (width L a+1))
    (hp : LinearChartDescriptorRAM.First (tapes v A o order s dual).1 h p.val) :
    let D := chart ha A o ho e dual
    (run (compile shared dual) (((2^m,2^(width L a)),f),physical v A o order s h)).OK
      (table shared m f (matrix ha v D p false) (matrix ha v D p true))
      (CompleteWork L a n m f) (CompleteCap L a n m f) := by
  intro D
  let x := physical v A o order s h
  let y : Input.T := (((2^m,2^(width L a)),f),x)
  let P := matrix ha v D p false
  let Q := matrix ha v D p true
  let cap := CompleteCap L a n m f
  have hgen := seq (s:=Input) (x:=y) (f:=.atom .snd) (Bill.one_ok x cap)
    ((generate_ok ha v A o ho order s e he dual h p hp).mono le_rfl (Nat.le_max_left _ _))
  have hrad : (run (fst (.atom .fst) : Prog false Input (Ty.p w w)) y).OK (2^m,2^(width L a)) 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [fst,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have hf : (run (snd (.atom .fst) : Prog false Input w) y).OK f 3 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pay,Bill.pass]
  have harg := pair (pair hrad hgen) hf
  have hn : 0 < m+width L a := by unfold width; omega
  cases shared with
  | false =>
    have ht := (LinearAuxiliaryEndpointRAM.compile_ok true m f P Q hn).mono le_rfl (Nat.le_max_right (Cap L a n) _)
    exact (seq harg ht).mono (by unfold CompleteWork; omega) le_rfl
  | true =>
    have ht := (LinearAuxiliaryTransposeRAM.compile_ok m f P Q hn).mono le_rfl (Nat.le_max_right (Cap L a n) _)
    exact (seq harg ht).mono (by unfold CompleteWork; omega) le_rfl

/-- Each entry is an actual tail coordinate of the pivot-adapted physical
frame reader applied to the corresponding native frame column. -/
theorem matrix_read {L a : ℕ} (ha : Even a) (v : Anchors L a) (D : Vec (width L a+1) ≃ₗ[Bit] Ambient L a)
    (p : Fin (width L a+1)) (hp : D.symm (label v) p=1) (r : Bool) (i j : Fin (width L a)) :
    matrix ha v D p r i j=(LinearAdaptedPivot.read D (label v) (LinearAdaptedPivot.pairing (gram (label v))) p hp
      (native ha v j r)).2.val (p.succAbove i) :=
  LinearAuxiliaryPivotMasksRAM.read_adapted _ _ _ _ hp _ _ _

/-- Orthogonality alone supplies the scan witness for the complete physical
compiler. The scan also produces a valid pivot of the actual endpoint. -/
theorem compile_of_orthogonal {L a n : ℕ} (ha : Even a) (v A o : Anchors L a) (ho : ∀ i,A i≠o i)
    (order : Fin n → LocalTag A o) (s : Fin (width L a+1) → Slot n) (e : Fin (width L a+1) ≃ Tag A o)
    (he : ∀ i,slotTag order (s i)=e i) (shared dual : Bool) (m f h : ℕ) :
    let D := chart ha A o ho e dual
    (∀ j : Fin (width L a+1), j.val<h → dot (gram (label v)) (D (unit j))=0) →
    ∃ p : Fin (width L a+1), D.symm (label v) p=1 ∧
      (run (compile shared dual) (((2^m,2^(width L a)),f),physical v A o order s h)).OK
        (table shared m f (matrix ha v D p false) (matrix ha v D p true))
        (CompleteWork L a n m f) (CompleteCap L a n m f) := by
  intro D hortho
  let T := tapes v A o order s dual
  obtain ⟨i,hp⟩ := LinearCanonicalLabelRAM.pivot_of_orthogonal ha v A o ho order s e he dual h hortho
  have hlen : T.1.len=width L a+1 := by cases dual <;> rfl
  let p : Fin (width L a+1) := ⟨i,hlen ▸ hp.2.1⟩
  have hu := congrArg Prod.fst (LinearCanonicalLabelRAM.flat_coordinates ha v A o ho order s e he dual p)
  change (T.1.look i 0:Bit)=D.symm (label v) p at hu
  have hi : T.1.look i 0=1 := hp.2.2.1
  rw [hi,Nat.cast_one] at hu
  exact ⟨p,hu.symm,compile_ok ha v A o ho order s e he shared dual m f h p hp⟩

end
end AdaptiveDFT.LinearAuxiliaryChartCompilerRAM


