-- Prove2me | Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
-- name    : DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:16:03.352858+00:00
-- url     : https://prove2.me/theorems/ec205863-7ee1-5ded-b473-2fc465221ee7
-- title:
--   D module Submission.AdaptiveNative.WidthRectanglePlansRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_25.hex_48.Def_DSubmissionAdaptiveNativeWidthRectangleCacheRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Install cached rectangles in the directed grade plan table

Each adjacent pair borrows the rank tape for its orientation. The rectangle
families are constructed once outside both tabulations. Empty table cells
carry the default plan and are never used by the middle-layer traversal. -/

namespace AdaptiveDFT.WidthRectanglePlansRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open LinearAuxiliaryMatrixRAM (seq pair tabulate)
open LinearMiddleWidthPlanRAM (layout m L f t W volume)
open LinearMiddleTraversalSetupRAM (Context Width Plans Adjacent bits rankTable)
open GradeBoundaryPlanRAM (Caches Dims)
open PreparedGradeBoundaryRAM (Plan)
open WidthRectangleCacheRAM (alpha alpha_even)
noncomputable section

abbrev Ready := p Context Caches
abbrev Row := p Ready w
abbrev Cell := p Row w

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def op {s : Ty} (o : NOp) (x y : Prog false s w) : Prog false s w :=
  (x.fork y).comp (.atom (.int o))
def get {s u : Ty} (a₀ : Prog false s (a u)) (i : Prog false s w) :=
  (a₀.fork i).comp (.atom .look)
def len {s u : Ty} (v : Prog false s (a u)) := v.comp (.atom .len)

def original : Prog false Context Width := fst (.atom .fst)
def cache : Prog false Context Ready :=
  (Code.atom .id).fork (original.comp WidthRectangleCacheRAM.compile)

def originalTable : Prog false Ready Width := (Code.atom .fst).comp original
def side : Prog false Ready w := op .add (fst (fst (snd originalTable))) (lit 1)

def readyAt : Prog false Cell Ready := fst (.atom .fst)
def contextAt : Prog false Cell Context := fst readyAt
def widthAt : Prog false Cell Width := contextAt.comp original
def src : Prog false Cell w := snd (.atom .fst)
def dst : Prog false Cell w := .atom .snd
def gradesAt : Prog false Cell (a (a w)) := snd (snd (fst contextAt))
def sizeAt (g : Prog false Cell w) : Prog false Cell w := len (get gradesAt g)

def dims : Prog false Cell Dims :=
  let D := fst (snd (snd (snd (snd widthAt))))
  ((fst (fst D)).fork (fst (snd D))).fork ((fst (fst widthAt)).fork ((sizeAt src).fork (sizeAt dst)))
def rankArgs : Prog false Cell Adjacent := contextAt.fork (src.fork dst)
def input : Prog false Cell GradeBoundaryPlanRAM.Input :=
  dims.fork ((rankArgs.comp LinearMiddleTraversalSetupRAM.adjacent).fork (snd readyAt))
def live : Prog false Cell Plan := input.comp GradeBoundaryPlanRAM.compile
def blank : Prog false Cell Plan := PlannerBlankRAM.make Plan

def dist : Prog false Cell w := op .add (op .sub src dst) (op .sub dst src)
def edge : Prog false Cell w :=
  .ifz dist (lit 0) (.ifz (op .sub dist (lit 1)) (lit 1) (lit 0))
def cell : Prog false Cell Plan := .ifz edge blank live
def row : Prog false Row (a Plan) := .tab ((Code.atom .fst).comp side) cell
def table : Prog false Ready Plans := .tab side row

def compile : Prog false Context Plans := cache.comp table

def size (n r : ℕ) : ℕ := (bits n).choose r
def adjacent (i j : ℕ) : Prop := i+1=j ∨ j+1=i
instance adjacentDecidable (i j : ℕ) : Decidable (adjacent i j) :=
  inferInstanceAs (Decidable (i+1=j ∨ j+1=i))

def planAt (n i j : ℕ) : Plan.T :=
  if adjacent i j then
    GradeBoundaryPlanRAM.output (L n) (alpha n) (m n) (f n) (size n i) (size n j) (volume n) (W n)
      (alpha_even n) (rankTable (bits n) i j) (WidthRectangleCacheRAM.free n)
  else Plan.blank

def plans (n : ℕ) : Plans.T :=
  Tape.tab (t n+1) fun i => Tape.tab (t n+1) (planAt n i)

def localWork (n i j : ℕ) : ℕ :=
  GradeBoundaryPlanRAM.work (L n) (alpha n) (m n) (f n) (size n i) (size n j) (volume n) (W n)
    (alpha_even n) (rankTable (bits n) i j) (WidthRectangleCacheRAM.free n)
def localCap (n i j : ℕ) : ℕ :=
  GradeBoundaryPlanRAM.cap (L n) (alpha n) (m n) (f n) (size n i) (size n j) (volume n) (W n)
    (alpha_even n) (rankTable (bits n) i j) (WidthRectangleCacheRAM.free n)
def boundaries (n : ℕ) (cost : ℕ → ℕ → ℕ) : ℕ :=
  ∑ i ∈ range (t n+1), ∑ j ∈ range (t n+1), if adjacent i j then cost i j else 0
def cellWork (n : ℕ) : ℕ := boundaries n (localWork n)+500+PlannerBlankRAM.work Plan
def cap (n : ℕ) : ℕ :=
  WidthRectangleCacheRAM.cap n+boundaries n (localCap n)+W n+volume n+m n+2^(bits n)+6*(t n+1)+40
def work (n : ℕ) : ℕ :=
  WidthRectangleCacheRAM.work n+100+((cellWork n+4)*(t n+1)+50)*(t n+1)

def data (n : ℕ) : Ready.T := (LinearMiddleTraversalSetupRAM.context n,WidthRectangleCacheRAM.output n)

theorem branch {s u : Ty} {f : Prog false s w} {g h : Prog false s u} {x : s.T}
    {n a b C : ℕ} {z : u.T} (hf : (run f x).OK n a C)
    (hg : (if n=0 then run g x else run h x).OK z b C) :
    (run (.ifz f g h) x).OK z (a+b+1) C :=
  (hf.pass (f:=fun m => if m=0 then run g x else run h x) hg).pay (Nat.zero_le C)

theorem edge_bill (n i j : ℕ) (hi : i < t n+1) (hj : j < t n+1) :
    (run edge ((data n,i),j)).OK (if adjacent i j then 1 else 0) 55 (cap n) := by
  let x : Cell.T := ((data n,i),j)
  let C := cap n
  let z := (i-j)+(j-i)
  have hPow : 0 < (2:ℕ)^(bits n) := Nat.two_pow_pos _
  have hC : 2*(t n+1)≤C := by unfold C cap; omega
  have hOne : 1≤C := by omega
  have hz : z≤C := by unfold z; omega
  have hD : (run dist x).OK z 22 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [dist,op,src,dst,snd,x,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay]
    omega
  have hSub : (run (op .sub dist (lit 1)) x).OK (z-1) 26 C := by
    have h := seq (pair hD (f:=dist) (g:=lit 1) (Bill.word_ok hOne))
      (f:=.fork dist (lit 1)) (g:=.atom (.int .sub)) (Bill.word_ok (show z-1≤C by omega))
    exact h
  by_cases he : adjacent i j
  · have hz1 : z=1 := by unfold z; unfold adjacent at he; omega
    unfold edge
    rw [if_pos he]
    refine (branch (b:=28) hD ?_).mono (by decide) le_rfl
    simp only [hz1,Nat.one_ne_zero,ite_false]
    refine branch (b:=1) hSub ?_
    rw [hz1,Nat.sub_self,if_pos rfl]
    exact Bill.word_ok hOne
  · have hz1 : z≠1 := by unfold z; unfold adjacent at he; omega
    unfold edge
    rw [if_neg he]
    by_cases h0 : z=0
    · refine (branch (b:=1) hD ?_).mono (by decide) le_rfl
      rw [if_pos h0]
      exact Bill.word_ok (Nat.zero_le C)
    · have h1 : z-1≠0 := by omega
      refine (branch (b:=28) hD ?_).mono (by decide) le_rfl
      rw [if_neg h0]
      refine branch (b:=1) hSub ?_
      rw [if_neg h1]
      exact Bill.word_ok (Nat.zero_le C)

theorem le_boundaries (n i j : ℕ) (hi : i<t n+1) (hj : j<t n+1)
    (he : adjacent i j) (cost : ℕ → ℕ → ℕ) :
    cost i j≤boundaries n cost := by
  unfold boundaries
  calc
    cost i j = (if adjacent i j then cost i j else 0) := (if_pos he).symm
    _ ≤ ∑ v ∈ range (t n+1), if adjacent i v then cost i v else 0 :=
      single_le_sum (f:=fun v => if adjacent i v then cost i v else 0) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hj)
    _ ≤ _ := single_le_sum (f:=fun u => ∑ v ∈ range (t n+1), if adjacent u v then cost u v else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

set_option maxHeartbeats 800000 in
theorem live_ok (n i j : ℕ) (hi : i<t n+1) (hj : j<t n+1) (he : adjacent i j) :
    (run live ((data n,i),j)).OK (planAt n i j) (localWork n i j+300) (cap n) := by
  let x : Cell.T := ((data n,i),j)
  let C := cap n
  let H := LinearMiddleTraversalSetupRAM.context n
  let F := WidthRectangleCacheRAM.free n
  let K := WidthRectangleCacheRAM.output n
  let R := rankTable (bits n) i j
  let D := GradeBoundaryPlanRAM.dims (W n) (volume n) (m n) (size n i) (size n j)
  have hPow : 0 < (2:ℕ)^(bits n) := Nat.two_pow_pos _
  have hC : localCap n i j≤C := (le_boundaries n i j hi hj he (localCap n)).trans (by unfold C cap; omega)
  have h1 : 1≤C := by unfold C cap; omega
  have hs : (bits n).choose i≤C := (Nat.choose_le_two_pow (bits n) i).trans (by unfold C cap; omega)
  have ht : (bits n).choose j≤C := (Nat.choose_le_two_pow (bits n) j).trans (by unfold C cap; omega)
  have he₁ : i<bits n+1 := by unfold bits; omega
  have he₂ : j<bits n+1 := by unfold bits; omega
  have hlook₁ : (SparseMiddleGradesRAM.levels (bits n)).look i (Tape.empty _) =
    SparseMiddleGradesRAM.grade (bits n) i := by
    rw [SparseMiddleGradesRAM.levels,Tape.look_tab,if_pos he₁]
  have hlook₂ : (SparseMiddleGradesRAM.levels (bits n)).look j (Tape.empty _) =
    SparseMiddleGradesRAM.grade (bits n) j := by
    rw [SparseMiddleGradesRAM.levels,Tape.look_tab,if_pos he₂]
  have hDims : (run dims x).OK D 145 C := by
    have hW : W n≤C := by unfold C cap; omega
    have hV : volume n≤C := by unfold C cap; omega
    have hm : m n≤C := by unfold C cap; omega
    refine ⟨?_,?_,?_,?_⟩ <;> simp [dims,sizeAt,gradesAt,contextAt,readyAt,widthAt,original,x,data,
      src,dst,fst,snd,get,len,D,LinearMiddleTraversalSetupRAM.context,LinearMiddleTraversalSetupRAM.base,
      layout,FlatMiddleSchedulerRAM.dims,GradeBoundaryPlanRAM.dims,Code.run,Atom.run,Bill.one,Bill.word,
      Bill.pass,Bill.pay,Ty.blank,hlook₁,hlook₂,size,SparseMiddleGradesRAM.grade_len,hs,ht]
  have hArg : (run rankArgs x).OK (H,i,j) 14 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [rankArgs,contextAt,readyAt,src,dst,fst,snd,x,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hK : (run (snd readyAt) x).OK K 7 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [readyAt,fst,snd,x,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hRank := seq hArg ((LinearMiddleTraversalSetupRAM.adjacent_ok n i j (by omega) (by omega) he).mono le_rfl h1)
  have hInput := pair hDims (pair hRank hK)
  have hDone := GradeBoundaryPlanRAM.compile_ok (L n) (alpha n) (m n) (f n) (size n i) (size n j)
    (volume n) (W n) (alpha_even n) R F (WidthRectangleCacheRAM.queries_pos n)
    (WidthRectangleCacheRAM.labels n).le (fun u hu v hv => WidthRectangleCacheRAM.free_fits n hu hv)
  rw [planAt,if_pos he]
  exact (seq hInput (hDone.mono le_rfl hC)).mono (by unfold localWork R F; omega) le_rfl

theorem cell_ok (n i j : ℕ) (hi : i<t n+1) (hj : j<t n+1) :
    (run cell ((data n,i),j)).OK (planAt n i j) (cellWork n) (cap n) := by
  have h := edge_bill n i j hi hj
  by_cases he : adjacent i j
  · rw [if_pos he] at h
    have hStep := live_ok n i j hi hj he
    have hBill : (if (1:ℕ)=0 then run blank ((data n,i),j) else run live ((data n,i),j)).OK
         (planAt n i j) (localWork n i j+300) (cap n) := by simpa only [Nat.one_ne_zero,ite_false] using hStep
    exact (branch h hBill).mono (by have := le_boundaries n i j hi hj he (localWork n); unfold cellWork; omega) le_rfl
  · rw [if_neg he] at h
    have hBill : (if (0:ℕ)=0 then run blank ((data n,i),j) else run live ((data n,i),j)).OK
        (planAt n i j) (PlannerBlankRAM.work Plan) (cap n) := by
      rw [if_pos rfl,planAt,if_neg he]
      exact (PlannerBlankRAM.make_ok (s:=Cell) Plan ((data n,i),j)).mono le_rfl (Nat.zero_le _)
    exact (branch h hBill).mono (by unfold cellWork; omega) le_rfl

theorem compile_ok (n : ℕ) :
    (run compile (LinearMiddleTraversalSetupRAM.context n)).OK (plans n) (work n) (cap n) := by
  let X := LinearMiddleTraversalSetupRAM.context n
  let C := cap n
  let T := t n+1
  have hPow : 0 < (2:ℕ)^(bits n) := Nat.two_pow_pos _
  have hT : T≤C := by unfold T C cap; omega
  have h1 : 1≤C := by omega
  have hGet : (run original X).OK (layout n) 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [original,fst,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hCache := seq hGet ((WidthRectangleCacheRAM.compile_ok n).mono le_rfl (by unfold C cap; omega))
  have hS : (run side (data n)).OK T 16 C := by
    have hLt : t n<C := by omega
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [side,originalTable,original,op,lit,fst,snd,data,LinearMiddleTraversalSetupRAM.context,
       LinearMiddleTraversalSetupRAM.base,layout,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay,hLt]
  have hRow (i : ℕ) (hi : i<T) : (run row (data n,i)).OK
      (Tape.tab T (planAt n i)) ((cellWork n+4)*T+25) C := by
    have hS' := seq (f:=(.atom .fst : Prog false Row Ready)) (x:=(data n,i)) (Bill.one_ok (data n) C) hS
    exact (tabulate _ cell (data n,i) T 18 (cellWork n) C (planAt n i) hT hS'
      (fun j hj => cell_ok n i j hi hj)).mono (by omega) le_rfl
  have hTab := tabulate side row (data n) T 16 _ C (fun i => Tape.tab T (planAt n i)) hT hS hRow
  exact (seq (pair (f:=.atom .id) (Bill.one_ok X C) hCache) hTab).mono
    (by unfold work; change _≤WidthRectangleCacheRAM.work n+100+((cellWork n+4)*T+50)*T; ring_nf; omega) le_rfl

/-- The width-only program consumed by the existing adaptive Walsh step. -/
def prepare : Prog false w AdaptivePreparedStepRAM.Preparation :=
  LinearMiddleTraversalSetupRAM.complete compile

theorem prepare_ok (n : ℕ) :
    (run prepare n).OK (LinearMiddleTraversalSetupRAM.header n,plans n,LinearMiddleTraversalSetupRAM.params n)
      (LinearMiddleTraversalSetupRAM.work n+work n+14) (max (LinearMiddleTraversalSetupRAM.cap n) (cap n)) :=
  LinearMiddleTraversalSetupRAM.complete_ok compile n (work n) (cap n) (plans n) (compile_ok n)

theorem plan_read (n i j : ℕ) (hi : i < t n+1) (hj : j < t n+1) :
    ((plans n).look i (Tape.empty _)).look j Plan.blank=planAt n i j := by
  simp only [plans,Tape.look_tab,if_pos hi,if_pos hj]

end
end AdaptiveDFT.WidthRectanglePlansRAM


