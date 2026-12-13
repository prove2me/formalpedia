-- Prove2me | Definitions.hex_9a.hex_0a.Def_DSubmissionAdaptiveNativeFreeFrameCompiledKernel
-- name    : DSubmissionAdaptiveNativeFreeFrameCompiledKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:48:43.333495+00:00
-- url     : https://prove2.me/theorems/9a0a0a93-a979-582d-a26d-85f3195b82c4
-- title:
--   D module Submission.AdaptiveNative.FreeFrameCompiledKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_68.hex_98.Def_DSubmissionAdaptiveNativeFreeFramePackedIngress

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The weighted free coefficient with physical pre-Walsh and middle words

The canonical chart is numbered in prefix-first order separately at both
endpoints. The physical short matrix supplies the nonpivot coordinates;
its frequency prefix is replaced, and the checked numeric alignment supplies
the shared address and the corresponding sign. -/
namespace AdaptiveDFT.FreeFrameCompiledKernel
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit unit label gram)
open AdaptiveProductChart (Anchors Ambient)
open LinearPhysicalChartsRAM (Layout)
open LinearPhysicalChartCorrectness (Encodes)
open LinearAuxiliaryMatrixRAM (Vec)
open ChargedFrameMasksRAM (d)
open FreeFramePackedAlign (Head Tail headIx tailIx)
open FreeFramePackedIngress (pivot width inputPrefix address)
open FreeFramePhysicalKernel (Coord native)
open FreeFrameKernel (Slice Halves Common rotatedDual stack cross)
open ChargedFrameKernel (aux column frame halfImage bundle)
open PairedWalshProduct (Active Address PackedHalf selectPaired phase left right)
noncomputable section
variable {L a : ℕ} {H K : Type*}

/-- Pull scalar coordinates back along the declared physical numbering. -/
def pull {ι κ : Type*} (e : ι ≃ κ) : Space κ ≃ₗ[Bit] Space ι where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ordering (l : Layout) (h : H ≃ Head l) (k : K ≃ Tail l) : H ⊕ K ≃ Fin l.d :=
  ((Equiv.sumCongr h k).trans finSumFinEquiv).trans (finCongr (by dsimp [Layout.d]; omega))

def flat (C : Coord H K L a) (l : Layout) (h : H ≃ Head l) (k : K ≃ Tail l) :=
  (pull (ordering l h k)).trans C

def covector (S : Anchors L a) := LinearAdaptedPivot.pairing (gram (label S))

/-- Numeric layout and mask correctness for one physical endpoint. The
canonical and numbered charts are explicitly related by the two given orders. -/
structure Geometry (C : Coord H K L a) (S : Anchors L a) where
  layout : Layout
  front : H ≃ Head layout
  back : K ≃ Tail layout
  dimension : width layout=LinearAuxiliaryNativeRAM.width L a
  encoded : Encodes layout (flat C layout front back) (label S) (covector S)
  selected : (flat C layout front back).symm (label S) (pivot layout)=1
  orthogonal : ∀ j, covector S ((flat C layout front back) (unit (headIx layout j)))=0

namespace Geometry
variable {C : Coord H K L a} {S : Anchors L a} (g : Geometry C S)
def numbered := flat C g.layout g.front g.back
def position := finCongr (show g.layout.d=d L a from congrArg Nat.succ g.dimension)
def nativeChart := (pull g.position).trans g.numbered
def short (ha : Even a) (r : Bool) (x : Vec (d L a)) : Vec (width g.layout) :=
  let M := LinearAuxiliaryChartCompilerRAM.matrix ha S g.nativeChart (g.position (pivot g.layout)) r
  fun j => M.mulVec (fun k => x k.succ) ((finCongr g.dimension) j)

theorem skip_cast {n m : ℕ} (h : n=m) (p : Fin (n+1)) (j : Fin n) :
    finCongr (congrArg Nat.succ h) (p.succAbove j)=(finCongr (congrArg Nat.succ h) p).succAbove (finCongr h j) := by
  subst m; rfl

theorem short_coordinates (ha : Even a) (r : Bool) (x : Vec (d L a)) (j : Fin (width g.layout)) :
    (LinearAdaptedPivot.read g.numbered (label S) (covector S) (pivot g.layout) g.selected (native ha S r x)).2.val
       ((pivot g.layout).succAbove j)=g.short ha r x j := by
  let p := pivot g.layout
  let e := g.position
  have hcoords (z : Ambient L a) (k : Fin g.layout.d) : g.nativeChart.symm z (e k)=g.numbered.symm z k := by
    change g.numbered.symm z (e.symm (e k))=_
    rw [Equiv.symm_apply_apply]
  have hp : g.nativeChart.symm (label S) (e p)=1 := (hcoords _ _).trans g.selected
  have h := (FreeFrameNativeCoordinates.chart_word ha S r g.nativeChart (e p) hp x).2 ((finCongr g.dimension) j)
  change g.nativeChart.symm (native ha S r x) ((e p).succAbove _) +
    g.nativeChart.symm (native ha S r x) (e p)*g.nativeChart.symm (label S) ((e p).succAbove _)=_ at h
  have hs : e (p.succAbove j)=(e p).succAbove ((finCongr g.dimension) j) := skip_cast g.dimension p j
  rw [←hs] at h
  change g.nativeChart.symm (native ha S r x) (e (p.succAbove j)) +
    g.nativeChart.symm (native ha S r x) (e p)*g.nativeChart.symm (label S) (e (p.succAbove j))=_ at h
  rw [hcoords (native ha S r x) (p.succAbove j),hcoords (native ha S r x) p,hcoords (label S) (p.succAbove j)] at h
  exact h

/-- One generated short-matrix output and the corresponding concrete numeric
alignment row, returned in the shared coordinate numbering. -/
def row (ha : Even a) (r : Bool) (x : Vec (d L a)) (k : Fin g.layout.F) : Slice H K :=
  let z := g.short ha r x
  let s := FreeFramePackedAlign.slice g.layout (inputPrefix g.layout z) (address g.layout (x 0) z k)
  ⟨s.input ∘ g.front,s.shift ∘ g.front,s.rest ∘ g.back⟩

theorem row_full (ha : Even a) (r : Bool) (x : Vec (d L a)) (k : Fin g.layout.F) :
    (g.row ha r x k).full=C.symm (native ha S r x) := by
  let X := native ha S r x
  have h := FreeFramePackedIngress.packed_full g.layout g.numbered (label S) (covector S) g.encoded
    g.selected (AdaptiveLabelFrames.label_norm ha S) g.orthogonal X (x 0) (g.short ha r x)
    (FreeFrameNativeCoordinates.native_head ha S r x) (g.short_coordinates ha r x) k
  have hc (j : H⊕K) : g.numbered.symm X (ordering g.layout g.front g.back j)=C.symm X j := by
    change C.symm X ((ordering g.layout g.front g.back).symm ((ordering g.layout g.front g.back) j))=_
    rw [Equiv.symm_apply_apply]
  funext j
  cases j with
  | inl j => exact (h.1 (g.front j)).trans (hc (.inl j))
  | inr j => exact (h.2 (g.back j)).trans (hc (.inr j))

def sides {f : ℕ} (ha : Even a) (X : Address (Active (aux L a) f)) (k : Bool → Fin f → Fin g.layout.F) :
    Halves (Fin f×H) (Fin f×K) :=
  (stack (fun i => g.row ha false (column (left X) i) (k false i)),
   stack (fun i => g.row ha true (column (right X) i) (k true i)))
end Geometry

variable [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]

/-- For every pair of endpoint labels, packed source and target words and
weight, the two physical short-matrix alignments contract to the common
full-frame kernel. Each column may use any prefix frequency in its aligned
representative; the contraction runs over all shared Walsh addresses. -/
theorem weighted {m f : ℕ} (ha : Even a) (C : Coord H K L a) (S T : Anchors L a)
    (src : Geometry C S) (dst : Geometry (rotatedDual ha C) T)
    (sk : Bool → Fin f → Fin src.layout.F) (tk : Bool → Fin f → Fin dst.layout.F)
    (weight : ℂ) (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) :
    let X := (selectPaired j x).1
    let Y := (selectPaired j y).1
    let SX := src.sides ha X sk
    let TY := dst.sides ha Y tk
    (weight/(2:ℂ)^((aux L a+1)*f) * ∑ k : Common (Fin f×H) (Fin f×K),
      (sign (phase Y)*FreeFrameKernel.dst TY k)*(sign (phase X)*FreeFrameKernel.src SX k)) *
      (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0)=weight*bundle ha S T j y x := by
  intro X Y SX TY
  apply FreeFramePhysicalKernel.weighted_of_cross
  · change cross (stack _) (stack _)=dot (halfImage _ _) (halfImage _ _)
    rw [FreeFrameKernel.stack_cross,FreeFramePhysicalKernel.dot_images]
    apply sum_congr rfl; intro i _
    exact (FreeFrameKernel.canonical_cross ha C _ _ _ _ (src.row_full ha false _ _) (dst.row_full ha true _ _)).trans
      (FreeFramePhysicalKernel.gram_dual ha S T _ _)
  · change cross (stack _) (stack _)=dot (halfImage _ _) (halfImage _ _)
    rw [FreeFrameKernel.stack_cross,FreeFramePhysicalKernel.dot_images]
    apply sum_congr rfl; intro i _
    refine (FreeFrameKernel.canonical_cross ha C _ _ _ _ (src.row_full ha true _ _) (dst.row_full ha false _ _)).trans ?_
    rw [FreeFramePhysicalKernel.gram_symm,FreeFramePhysicalKernel.gram_dual,dot_symm]

end
end AdaptiveDFT.FreeFrameCompiledKernel


