-- Prove2me | Definitions.hex_07.hex_c8.Def_DSubmissionAdaptiveNativeFreeFramePhysicalKernel
-- name    : DSubmissionAdaptiveNativeFreeFramePhysicalKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:45:38.830975+00:00
-- url     : https://prove2.me/theorems/07c84531-d13a-57b4-9564-1bb5d583d29c
-- title:
--   D module Submission.AdaptiveNative.FreeFramePhysicalKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e9.hex_38.Def_DSubmissionAdaptiveNativeFreeFramePackedAlign

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The weighted free kernel equals the charged kernel for each physical pair

The shared star chart and its rotated Gram dual split the primal and dual
native images of each packed column. The free source and target Walsh sums
therefore produce the same normalized cross-label entry as the charged full
Walsh transform, with arbitrary edge weight. -/
namespace AdaptiveDFT.FreeFramePhysicalKernel
open OAI.PowerSaving.Binary Matrix Finset
open AdaptiveLabelFrames (Bit gram ungram label)
open AdaptiveProductChart (Anchors Ambient)
open ChargedFrameMasksRAM (matrix d)
open ChargedFrameKernel (aux column halfImage frame bundle)
open LinearAuxiliaryMatrixRAM (Vec Mat)
open FreeFrameKernel (Slice Halves Common stack adapted rotatedDual cross)
open PairedWalshProduct (Active Address PackedHalf selectPaired left right phase swap)
noncomputable section
variable {L a : ℕ}
def unpack (z : Vec (d L a)) : Ambient L a := z ∘ (AdaptiveLabelFrames.RAM.layout L a).symm
theorem unpack_dot (x y : Vec (d L a)) : AdaptiveLabelFrames.dot (unpack x) (unpack y)=dot x y := by
  unfold AdaptiveLabelFrames.dot dot
  rw [←(AdaptiveLabelFrames.RAM.layout L a).sum_comp]
  simp [unpack]

/-- Recover the physical vector represented by a primal bit word or a
Gram-dual covector word in the charged full-frame implementation. -/
def native (ha : Even a) (S : Anchors L a) (r : Bool) (x : Vec (d L a)) : Ambient L a :=
  let z := unpack ((matrix ha S r).mulVec x)
  if r then ungram z else z

theorem gram_symm (x y : Ambient L a) : AdaptiveLabelFrames.dot (gram x) y=AdaptiveLabelFrames.dot (gram y) x := by
  have he (u v : Fin a → Bit) :
      (∑ j, AdaptiveLabelFrames.blockImage u j*v j)=(∑ j, AdaptiveLabelFrames.blockImage v j*u j) := by
    simp only [AdaptiveLabelFrames.blockImage,add_mul,sum_add_distrib,←mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => mul_comm _ _
    · exact mul_comm _ _
  simp only [AdaptiveLabelFrames.dot,Fintype.sum_option,Fintype.sum_prod_type,AdaptiveLabelFrames.gram]
  have hs : (∑ i : Fin L, ∑ j : Fin a, AdaptiveLabelFrames.blockImage (fun j => x (some (some (i,j)))) j*y (some (some (i,j))))=
    ∑ i : Fin L, ∑ j : Fin a, AdaptiveLabelFrames.blockImage (fun j => y (some (some (i,j)))) j*x (some (some (i,j))) :=
    sum_congr rfl fun i _ => he _ _
  rw [hs]
  ring

/-- A primal physical word pairs with the covector word produced by the dual frame. -/
theorem gram_dual (ha : Even a) (S T : Anchors L a) (x y : Vec (d L a)) :
    AdaptiveLabelFrames.dot (gram (native ha T true y)) (native ha S false x)=
      dot ((matrix ha T true).mulVec y) ((matrix ha S false).mulVec x) := by
  change AdaptiveLabelFrames.dot (gram (ungram _)) (unpack _)=_
  rw [AdaptiveLabelFrames.gram_ungram ha,unpack_dot]

/-- The full packed frame dot product is the sum of the one-column dot products. -/
theorem dot_images {f : ℕ} (M N : Mat (d L a)) (x y : Space (Active (aux L a) f)) :
    dot (halfImage M x) (halfImage N y)=∑ c, dot (M.mulVec (column x c)) (N.mulVec (column y c)) := by
  rw [ChargedFrameKernel.columns_dot]
  apply sum_congr rfl; intro c _
  have h (P : Mat (d L a)) (u : Space (Active (aux L a) f)) : column (halfImage P u) c=P.mulVec (column u c) := by
    funext i
    apply congrArg (P.mulVec (column u c))
    exact Equiv.apply_symm_apply _ i
  rw [h,h]

variable {H K : Type*} [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K]
abbrev Coord (H K : Type*) (L a : ℕ) := Space (H⊕K) ≃ₗ[Bit] Ambient L a
def covector (v : Anchors L a) := LinearAdaptedPivot.pairing (gram (label v))

/-- The geometry supplied by the checked pivot choice. The first field
selects a surviving outside coordinate and the prefix columns are orthogonal
to the endpoint. -/
structure Endpoint (C : Coord H K L a) (S : Anchors L a) where
  pivot : K
  selected : C.symm (label S) (.inr pivot)=1
  orthogonal : ∀ i : H, AdaptiveLabelFrames.dot (gram (label S)) (C (AdaptiveLabelFrames.unit (.inl i)))=0

def parts {f : ℕ} (ha : Even a) (C : Coord H K L a) (S : Anchors L a) (e : Endpoint C S)
    (r : Bool) (x : Space (Active (aux L a) f)) (i : Fin f) : Slice H K :=
  adapted C (label S) (covector S) e.pivot e.selected (native ha S r (column x i))
def pairParts {f : ℕ} (ha : Even a) (C : Coord H K L a) (S : Anchors L a) (e : Endpoint C S) (x : Address (Active (aux L a) f)) :
    Halves (Fin f×H) (Fin f×K) :=
  (stack (parts ha C S e false (left x)),stack (parts ha C S e true (right x)))

omit [Fintype K] in
theorem read_full {f : ℕ} (ha : Even a) (C : Coord H K L a) (S : Anchors L a) (e : Endpoint C S)
    (r : Bool) (x : Space (Active (aux L a) f)) (i : Fin f) :
    (parts ha C S e r x i).full=C.symm (native ha S r (column x i)) :=
  FreeFrameKernel.adapted_full C _ _ _ e.selected (AdaptiveLabelFrames.label_norm ha S) e.orthogonal _

theorem cross_images {f : ℕ} (ha : Even a) (C : Coord H K L a) (S T : Anchors L a)
    (src : Endpoint C S) (dst : Endpoint (rotatedDual ha C) T) (X Y : Address (Active (aux L a) f)) :
    let SX := pairParts ha C S src X
    let TY := pairParts ha (rotatedDual ha C) T dst Y
    cross SX.1 TY.2=dot (right (frame ha T Y)) (left (frame ha S X)) ∧
      cross SX.2 TY.1=dot (left (frame ha T Y)) (right (frame ha S X)) := by
  intro SX TY
  constructor
  · change cross (stack _) (stack _)=dot (halfImage _ _) (halfImage _ _)
    rw [FreeFrameKernel.stack_cross,dot_images]
    apply sum_congr rfl; intro i _
    exact (FreeFrameKernel.canonical_cross ha C _ _ _ _ (read_full ha C S src false (left X) i)
      (read_full ha (rotatedDual ha C) T dst true (right Y) i)).trans (gram_dual ha S T _ _)
  · change cross (stack _) (stack _)=dot (halfImage _ _) (halfImage _ _)
    rw [FreeFrameKernel.stack_cross,dot_images]
    apply sum_congr rfl; intro i _
    refine (FreeFrameKernel.canonical_cross ha C _ _ _ _ (read_full ha C S src true (right X) i)
      (read_full ha (rotatedDual ha C) T dst false (left Y) i)).trans ?_
    rw [gram_symm,gram_dual,dot_symm]

/-- Once both physical cross products are identified, the common-address
Walsh contraction has the same coefficient as the charged bundle. -/
theorem weighted_of_cross {m f : ℕ} (ha : Even a) (S T : Anchors L a) (weight : ℂ)
    (j : Fin m) (y x : Address (PackedHalf m (aux L a) f))
    (SX : Halves H K) (TY : Halves K H)
    (hp : cross SX.1 TY.2=dot (right (frame ha T (selectPaired j y).1)) (left (frame ha S (selectPaired j x).1)))
    (hd : cross SX.2 TY.1=dot (left (frame ha T (selectPaired j y).1)) (right (frame ha S (selectPaired j x).1))) :
    let X := (selectPaired j x).1
    let Y := (selectPaired j y).1
    (weight/(2:ℂ)^((aux L a+1)*f) * ∑ k : Common H K,
       (sign (phase Y)*FreeFrameKernel.dst TY k)*(sign (phase X)*FreeFrameKernel.src SX k)) *
      (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) = weight*bundle ha S T j y x := by
  intro X Y
  rw [FreeFrameKernel.weighted,hp,hd]
  let X' := frame ha S X
  let Y' := frame ha T Y
  have hh : dot (swap Y') X'=dot (right Y') (left X')+dot (left Y') (right X') := by
    unfold dot; exact Fintype.sum_sum_type ..
  have hw : wal _ (swap Y') X'=sign (dot (right Y') (left X')+dot (left Y') (right X')) := (wal_apply ..).trans (congrArg sign hh)
  change _=weight*((sign (phase Y)*wal _ (swap Y') X'*sign (phase X))/(2:ℂ)^((aux L a+1)*f)*_)
  rw [hw]
  simp only [sign_add]
  ring

/-- Exact weighted coefficient of the two free partial Walsh transforms
and the intervening signed alignment, with the physical spectator mask.
This holds for every packed column count and every source and target label. -/
theorem weighted_bundle {m f : ℕ} (ha : Even a) (C : Coord H K L a) (S T : Anchors L a)
    (src : Endpoint C S) (dst : Endpoint (rotatedDual ha C) T) (weight : ℂ)
    (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) :
    let X := (selectPaired j x).1
    let Y := (selectPaired j y).1
    let SX := pairParts ha C S src X
    let TY := pairParts ha (rotatedDual ha C) T dst Y
    (weight/(2:ℂ)^((aux L a+1)*f) * ∑ k : Common (Fin f×H) (Fin f×K),
       (sign (phase Y)*FreeFrameKernel.dst TY k)*(sign (phase X)*FreeFrameKernel.src SX k)) *
      (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) = weight*bundle ha S T j y x := by
  intro X Y SX TY
  have he := cross_images ha C S T src dst X Y
  exact weighted_of_cross ha S T weight j y x SX TY he.1 he.2

end
end AdaptiveDFT.FreeFramePhysicalKernel


