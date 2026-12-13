-- Prove2me | Definitions.hex_4f.hex_b3.Def_DSubmissionAdaptiveNativeChargedFrameKernel
-- name    : DSubmissionAdaptiveNativeChargedFrameKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:42:43.252272+00:00
-- url     : https://prove2.me/theorems/4fb30f2c-5352-5344-994a-23c91fe14817
-- title:
--   D module Submission.AdaptiveNative.ChargedFrameKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_26.hex_41.Def_DSubmissionAdaptiveNativeChargedFrameChartRAM
import Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The charged physical frame kernel

Each input and output chirp is the original native pairing. The intervening
Walsh entry pairs the swapped destination frame images with the source frame
images. Expanding the exponent gives the same crossed-label kernel for every
rectangle, and the prescribed physical query on the diagonal. -/
namespace AdaptiveDFT.ChargedFrameKernel
open OAI.PowerSaving.Binary Matrix Finset
open AdaptiveProductChart (Anchors)
open ChargedFrameMasksRAM (d matrix)
open LinearAuxiliaryMatrixRAM (Mat Vec)
open PairedWalshProduct (Address left right swap phase Active PackedHalf selectPaired)
noncomputable section

theorem preserves_dot {L a : ℕ} (ha : Even a) (v : Anchors L a) (x y : Vec (d L a)) :
    dot ((matrix ha v false).mulVec x) ((matrix ha v true).mulVec y)=dot x y := by
  rw [dot_symm, dot_symm x y]
  change (matrix ha v true *ᵥ y) ⬝ᵥ (matrix ha v false *ᵥ x)=y ⬝ᵥ x
  rw [dotProduct_mulVec,←vecMul_transpose,vecMul_vecMul,ChargedFrameChartRAM.dual_primal,vecMul_one]

def slot (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun x := match x with | .inl _ => 0 | .inr j => j.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv x := by rcases x with ⟨⟩|j <;> rfl
  right_inv x := by induction x using Fin.cases <;> rfl

abbrev aux (L a : ℕ) := L*a+1
def column {L a f : ℕ} (x : Space (Active (aux L a) f)) (c : Fin f) : Vec (d L a) :=
  fun j => x (c,(slot (aux L a)).symm j)
def halfImage {L a f : ℕ} (M : Mat (d L a)) (x : Space (Active (aux L a) f)) : Space (Active (aux L a) f) :=
  fun k => M.mulVec (column x k.1) (slot _ k.2)
def frame {L a f : ℕ} (ha : Even a) (v : Anchors L a) (x : Address (Active (aux L a) f)) : Address (Active (aux L a) f) :=
  Sum.elim (halfImage (matrix ha v false) (left x)) (halfImage (matrix ha v true) (right x))

theorem columns_dot {L a f : ℕ} (x y : Space (Active (aux L a) f)) :
    dot x y=∑ c, dot (column x c) (column y c) := by
  unfold dot
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro c _
  simpa only [column,Equiv.symm_apply_apply] using (slot (aux L a)).sum_comp (fun j => column x c j*column y c j)

theorem half_dot {L a f : ℕ} (ha : Even a) (v : Anchors L a) (x y : Space (Active (aux L a) f)) :
    dot (halfImage (matrix ha v false) x) (halfImage (matrix ha v true) y)=dot x y := by
  rw [columns_dot,columns_dot x y]
  apply sum_congr rfl; intro c _
  have h (M : Mat (d L a)) (u : Space (Active (aux L a) f)) : column (halfImage M u) c=M.mulVec (column u c) := by
    funext i
    change M.mulVec (column u c) (slot (aux L a) ((slot (aux L a)).symm i))=_
    rw [Equiv.apply_symm_apply]
  rw [h,h,preserves_dot]

theorem frame_phase {L a f : ℕ} (ha : Even a) (v : Anchors L a) (x : Address (Active (aux L a) f)) :
    phase (frame ha v x)=phase x := half_dot ha v (left x) (right x)

theorem phases_wal {ι : Type*} [Fintype ι] [DecidableEq ι] (y x : Address ι) :
    sign (phase y)*wal (ι⊕ι) (swap y) x*sign (phase x)=sign (dot (left y+left x) (right y+right x)) := by
  rw [wal_apply,←sign_add,←sign_add]
  apply congrArg sign
  have hh : dot (swap y) x=dot (right y) (left x)+dot (left y) (right x) := by
    unfold dot; exact Fintype.sum_sum_type ..
  rw [hh,dot_symm (right y) (left x)]
  simp only [phase,dot_add_left,dot_add_right]
  ac_rfl

/-- This entry uses the source chirp, an actual Walsh entry on all selected
coordinates, the destination chirp and the physical spectator equality test. -/
def bundle {L a m f : ℕ} (ha : Even a) (S T : Anchors L a) (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) : ℂ :=
  let Y := (selectPaired j y).1
  let X := (selectPaired j x).1
  (sign (phase Y)*wal _ (swap (frame ha T Y)) (frame ha S X)*sign (phase X))/(2:ℂ)^((aux L a+1)*f) *
    (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0)

/-- This common formula applies to unequal labels as well, so their
charged and free coefficients can cancel at a fixed pair of addresses. -/
theorem crossed_entry {L a m f : ℕ} (ha : Even a) (S T : Anchors L a) (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) :
    let Y := frame ha T (selectPaired j y).1
    let X := frame ha S (selectPaired j x).1
    bundle ha S T j y x=sign (dot (left Y+left X) (right Y+right X))/(2:ℂ)^((aux L a+1)*f) *
      (if (selectPaired j y).2=(selectPaired j x).2 then 1 else 0) := by
  intro Y X
  dsimp only [bundle]
  rw [←frame_phase ha T (selectPaired j y).1,←frame_phase ha S (selectPaired j x).1,phases_wal]

/-- For a diagonal label, its paired matrices preserve every active dot
product. The resulting normalized bundle is precisely the real query entry. -/
theorem diagonal {L a m f : ℕ} (ha : Even a) (S : Anchors L a) (j : Fin m) (y x : Address (PackedHalf m (aux L a) f)) :
    bundle ha S S j y x=PairedWalshProduct.query (PairedWalshProduct.queryTest j) y x := by
  rw [crossed_entry,PairedWalshProduct.real_query_kernel]
  simp only [dot_add_left,dot_add_right]
  change sign ((dot (halfImage _ _) (halfImage _ _)+dot (halfImage _ _) (halfImage _ _))+
    (dot (halfImage _ _) (halfImage _ _)+dot (halfImage _ _) (halfImage _ _))) / _ * _=_
  simp only [half_dot]

/-- At the scheduler's exact packed address an arbitrary complex row is
therefore multiplied by the physically framed charged diagonal entries. -/
theorem physical_row {L a t m f : ℕ} (ha : Even a) (S : Anchors L a) (hm : 2*t=m+1) (j : Fin m)
    (r : PackedMiddleSemantics.Row (2^(2*(m+aux L a)*f))) (y : Address (PackedHalf m (aux L a) f)) :
    (PackedWalshGauge.physicalQuery (aux L a) f hm (j.castSucc.cast hm.symm) • r) (PackedWalshGauge.address m (aux L a) f y)=
      ∑ x, bundle ha S S j y x * r (PackedWalshGauge.address m (aux L a) f x) := by
  rw [PackedWalshGauge.physical_real]
  apply sum_congr rfl; intro x _
  rw [diagonal,PairedWalshProduct.real_query_kernel]

end
end AdaptiveDFT.ChargedFrameKernel


