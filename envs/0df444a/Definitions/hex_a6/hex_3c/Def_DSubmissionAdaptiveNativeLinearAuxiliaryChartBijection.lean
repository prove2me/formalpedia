-- Prove2me | Definitions.hex_a6.hex_3c.Def_DSubmissionAdaptiveNativeLinearAuxiliaryChartBijection
-- name    : DSubmissionAdaptiveNativeLinearAuxiliaryChartBijection
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:42:58.483292+00:00
-- url     : https://prove2.me/theorems/a63c76f5-2043-583b-8fcf-2308ea1c1db3
-- title:
--   D module Submission.AdaptiveNative.LinearAuxiliaryChartBijection
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a7.hex_30.Def_DSubmissionAdaptiveNativeLinearAuxiliaryChartCompilerRAM
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Injectivity of the physical auxiliary charts

The opposite native frame reads the auxiliary coefficients and kills the
distinguished label. Consequently, deleting the distinguished coordinate in
the adapted frame preserves all the native auxiliary coefficients. -/
namespace AdaptiveDFT.LinearAuxiliaryChartBijection
open AdaptiveLabelFrames AdaptiveProductChart Finset
open LinearAuxiliaryMatrixRAM (Vec Mat coefficients)
open LinearAuxiliaryNativeRAM (width native)
open LinearAuxiliaryChartCompilerRAM (matrix table)
open scoped Matrix
noncomputable section
variable {L a : ℕ} (ha : Even a) (v : Anchors L a)
abbrev E := Ambient L a
abbrev N := width L a
def readNative (r : Bool) (j : Fin (N (L:=L) (a:=a))) : E (L:=L) (a:=a) →ₗ[Bit] Bit :=
  if r then (LinearAdaptedPivot.pairing (native ha v j false)).comp (LinearAdaptedPivot.gramEquiv ha).toLinearMap
  else LinearAdaptedPivot.pairing (gram (native ha v j true))
def synth (r : Bool) : Vec (width L a) →ₗ[Bit] Ambient L a :=
  ∑ j, (LinearMap.proj (R:=Bit) (φ:=fun _ : Fin (width L a) => Bit) j).smulRight (native ha v j r)
theorem synth_eval (r : Bool) (x : Vec (width L a)) : synth ha v r x = ∑ j, x j • native ha v j r := by
  simp [synth]
theorem dot_swap (x y : Ambient L a) : dot x y=dot y x := by simp [dot,mul_comm]
theorem read_at (r : Bool) (j k : Fin (width L a)) :
    readNative ha v r j (native ha v k r) = if j=k then 1 else 0 := by
  let F := AdaptiveLabelFrames.RAM.layout L a
  cases r with
  | false =>
    change dot (gram (dual ha (label v) (unit (F j.succ)))) (primal (label v) (gram (label v)) (unit (F k.succ)))=_
    rw [frame_columns]
    simp
  | true =>
    change dot (primal (label v) (gram (label v)) (unit (F j.succ))) (gram (dual ha (label v) (unit (F k.succ))))=_
    rw [dot_swap,frame_columns]
    simp [eq_comm]
theorem read_head (r : Bool) (j : Fin (width L a)) : readNative ha v r j (label v)=0 := by
  let F := AdaptiveLabelFrames.RAM.layout L a
  have h0 : F 0 = none := rfl
  have hne : F j.succ≠none := by rw [←h0,F.injective.ne_iff]; exact Fin.succ_ne_zero _
  have hv := label_frames_first ha v
  cases r with
  | false =>
    change dot (gram (dual ha (label v) (unit (F j.succ)))) (label v)=0
    conv_lhs => arg 2; rw [←hv.1]
    simp [frame_columns,hne]
  | true =>
    change dot (primal (label v) (gram (label v)) (unit (F j.succ))) (gram (label v))=0
    rw [dot_swap]
    conv_lhs => arg 1; arg 1; rw [←hv.2]
    simp [frame_columns,Ne.symm hne]
theorem recover (r : Bool) (j : Fin (width L a)) (x : Vec (width L a)) :
    readNative ha v r j (synth ha v r x) = x j := by
  rw [synth_eval,map_sum]
  simp [map_smul,read_at,smul_eq_mul,mul_ite]

def tailMap {n : ℕ} (D : Vec (n+1) ≃ₗ[Bit] Ambient L a) (z : Ambient L a) (p : Fin (n+1)) :
    Ambient L a →ₗ[Bit] Vec n :=
  let coord (j : Fin (n+1)) := (LinearMap.proj (R:=Bit) (φ:=fun _ : Fin (n+1) => Bit) j).comp D.symm.toLinearMap
  LinearMap.pi fun j => coord (p.succAbove j) + D.symm z (p.succAbove j) • coord p
theorem tail_eval {n : ℕ} (D : Vec (n+1) ≃ₗ[Bit] Ambient L a) (z x : Ambient L a) (p : Fin (n+1)) (j : Fin n) :
    tailMap D z p x j = D.symm x (p.succAbove j) + D.symm x p * D.symm z (p.succAbove j) := by
  change _ + D.symm z (p.succAbove j)*D.symm x p = _
  rw [mul_comm]
  rfl

theorem matrix_eq (D : Vec (width L a+1) ≃ₗ[Bit] Ambient L a) (p : Fin (width L a+1)) (r : Bool) :
    matrix ha v D p r = coefficients ((tailMap D (label v) p).comp (synth ha v r)) := by
  ext i j
  change _=tailMap D (label v) p (synth ha v r (unit j)) i
  rw [synth_eval]
  simp [unit,ite_smul,tail_eval,matrix,LinearAuxiliaryPivotMasksRAM.matrix]

/-- The matrix action is the adapted readout of the actual native synthesis. -/
theorem action (D : Vec (width L a+1) ≃ₗ[Bit] Ambient L a) (p : Fin (width L a+1)) (r : Bool) (x : Vec (width L a)) (i : Fin (width L a))
    (hp : D.symm (label v) p=1) :
    (matrix ha v D p r).mulVec x i =
      (LinearAdaptedPivot.read D (label v) (LinearAdaptedPivot.pairing (gram (label v))) p hp
        (∑ j, x j • native ha v j r)).2.val (p.succAbove i) := by
  rw [matrix_eq,LinearAuxiliaryMatrixRAM.matrix_action,LinearMap.comp_apply,synth_eval,tail_eval]
  rfl

theorem injective (D : Vec (width L a+1) ≃ₗ[Bit] Ambient L a) (p : Fin (width L a+1)) (hp : D.symm (label v) p=1) (r : Bool) :
    Function.Injective (matrix ha v D p r).mulVec := by
  intro x y h
  let X := synth ha v r x
  let Y := synth ha v r y
  rw [matrix_eq,LinearAuxiliaryMatrixRAM.matrix_action,LinearAuxiliaryMatrixRAM.matrix_action] at h
  have full : D.symm X+D.symm X p • D.symm (label v) = D.symm Y+D.symm Y p • D.symm (label v) := by
    funext k
    rcases Fin.eq_self_or_eq_succAbove p k with (rfl|⟨j,rfl⟩)
    · simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hp,CharTwo.add_self_eq_zero]
    · simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,LinearMap.comp_apply,tail_eval] using congrFun h j
  have phys : X+D.symm X p • label v=Y+D.symm Y p • label v := by simpa using congrArg D full
  funext i
  simpa [X,Y,read_head,recover] using congrArg (readNative ha v r i) phys

/-- Direct and transposed tables both give one distinct address per physical
input across all columns. -/
theorem table_injective (D : Vec (width L a+1) ≃ₗ[Bit] Ambient L a) (p : Fin (width L a+1)) (hp : D.symm (label v) p=1)
    (shared : Bool) (m f : ℕ) :
    AdaptiveSignedRoutingRAM.injectiveAddress (table shared m f (matrix ha v D p false) (matrix ha v D p true)) := by
  have h (r : Bool) := injective ha v D p hp r
  cases shared with
  | false => exact LinearAuxiliaryEndpointRAM.table_injective _ _ _ _ _ (h false) (h true)
  | true =>
    have ht (r : Bool) : Function.Injective (matrix ha v D p r)ᵀ.mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_transpose,←Matrix.mulVec_injective_iff_isUnit]
      exact h r
    exact LinearAuxiliaryEndpointRAM.table_injective _ _ _ _ _ (ht false) (ht true)

end
end AdaptiveDFT.LinearAuxiliaryChartBijection


