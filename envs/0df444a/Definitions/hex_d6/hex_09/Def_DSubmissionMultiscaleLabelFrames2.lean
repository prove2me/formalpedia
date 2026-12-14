-- Prove2me | Definitions.hex_d6.hex_09.Def_DSubmissionMultiscaleLabelFrames2
-- name    : DSubmissionMultiscaleLabelFrames2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:53:31.572233+00:00
-- url     : https://prove2.me/theorems/d6098a06-46b3-5191-900a-89fbf4fd7116
-- title:
--   D module Submission.Multiscale.LabelFrames
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2
import Definitions.hex_31.hex_cb.Def_DSubmissionMultiscaleFrameKernel

set_option autoImplicit false

/-! # The multiscale label frames as a generic frame family

The aux slots of a shape are numbered by any equivalence with `Fin a`; then
the primal and dual frames of every label are dot-dual linear maps from one
active column into the indicator space, as required by `FrameKernel`. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
variable (S : Shape)

/-- Slot numbering of one active column. -/
def actEquiv {a : ℕ} (e : S.Aux ≃ Fin a) : (Unit ⊕ Fin a) ≃ S.Act :=
  Equiv.sumCongr (Equiv.refl Unit) e.symm

/-- A frame as a linear map on numbered columns. -/
def frameMap {a : ℕ} (e : S.Aux ≃ Fin a) (slots : S.Label → S.Act → Space S.Sym) (v : S.Label) :
    Space (Unit ⊕ Fin a) →ₗ[F] Space S.Sym where
  toFun x := ∑ b, x ((S.actEquiv e).symm b) • slots v b
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [smul_sum, mul_smul]

theorem frameMap_apply {a : ℕ} (e : S.Aux ≃ Fin a) (slots : S.Label → S.Act → Space S.Sym)
    (v : S.Label) (x : Space (Unit ⊕ Fin a)) :
    S.frameMap e slots v x = ∑ b, x ((S.actEquiv e).symm b) • slots v b := rfl

/-- The multiscale frames form a generic dual frame family. -/
def frames (hL : Odd S.L) {a : ℕ} (e : S.Aux ≃ Fin a) : FrameKernel.Frames S.Sym S.Label a where
  primal := S.frameMap e S.primalSlot
  dual := S.frameMap e S.dualSlot
  pairing v x y := by
    rw [S.frameMap_apply, S.frameMap_apply]
    let x' : Space S.Act := fun b => x ((S.actEquiv e).symm b)
    let y' : Space S.Act := fun b => y ((S.actEquiv e).symm b)
    have h := S.frame_dual hL v x' y'
    unfold primal dual at h
    change dot (∑ b, x' b • S.primalSlot v b) (∑ b, y' b • S.dualSlot v b) = _
    rw [h]
    unfold dot
    exact Fintype.sum_equiv (S.actEquiv e).symm _ _ (fun _ => rfl)

end Multiscale.Shape


