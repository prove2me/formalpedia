-- Prove2me | Definitions.hex_31.hex_cb.Def_DSubmissionMultiscaleFrameKernel
-- name    : DSubmissionMultiscaleFrameKernel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T06:28:00.131686+00:00
-- url     : https://prove2.me/theorems/31cb129b-aff3-54fb-bae7-60d8a61e0b28
-- title:
--   D module Submission.Multiscale.FrameKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The crossed Walsh entry for an arbitrary family of dual label frames

This generalizes `ChargedFrameKernel` (which used the explicit Gram-space
frames) to any label type whose frames are a pair of dot-dual linear maps
from one active column `Unit ⊕ Fin a` into an ambient space `Space Sym`
with `card Sym = a + 1`. The source chirp, the Walsh entry between the
swapped destination frame and the source frame, and the destination chirp
combine into the crossed sign of the two framed addresses. On a diagonal
label it is the real packed query entry. The paired-query geometry is
OpenAI's finite-Fourier construction. -/

namespace Multiscale.FrameKernel
open OAI.PowerSaving.Binary Finset
open AdaptiveDFT.PairedWalshProduct (Address left right swap phase Active PackedHalf selectPaired)
noncomputable section

variable {Sym Λ : Type} [Fintype Sym] [DecidableEq Sym] {a : ℕ}

/-- A family of label frames: primal and dual images of one active column. -/
structure Frames (Sym Λ : Type) [Fintype Sym] (a : ℕ) where
  primal : Λ → Space (Unit ⊕ Fin a) →ₗ[F] Space Sym
  dual : Λ → Space (Unit ⊕ Fin a) →ₗ[F] Space Sym
  pairing : ∀ v x y, dot (primal v x) (dual v y) = dot x y

namespace Frames
variable (Φ : Frames Sym Λ a) {f : ℕ}

def column (x : Space (Active a f)) (c : Fin f) : Space (Unit ⊕ Fin a) := fun i => x (c, i)

/-- Apply a column map in every packed column. -/
def halfImage (M : Space (Unit ⊕ Fin a) →ₗ[F] Space Sym) (x : Space (Active a f)) :
    Space (Fin f × Sym) := fun k => M (column x k.1) k.2

/-- The framed address: primal on the left half, dual on the right half. -/
def frame (v : Λ) (x : Address (Active a f)) : Address (Fin f × Sym) :=
  Sum.elim (halfImage (Φ.primal v) (left x)) (halfImage (Φ.dual v) (right x))

omit [DecidableEq Sym] in
theorem columns_dot {ι : Type} [Fintype ι] (x y : Space (Fin f × ι)) :
    dot x y = ∑ c, dot (fun i => x (c, i)) (fun i => y (c, i)) := by
  unfold dot; rw [Fintype.sum_prod_type]

omit [DecidableEq Sym] in
theorem half_dot (v : Λ) (x y : Space (Active a f)) :
    dot (halfImage (Φ.primal v) x) (halfImage (Φ.dual v) y) = dot x y := by
  rw [columns_dot, columns_dot x y]
  apply sum_congr rfl; intro c _
  exact Φ.pairing v (column x c) (column y c)

omit [DecidableEq Sym] in
theorem frame_phase (v : Λ) (x : Address (Active a f)) : phase (Φ.frame v x) = phase x :=
  Φ.half_dot v (left x) (right x)

theorem phases_wal {ι : Type} [Fintype ι] [DecidableEq ι] (y x : Address ι) :
    sign (phase y) * wal (ι ⊕ ι) (swap y) x * sign (phase x) =
      sign (dot (left y + left x) (right y + right x)) := by
  rw [wal_apply, ← sign_add, ← sign_add]
  apply congrArg sign
  have hh : dot (swap y) x = dot (right y) (left x) + dot (left y) (right x) := by
    unfold dot; exact Fintype.sum_sum_type ..
  rw [hh, dot_symm (right y) (left x)]
  simp only [phase, dot_add_left, dot_add_right]
  ac_rfl

variable {m : ℕ}

/-- Source chirp, Walsh entry between the framed addresses, destination
chirp, normalization and the spectator equality test. -/
def bundle (S T : Λ) (j : Fin m) (y x : Address (PackedHalf m a f)) : ℂ :=
  let Y := (selectPaired j y).1
  let X := (selectPaired j x).1
  (sign (phase Y) * wal _ (swap (Φ.frame T Y)) (Φ.frame S X) * sign (phase X)) /
      (2 : ℂ) ^ ((a + 1) * f) *
    (if (selectPaired j y).2 = (selectPaired j x).2 then 1 else 0)

/-- The common crossed formula for an arbitrary ordered label pair. -/
theorem crossed_entry (S T : Λ) (j : Fin m) (y x : Address (PackedHalf m a f)) :
    let Y := Φ.frame T (selectPaired j y).1
    let X := Φ.frame S (selectPaired j x).1
    Φ.bundle S T j y x = sign (dot (left Y + left X) (right Y + right X)) / (2 : ℂ) ^ ((a + 1) * f) *
      (if (selectPaired j y).2 = (selectPaired j x).2 then 1 else 0) := by
  intro Y X
  dsimp only [bundle]
  rw [← Φ.frame_phase T (selectPaired j y).1, ← Φ.frame_phase S (selectPaired j x).1, phases_wal]

/-- On the diagonal the bundle is the real packed query entry. -/
theorem diagonal (S : Λ) (j : Fin m) (y x : Address (PackedHalf m a f)) :
    Φ.bundle S S j y x =
      AdaptiveDFT.PairedWalshProduct.query (AdaptiveDFT.PairedWalshProduct.queryTest j) y x := by
  rw [crossed_entry, AdaptiveDFT.PairedWalshProduct.real_query_kernel]
  simp only [dot_add_left, dot_add_right]
  change sign ((dot (halfImage _ _) (halfImage _ _) + dot (halfImage _ _) (halfImage _ _)) +
    (dot (halfImage _ _) (halfImage _ _) + dot (halfImage _ _) (halfImage _ _))) / _ * _ = _
  simp only [half_dot]

/-- At the scheduler's packed address a row is multiplied by the diagonal bundle. -/
theorem physical_row {t : ℕ} (S : Λ) (hm : 2 * t = m + 1) (j : Fin m)
    (r : AdaptiveDFT.PackedMiddleSemantics.Row (2 ^ (2 * (m + a) * f)))
    (y : Address (PackedHalf m a f)) :
    (AdaptiveDFT.PackedWalshGauge.physicalQuery a f hm (j.castSucc.cast hm.symm) • r)
        (AdaptiveDFT.PackedWalshGauge.address m a f y) =
      ∑ x, Φ.bundle S S j y x * r (AdaptiveDFT.PackedWalshGauge.address m a f x) := by
  rw [AdaptiveDFT.PackedWalshGauge.physical_real]
  apply sum_congr rfl; intro x _
  rw [diagonal, AdaptiveDFT.PairedWalshProduct.real_query_kernel]

/-- The label identity turns the masked crossed kernel into the labelwise query:
if the coefficients `c v w` form the identity matrix, then summing the
crossed bundles against them gives the diagonal query on every label. -/
theorem masked_identity [Fintype Λ] [DecidableEq Λ] (c : Λ → Λ → ℂ)
    (hc : ∀ v w, c v w = if v = w then 1 else 0) (w : Λ) (j : Fin m)
    (X : Λ → Address (PackedHalf m a f) → ℂ) (y : Address (PackedHalf m a f)) :
    ∑ v, ∑ x, c v w * Φ.bundle v w j y x * X v x =
      ∑ x, AdaptiveDFT.PairedWalshProduct.query (AdaptiveDFT.PairedWalshProduct.queryTest j) y x *
        X w x := by
  simp_rw [hc]
  rw [sum_eq_single w]
  · simp only [if_true, one_mul]
    apply sum_congr rfl; intro x _; rw [diagonal]
  · intro v _ hv; simp [hv]
  · simp

end Frames
end
end Multiscale.FrameKernel


