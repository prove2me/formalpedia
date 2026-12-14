-- Prove2me | Definitions.hex_ba.hex_16.Def_DSubmissionMultiscaleRectangleKernel2
-- name    : DSubmissionMultiscaleRectangleKernel2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:55:34.140727+00:00
-- url     : https://prove2.me/theorems/ba16eb35-3446-5159-845a-1f08047ec00c
-- title:
--   D module Submission.Multiscale.RectangleKernel
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_31.hex_cb.Def_DSubmissionMultiscaleFrameKernel
import Definitions.hex_46.hex_2c.Def_DSubmissionMultiscaleChart2
import Definitions.hex_7b.hex_e1.Def_DSubmissionAdaptiveNativeFreeFrameKernel
import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The crossed bundle as a sum over common addresses

Fix a rectangle chart: a set `I` of common symbols with a pivot `t ∈ I` and a
split of the symbols into transformed directions `H` and the rest `K`. Every
framed column of a source label is read in the source chart, and every framed
column of a destination label in the destination chart. By `Chart.dot_chart`
the cross pairing of the two framed addresses is unchanged, and
`FreeFrameKernel.factor` writes its sign as a sum over common addresses of a
destination term times a source term. The source term depends only on the
source label and address, and the destination term only on the destination.

This identity holds for every split. The rectangle's split is chosen so that
the source transforms only cheap directions (the blue units outside `I` and
the pivot) and the destination the others. -/

namespace Multiscale.RectangleKernel
open OAI.PowerSaving.Binary Finset
open AdaptiveDFT.PairedWalshProduct (Address left right swap phase Active PackedHalf selectPaired)
open AdaptiveDFT.FreeFrameKernel (Slice Halves Common)
noncomputable section

variable {Sym Λ : Type} [Fintype Sym] [DecidableEq Sym] {a f m : ℕ}

/-- A rectangle chart: a dot-dual pair of coordinate maps and a split of the
symbols into source-transformed directions `H` and the rest `K`. -/
structure RChart (Sym : Type) [Fintype Sym] where
  src : Space Sym → Space Sym
  dst : Space Sym → Space Sym
  dual : ∀ α β, dot (src α) (dst β) = dot α β
  inH : Sym → Prop
  [dec : DecidablePred inH]

attribute [instance] RChart.dec

/-- The pivot chart of a nonempty common set `I` with pivot `t ∈ I`. -/
def RChart.pivot (I : Finset Sym) (t : Sym) (ht : t ∈ I) (inH : Sym → Prop) [DecidablePred inH] :
    RChart Sym where
  src := Chart.src I t
  dst := Chart.dst I t
  dual := Chart.dot_chart I t ht
  inH := inH

omit [DecidableEq Sym] in
/-- The identity chart, used when there are no common symbols. -/
def RChart.plain (inH : Sym → Prop) [DecidablePred inH] : RChart Sym where
  src := id
  dst := id
  dual _ _ := rfl
  inH := inH

variable (Φ : FrameKernel.Frames Sym Λ a) (C : RChart Sym)

abbrev HS (C : RChart Sym) := {s : Sym // C.inH s}
abbrev KS (C : RChart Sym) := {s : Sym // ¬ C.inH s}

/-- Source chart coordinates of a framed half-column stack. -/
def srcCoords (z : Space (Fin f × Sym)) : Space (Fin f × Sym) :=
  fun k => C.src (fun s => z (k.1, s)) k.2

/-- Destination chart coordinates of a framed half-column stack. -/
def dstCoords (z : Space (Fin f × Sym)) : Space (Fin f × Sym) :=
  fun k => C.dst (fun s => z (k.1, s)) k.2

/-- A source half: transformed coordinates on `H`, fixed coordinates on `K`. -/
def srcSlice (z : Space (Fin f × Sym)) : Slice (Fin f × HS C) (Fin f × KS C) where
  input k := srcCoords C z (k.1, k.2.1)
  shift := 0
  rest k := srcCoords C z (k.1, k.2.1)

/-- A destination half: transformed coordinates on `K`, fixed coordinates on `H`. -/
def dstSlice (z : Space (Fin f × Sym)) : Slice (Fin f × KS C) (Fin f × HS C) where
  input k := dstCoords C z (k.1, k.2.1)
  shift := 0
  rest k := dstCoords C z (k.1, k.2.1)

/-- Source halves of a source label at an active address. -/
def srcHalves (v : Λ) (x : Address (Active a f)) :
    Halves (Fin f × HS C) (Fin f × KS C) :=
  (srcSlice C (left (Φ.frame v x)), srcSlice C (right (Φ.frame v x)))

/-- Destination halves of a destination label at an active address. -/
def dstHalves (w : Λ) (y : Address (Active a f)) :
    Halves (Fin f × KS C) (Fin f × HS C) :=
  (dstSlice C (left (Φ.frame w y)), dstSlice C (right (Φ.frame w y)))

omit [DecidableEq Sym] in
theorem dot_split (u z : Space (Fin f × Sym)) (P : Sym → Prop) [DecidablePred P] :
    dot u z = dot (fun k : Fin f × {s // P s} => u (k.1, k.2.1)) (fun k => z (k.1, k.2.1)) +
      dot (fun k : Fin f × {s // ¬ P s} => u (k.1, k.2.1)) (fun k => z (k.1, k.2.1)) := by
  unfold dot
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl; intro c _
  exact (Fintype.sum_subtype_add_sum_subtype P (fun s => u (c, s) * z (c, s))).symm

omit [DecidableEq Sym] in
/-- The cross pairing of a source and a destination stack equals the slice cross term. -/
theorem cross_eq (α β : Space (Fin f × Sym)) :
    AdaptiveDFT.FreeFrameKernel.cross (srcSlice C α) (dstSlice C β) = dot α β := by
  unfold AdaptiveDFT.FreeFrameKernel.cross srcSlice dstSlice
  simp only [add_zero]
  have h := dot_split (srcCoords C α) (dstCoords C β) C.inH
  have hc : dot (srcCoords C α) (dstCoords C β) = dot α β := by
    rw [FrameKernel.Frames.columns_dot, FrameKernel.Frames.columns_dot α β]
    apply sum_congr rfl; intro c _
    exact C.dual (fun s => α (c, s)) (fun s => β (c, s))
  rw [← hc, h]

/-- The crossed bundle factors through the common addresses. -/
theorem bundle_factor (v w : Λ) (j : Fin m) (y x : Address (PackedHalf m a f)) :
    let Y := (selectPaired j y).1
    let X := (selectPaired j x).1
    Φ.bundle v w j y x =
      sign (phase Y) * sign (phase X) / (2 : ℂ) ^ ((a + 1) * f) *
        (if (selectPaired j y).2 = (selectPaired j x).2 then 1 else 0) *
        ∑ k : Common (Fin f × HS C) (Fin f × KS C),
          AdaptiveDFT.FreeFrameKernel.dst (dstHalves Φ C w Y) k *
            AdaptiveDFT.FreeFrameKernel.src (srcHalves Φ C v X) k := by
  intro Y X
  rw [Φ.crossed_entry, AdaptiveDFT.FreeFrameKernel.factor]
  simp only [srcHalves, dstHalves, cross_eq C]
  have he : dot (left (Φ.frame w Y) + left (Φ.frame v X)) (right (Φ.frame w Y) + right (Φ.frame v X)) =
      phase Y + phase X + (dot (left (Φ.frame v X)) (right (Φ.frame w Y)) +
        dot (right (Φ.frame v X)) (left (Φ.frame w Y))) := by
    rw [← Φ.frame_phase w Y, ← Φ.frame_phase v X]
    simp only [phase, dot_add_left, dot_add_right]
    rw [dot_symm (left (Φ.frame w Y)) (right (Φ.frame v X))]
    ac_rfl
  change sign (dot (left (Φ.frame w Y) + left (Φ.frame v X)) (right (Φ.frame w Y) + right (Φ.frame v X))) / _ * _ = _
  rw [he, sign_add, sign_add, sign_add]
  ring

end
end Multiscale.RectangleKernel


