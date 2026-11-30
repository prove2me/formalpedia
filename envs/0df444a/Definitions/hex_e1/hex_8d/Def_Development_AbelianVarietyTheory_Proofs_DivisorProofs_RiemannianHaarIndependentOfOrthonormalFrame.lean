-- Prove2me | Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T11:14:41.987901+00:00
-- url     : https://prove2.me/theorems/e18dad79-b3e5-5f41-b895-ac00627f6790
-- title:
--   Riemannian Haar Independent Of Orthonormal Frame
-- statement:
--   Definitions and structural lemmas for Riemannian Haar Independent Of Orthonormal Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RiemannianHaarIndependentOfOrthonormalFrame.lean

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
abbrev cj {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ := A.map (starRingEnd ℂ)
def IsSkew {r : ℕ} (D Y : Matrix (Fin r) (Fin r) ℂ) : Prop := Yᵀ * D + D * cj Y = 0
abbrev sgnMat (r p : ℕ) : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)
abbrev WW (ι : Type) [Fintype ι] (r : ℕ) : Type := EuclideanSpace ℂ (ι × Fin r × Fin r)
def blk {ι : Type} [Fintype ι] {r : ℕ} (Y : WW ι r) (t : ι) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a b => Y (t, a, b)
def cjW {ι : Type} [Fintype ι] {r : ℕ} (k l : ι → Matrix (Fin r) (Fin r) ℂ) : WW ι r →ₗ[ℝ] WW ι r where
  toFun Y := WithLp.toLp 2 fun i => (k i.1 * blk Y i.1 * l i.1) i.2.1 i.2.2
  map_add' Y Z := by
    ext i
    have : blk (Y + Z) i.1 = blk Y i.1 + blk Z i.1 := by ext a b; simp [blk]
    simp [this, Matrix.mul_add, Matrix.add_mul]
  map_smul' c Y := by
    ext i
    have : blk (c • Y) i.1 = (c : ℂ) • blk Y i.1 := by ext a b; simp [blk]
    simp [this]
end GlobalTheory.FrameIndep


