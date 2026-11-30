-- Prove2me | solution 1 for GlobalTheory.FlagFrame.mContDiffAt_orthLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:46.184632+00:00
-- url     : https://prove2.me/submissions/1c42682a-8f29-49a7-9e35-2c997bb256d3

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {m l : Type} [Fintype m] [DecidableEq m] [Fintype l]
    [DecidableEq l] {S : E → Matrix (m ⊕ l) (m ⊕ l) ℂ} {y : E} {k : WithTop ℕ∞}
    (h : MContDiffAt k S y) (hu : IsUnit (subGram (S y)).det) :
    MContDiffAt k (fun x => orthLift (S x)) y := by
  have hc : MContDiffAt k (fun x => orthCoeff (S x)) y := by
    show MContDiffAt k (fun x => ((S x).submatrix Sum.inl Sum.inl)ᵀ⁻¹ *
      ((S x).submatrix Sum.inr Sum.inl)ᵀ) y
    exact ((h.submatrix Sum.inl Sum.inl).transpose.inv (by rw [det_transpose]; exact hu)).mul
      (h.submatrix Sum.inr Sum.inl).transpose
  rintro (a | a) b
  · exact (hc a b).neg
  · exact contDiffAt_const
end GlobalTheory.FlagFrame
