-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.Lift.coord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:54.89413+00:00
-- url     : https://prove2.me/submissions/d74d5194-776a-4662-bcfd-d557d9e31ee3

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_6a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates
import Theorems.hex_6e.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Lines_Lift_coord_one_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines GlobalTheory.CompanionTheory.Ar.Lines.Lift
open ComplexAt
noncomputable section
variable {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [NumberField K] [Algebra L K]
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]
namespace GlobalTheory.CompanionTheory.Ar.Lines.Lift
theorem _root_.solution (τ : K →+* ℂ) (b : 𝓞 K) (X : 𝓞 K ⊗[𝓞 L] E) :
    baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] (b • X)) =
      τ (b : K) • baseChangeCoord τ ((1 : ComplexAt τ) ⊗ₜ[𝓞 K] X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c e =>
    rw [TensorProduct.smul_tmul', coord_one_tmul, coord_one_tmul, smul_eq_mul, smul_smul]
    simp
  | add X Y hX hY => rw [smul_add, tmul_add, map_add, hX, hY, tmul_add, map_add, smul_add]
end GlobalTheory.CompanionTheory.Ar.Lines.Lift
