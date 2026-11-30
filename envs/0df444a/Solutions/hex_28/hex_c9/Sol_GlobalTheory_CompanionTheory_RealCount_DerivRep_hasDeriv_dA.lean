-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.hasDeriv_dA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:46.398913+00:00
-- url     : https://prove2.me/submissions/329fb3c6-8594-4511-8cc6-75e1c5bdb5bf

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
theorem _root_.solution (hρ : Continuous ρ) (X : (Mn n)) (hX : Xᴴ = -X) :
    HasDerivAt (fun t : ℝ => ρ (eU X hX t)) (dA ρ X hX) 0 := by
  have : CompleteSpace H := FiniteDimensional.complete ℂ H
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) (dA ρ X hX) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hd
  rw [funext (rho_exp hρ X hX)]
  exact hd
end GlobalTheory.CompanionTheory.RealCount.DerivRep
