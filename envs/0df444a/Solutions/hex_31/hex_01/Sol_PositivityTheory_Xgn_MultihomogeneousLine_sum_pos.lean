-- Prove2me | solution 1 for PositivityTheory.Xgn.MultihomogeneousLine.sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:31:22.762167+00:00
-- url     : https://prove2.me/submissions/28f81165-20e5-419d-9a4d-877e4b0fe859

import Mathlib
import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_46.hex_83.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialEvalComplexConjugate
import Definitions.hex_a8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousEvalScale
import Definitions.hex_c8.hex_0c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PolynomialNormSquareSmooth
import Definitions.hex_b1.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MultihomogeneousLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MultihomogeneousLine
namespace PositivityTheory.Xgn.MultihomogeneousLine
theorem _root_.solution {σ : Type} {n : ℕ} (u : Fin n → MvPolynomial σ ℤ) (z : σ → ℂ)
    (h : ∃ j, eval z (MvPolynomial.map (Int.castRingHom ℂ) (u j)) ≠ 0) :
    0 < ∑ j, ‖eval z (MvPolynomial.map (Int.castRingHom ℂ) (u j))‖ ^ 2 := by
  obtain ⟨j, hj⟩ := h
  exact Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.mpr hj) 2⟩
end PositivityTheory.Xgn.MultihomogeneousLine
