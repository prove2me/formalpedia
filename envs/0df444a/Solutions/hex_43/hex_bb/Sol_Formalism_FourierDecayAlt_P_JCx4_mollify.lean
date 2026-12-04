-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.mollify
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:49.060301+00:00
-- url     : https://prove2.me/submissions/25e0382f-37d6-42f6-989f-bc1214f151f1

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_3e.hex_e8.Thm_Formalism_FourierDecayAlt_P_JCx4_mc_mollify_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (m : ℕ)
    (h : Mat k r → E) (hh : ContDiff ℝ ((m : ℕ∞) : WithTop ℕ∞) h) (hc : HasCompactSupport h) (η δ₀ : ℝ)
    (hη : 0 < η) (hδ : 0 < δ₀) :
    ∃ y : Mat k r → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y ∧ HasCompactSupport y ∧
      (∀ g, y g ≠ 0 → ∃ g', dist g g' < δ₀ ∧ h g' ≠ 0) ∧
      ∀ i ≤ m, ∀ g, ‖iteratedFDeriv ℝ i y g - iteratedFDeriv ℝ i h g‖ ≤ η :=
  @mc_mollify_gen (Mat k r) _ _ _ (borel (Mat k r)) (@BorelSpace.mk (Mat k r) _ (borel (Mat k r)) rfl) E _ _ _
    m h hh hc η δ₀ hη hδ
end Formalism.FourierDecayAlt.P.JCx4
