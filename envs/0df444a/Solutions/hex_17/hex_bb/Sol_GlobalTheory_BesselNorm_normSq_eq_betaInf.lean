-- Prove2me | solution 1 for GlobalTheory.BesselNorm.normSq_eq_betaInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:27.101395+00:00
-- url     : https://prove2.me/submissions/0dd24e74-8465-4de5-866f-7af785258f34

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_d9.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_BesselIntegrals_BesselXiIntegrable
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_XiExistsOfBesselXiIntegrable
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_d8.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselNormSqEqConstMulArchPairing
import Theorems.hex_d1.hex_2c.Thm_GlobalTheory_BesselNorm_normSq_eq_betaInf_of_xi
import Theorems.hex_15.hex_79.Thm_Formalism_FourierDecayAlt_P_exists_auxiliary_xi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.BesselNorm
namespace GlobalTheory.BesselNorm
theorem _root_.solution : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq), ∃ c : ℝ, 0 < c ∧ ∀ (A : ℝ) (F : Mx k r → (Wq →L[ℂ] Wp)), B.AB k r ≤ A → B.InCC A 5 F → B.normSq D F = ENNReal.ofReal (c * B.betaInf D F F).re := normSq_eq_betaInf_of_xi P.exists_auxiliary_xi
end GlobalTheory.BesselNorm
