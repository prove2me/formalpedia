-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam.J_of_not_hc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:58:05.559485+00:00
-- url     : https://prove2.me/submissions/d93a43ba-79ed-46bc-8a4c-f20e1a720e43

import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_88.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section
attribute [instance] JDat.h1 JDat.h2 JDat.h3
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
open Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam
theorem _root_.solution (Bs : B.RealPlaceData k r Wp Wq) (F : JFam k r Wp Wq) (μ : Fin (2 * r + k + 1) → ℤ)
    (h : ¬ Formalism.QuantumDeterminants.IsHCParam (lamOf F.sh μ)) : F.J Bs μ = 0 := by
  classical
  unfold J
  rw [if_neg h]
end Formalism.FourierDecayAlt.P.CutBP.Jmu.JFam
