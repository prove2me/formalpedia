-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.norm_inverse_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:04.345526+00:00
-- url     : https://prove2.me/submissions/8d551314-f023-4c0a-9289-349468fbab03

import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_DoubleCosetDecomposition
import Theorems.hex_aa.hex_2f.Thm_Formalism_MainNotions_InverseNormDecayBounds_normInvP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.ThreeDimData.NormInv := fun k r =>
  ⟨(Formalism.MainNotions.InverseNormDecayBounds.normInvP k r).2, (Formalism.MainNotions.InverseNormDecayBounds.normInvP k r).1⟩
end Formalism.FourierDecayAlt.P
