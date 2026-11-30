-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.spherical_function_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:15.059338+00:00
-- url     : https://prove2.me/submissions/b14b040b-2fa6-4b26-91df-ee6e096f54cd

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_32.hex_36.Thm_Formalism_MainNotions_BridgeLemma_continuous_inner_rep_apply
import Theorems.hex_f1.hex_f0.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (d : ℝ) (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (w : H) :
    Continuous (phA d σ w) := by
  have e : phA d σ w = fun g => (d : ℂ) * (starRingEnd ℂ) ⟪w, σ g w⟫_ℂ := funext (spherical_function_apply d σ w)
  rw [e]
  exact continuous_const.mul (Complex.continuous_conj.comp (continuous_inner_rep_apply σ hc w w))
end Formalism.MainNotions.BridgeLemma
