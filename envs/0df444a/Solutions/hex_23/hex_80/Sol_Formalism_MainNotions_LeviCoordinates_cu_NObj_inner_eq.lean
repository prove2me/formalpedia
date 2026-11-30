-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_NObj.inner_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:16:16.409138+00:00
-- url     : https://prove2.me/submissions/6295ff25-5d6f-4bc0-81eb-c5f0c0b547b5

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_fc.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_CData_phOf_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
open Formalism.MainNotions.LeviCoordinates.cu_NObj
variable {X : CData} (O : cu_NObj X)
namespace Formalism.MainNotions.LeviCoordinates.cu_NObj
theorem _root_.solution (x y : X.I.GA) :
    ∫ n, X.φ (x⁻¹ * (n * y)) ∂O.μNA =
      (∏ v, ∫ n, phLoc (X.I.ε v) (X.σ v) (X.w v) ((x.1 v)⁻¹ * (n * y.1 v)) ∂(O.μN v)) *
        ∫ n, X.e (x.2⁻¹ * (n * y.2)) ∂O.μNf := by
  unfold μNA
  rw [← integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := O.μN)
    (fun v n => phLoc (X.I.ε v) (X.σ v) (X.w v) ((x.1 v)⁻¹ * (n * y.1 v)))]
  rw [← integral_prod_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  show X.φ (x⁻¹ * (n * y)) = _
  unfold CData.φ phe
  rw [X.phOf_eq_prod]
  rfl
end Formalism.MainNotions.LeviCoordinates.cu_NObj
