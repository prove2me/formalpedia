-- Prove2me | solution 1 for Formalism.DivisionValues.StepBAux.supp_conj
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T21:50:03.021167+00:00
-- url     : https://prove2.me/submissions/6199fe90-eaae-4ca4-92ba-0af83ee2813c

import Mathlib
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_c0.hex_d2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LcvBasis
import Definitions.hex_a8.hex_2b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_IdxChange
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_a1.hex_4f.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_RatHerm
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_eb.hex_de.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionSecondStep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.DivisionValues
open Formalism.DivisionValues.StepBAux
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.DivisionValues.StepBAux
theorem _root_.solution (hV : ValBasic) (F : HeightOneSpectrum (𝓞 K) → ℝ)
    (hF : (Function.support F).Finite) : (Function.support fun w => F (conjPl w)).Finite := by
  have hinj : Function.Injective (conjPl : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K)) :=
    fun a b h => by rw [← (hV K a).2.2.2.1, h, (hV K b).2.2.2.1]
  exact hF.preimage hinj.injOn
end Formalism.DivisionValues.StepBAux
