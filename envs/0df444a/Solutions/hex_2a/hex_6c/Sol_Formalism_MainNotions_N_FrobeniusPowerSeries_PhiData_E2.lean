-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.E2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:07:21.201804+00:00
-- url     : https://prove2.me/submissions/f3840963-9843-488d-b59d-d806d0479394

import Definitions.hex_39.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_P2PowMemSpanCUniformizerPowP1PowMulXPow
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Theorems.hex_9d.hex_cb.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_isUnit_eps
import Theorems.hex_66.hex_e7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PhiData_first_partial_unit_eq_exp
import Theorems.hex_cb.hex_3e.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_formalSeriesValueAtTwoPoints_genericPoints


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution (y be : ℕ) (hbe : 1 ≤ be) :
    cont ϖ ((X : O⟦X⟧) ^ (l * be)) (P.p 1 ^ y) =
      ⨅ i ∈ Finset.range (min y (be - 1) + 1),
        ((eO (O := O) l * (y - i + padicValNat l (y.choose i)) : ℕ) : ℕ∞) := by
  unfold eO
  exact ContPA.formalSeriesValueAtTwoPoints_genericPoints hϖ P.hl P.hl0 P.isUnit_eps P.hu P.first_partial_unit_eq_exp y be hbe
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
