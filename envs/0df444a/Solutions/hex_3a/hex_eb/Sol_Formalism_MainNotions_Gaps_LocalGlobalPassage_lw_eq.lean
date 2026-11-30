-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.lw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:01.121416+00:00
-- url     : https://prove2.me/submissions/e28f414f-3e19-49bd-9891-35963c879149

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_36.hex_21.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_liesOver_under
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    Formalism.BasicNotions.lw K v = (v.asIdeal.inertiaDeg (𝓞 K0) : ℝ) *
      Real.log (Ideal.absNorm (v.under (𝓞 K0)).asIdeal : ℝ) / (finrank ℚ K : ℝ) := by
  have := liesOver_under (K0 := K0) v
  unfold Formalism.BasicNotions.lw
  rw [← Ideal.absNorm_pow_inertiaDeg (v.under (𝓞 K0)).asIdeal v.asIdeal, Nat.cast_pow, Real.log_pow]
end Formalism.MainNotions.Gaps.LocalGlobalPassage
