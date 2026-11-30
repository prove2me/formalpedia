-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.bc_smulR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:01:11.399148+00:00
-- url     : https://prove2.me/submissions/87828956-0fe0-4d6a-8e44-fd68a1d21178

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_39.hex_7e.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_bc_smul
import Theorems.hex_99.hex_35.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_coe_algO
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (r : R) (x : F) :
    bcC (K := K) v (r • x) = algebraMap R (v.adicCompletionIntegers K) r • bcC (K := K) v x := by
  have e : algebraMap R (v.adicCompletionIntegers K) r • bcC (K := K) v x =
      ((algebraMap R (v.adicCompletionIntegers K) r : v.adicCompletionIntegers K) : v.adicCompletion K) •
        bcC (K := K) v x := rfl
  rw [e, coe_algO, ← bc_smul, algebraMap_smul]
end Formalism.MainNotions.Gaps.LocalGlobalPassage
