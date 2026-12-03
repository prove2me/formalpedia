-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.fracTop_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:43:05.151679+00:00
-- url     : https://prove2.me/submissions/fcda3a10-32e2-4d68-a71a-7725134b2599

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_f0.hex_5f.Thm_Formalism_MainNotions_N_K_Topo_fracTop_ring
import Theorems.hex_71.hex_86.Thm_Formalism_MainNotions_N_K_Topo_algebraMap_openEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Topo
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.NG (uElt)
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [TopologicalSpace O]
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution (hA : IsAdic (IsLocalRing.maximalIdeal O)) :
    @ContinuousSMul O (FractionRing O) _ _ (fracTopology O) := by
  letI := fracTopology O
  haveI := fracTop_ring O
  exact continuousSMul_of_algebraMap O (FractionRing O) (algebraMap_openEmb O hA).continuous
end Formalism.MainNotions.N.K.Topo
