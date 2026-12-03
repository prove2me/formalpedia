-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.continuous_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:45:11.325368+00:00
-- url     : https://prove2.me/submissions/48ed4150-6686-4da0-b5f5-e9bdf6c5ac0a

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_db.hex_29.Thm_Formalism_MainNotions_N_K_Topo_continuous_of_isLocalHom
import Theorems.hex_72.hex_8a.Thm_Formalism_MainNotions_N_K_Topo_isLocalHom_alg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d3.hex_6e.Thm_ReciprocityTheory_ChartRestriction_T2_padicCoeff_padicInt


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
open Formalism.RepresentationBoundsCohomology.FIN (IsCycG)
variable {D : D7} (i : D.nd.Loc)
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution : Continuous (algebraMap ℤ_[D.nd.l i] (D.nd.O i)) := by
  haveI := isLocalHom_alg i
  exact continuous_of_isLocalHom (ReciprocityTheory.ChartRestriction.T2.padicCoeff_padicInt (p := D.nd.l i)).adic (D.nd.O_adic i) _
end Formalism.MainNotions.N.K.Topo
