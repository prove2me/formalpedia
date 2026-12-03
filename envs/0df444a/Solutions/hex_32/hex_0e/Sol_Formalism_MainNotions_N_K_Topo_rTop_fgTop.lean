-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.rTop_fgTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:45:35.381416+00:00
-- url     : https://prove2.me/submissions/681c6fac-b1b4-4b02-bf3a-f06efe50804d

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_f8.hex_6d.Thm_Formalism_MainNotions_N_K_Topo_rTop_isModuleTopology
import Theorems.hex_e6.hex_8f.Thm_Formalism_MainNotions_N_K_Topo_rTop_ring
import Theorems.hex_75.hex_37.Thm_Formalism_MainNotions_N_K_Topo_rTop_smul
import Theorems.hex_b3.hex_0f.Thm_PI_UnitaryGroupMassFormula_FinExtTop_torsionFree_pi_matrix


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
variable {X' d : Type} [Fintype d] [DecidableEq d]
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution (R' : Subalgebra O (X' → Matrix d d (FractionRing O))) [IsTopologicalRing O] [T2Space O]
    (hfin : Module.Finite O R') : letI := rTopology O R'; IsFGTop O R' := by
  letI := rTopology O R'
  haveI := rTop_isModuleTopology O R'
  haveI := rTop_ring O R' hfin
  haveI := rTop_smul O R'
  have _ := PI.UnitaryGroupMassFormula.FinExtTop.torsionFree_pi_matrix O X' d
  have _ : Module.IsTorsionFree O R' := inferInstance
  have _ : Module.Free O R' := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis O R'
  have hc : Continuous b.equivFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
  have _ : T2Space R' := T2Space.of_injective_continuous b.equivFun.injective hc
  exact ⟨hfin, inferInstance, inferInstance⟩
end Formalism.MainNotions.N.K.Topo
