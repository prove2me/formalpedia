-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Topo.t2Space_fractionRing_of_padicCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:39:47.702652+00:00
-- url     : https://prove2.me/submissions/12f64382-cf4a-456b-b5b6-46dfddebeff5

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_12.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_AddPreservesExpCongruence
import Definitions.hex_3b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_ExpCongruenceExtendsToSum
import Definitions.hex_0c.hex_98.Def_Formalism_AdicCompletionExports_AdicCompleteRingEquiv_IsAdicCompleteOfRingEquiv
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2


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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
namespace Formalism.MainNotions.N.K.Topo
theorem _root_.solution (ℓ : ℕ) (hO : PadicCoeff ℓ O) (hF : FracTop O) : T2Space (FractionRing O) := by
  have := hO.t2
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro x hx
  by_cases hxr : x ∈ Set.range (algebraMap O (FractionRing O))
  · obtain ⟨c, rfl⟩ := hxr
    have hc : c ≠ 0 := by rintro rfl; exact hx (map_zero _)
    refine ⟨algebraMap O (FractionRing O) '' {c}ᶜ, ?_, ?_⟩
    · have hopen : IsOpen (algebraMap O (FractionRing O) '' {c}ᶜ) :=
        hF.emb.isOpenMap _ isOpen_compl_singleton
      exact hopen.mem_nhds ⟨0, fun h => hc (h.symm), map_zero _⟩
    · rintro ⟨c', hc', he⟩
      exact hc' (hF.emb.injective he)
  · exact ⟨Set.range (algebraMap O (FractionRing O)), hF.emb.isOpen_range.mem_nhds ⟨0, map_zero _⟩, hxr⟩
end Formalism.MainNotions.N.K.Topo
