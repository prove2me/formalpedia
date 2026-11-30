-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.localization_up_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:39.01906+00:00
-- url     : https://prove2.me/submissions/fe5eecc4-afb8-41a1-8459-3b84f0474437

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_8d.hex_e7.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_up_le_locP
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_06.hex_d8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isDVR_OO
import Theorems.hex_e2.hex_a8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_localization_iff_mem_span
import Theorems.hex_f9.hex_55.Thm_Formalism_HermitianLatticesTheory_locBasic_le_locS
import Theorems.hex_17.hex_2b.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_idem
import Theorems.hex_e3.hex_cd.Thm_Formalism_HermitianLatticesTheory_locBasic_locS_mono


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
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (OO isDVR_OO mem_localization_iff_mem_span)
open Formalism.HermitianLatticesTheory
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (ι : Z0 →ₗ[K0] (Fin n → K)) (v : HeightOneSpectrum (𝓞 K)) {A0 B0 : Submodule (𝓞 K0) Z0}
    (h : localization₂ (v.under (𝓞 K0)).asIdeal A0 = localization₂ (v.under (𝓞 K0)).asIdeal B0) :
    localization₂ v.asIdeal (up ι A0) = localization₂ v.asIdeal (up ι B0) := by
  have key : ∀ {X Y : Submodule (𝓞 K0) Z0},
      localization₂ (v.under (𝓞 K0)).asIdeal X = localization₂ (v.under (𝓞 K0)).asIdeal Y →
      localization₂ v.asIdeal (up ι X) ≤ localization₂ v.asIdeal (up ι Y) := by
    intro X Y hXY
    have h1 : X ≤ localization₂ (v.under (𝓞 K0)).asIdeal Y := by
      rw [← hXY]; exact locBasic_le_locS _ X
    have h2 := locBasic_locS_mono v.asIdeal.primeCompl (up_le_locP ι v h1)
    rwa [show locS v.asIdeal.primeCompl (localization₂ v.asIdeal (up ι Y)) = localization₂ v.asIdeal (up ι Y) from
      locBasic_locS_idem _ _] at h2
  exact le_antisymm (key h) (key h.symm)
end Formalism.MainNotions.Gaps.LocalGlobalPassage
