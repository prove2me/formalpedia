-- Prove2me | solution 1 for Formalism.MainNotions.VanishingOnXAndXPlus.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:39:08.231986+00:00
-- url     : https://prove2.me/submissions/4e0b12fe-edd9-4383-96ee-2bcad23cbf3e

import Mathlib
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Theorems.hex_b7.hex_f4.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_hermitian_words_of_source
import Theorems.hex_85.hex_9b.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_gluing_twelve_of_setting
import Theorems.hex_5a.hex_cf.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_size_bounds_of_source
import Theorems.hex_b8.hex_df.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_gluing_fourteen_of_setting
import Theorems.hex_f5.hex_87.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_lemma_E_prime_of_source
import Theorems.hex_0f.hex_ed.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_mass_of_source
import Theorems.hex_98.hex_3a.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_second_sum_of_source
import Theorems.hex_a0.hex_91.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_family_amplitude_of_source
import Theorems.hex_04.hex_93.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_family_temperature_product_asymptotic_of_bessel_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions Formalism.MainNotions.S.Lat Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
variable (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, Formalism.MainNotions.S.TermTie (Fm.D x i))
  (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    Formalism.MainNotions.S.LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1)
namespace Formalism.MainNotions
namespace VanishingOnXAndXPlus
theorem _root_.solution
    (ha : VanishingOnXAndXPlusGlobal.ConclusionOnFamily Fm) (hb : VanishingOnXAndXPlusMass.ConclusionOnFamily Fm) (hc : VanishingOnXAndXPlusBranching.OrbitValuationBound Fm C1)
    (h27 : ∀ Cg cb Cu cT CT C0, LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT)
    (hPT : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyPlancherelOneParameter Fm Cg cb Cu cT CT C0 C1) (hMOM : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1)
    (hJ90p : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyDegreeRatioUnitStep Fm Cg cb Cu cT CT C0 C1)
    (hM1 : AuxiliaryNormPrimes.SecondSizeStatement Fm) (hMV : AuxiliaryNormPrimes.FamilyGaugeMassVolumes Fm)
    (hM2 : AuxiliaryNormPrimes.BesselFormLine Fm) (hmult : AuxiliaryNormPrimes.UnitaryBranchingMultiplicityOne) (hhad : AuxiliaryNormPrimes.HadamardDeterminantInequality) (htr : AuxiliaryNormPrimes.BanaszczykTransferenceBound) (hmk : AuxiliaryNormPrimes.MinkowskiFiniteSubgroupOrder)
    (hSW : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.LocalGenericDensity Fm Cg cb Cu cT CT C0 A) (hForm : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyFormulaUnderLoopData Fm Cg cb Cu cT CT C0 A)
    (hE : ∀ Cg cb Cu cT CT C0, EpsTF Fm Cg cb Cu cT CT C0) (hTl : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyCriticalTemperatureLower Fm Cg cb Cu cT CT C0)
    (hSum : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyPlancherelFiniteSums Fm Cg cb Cu cT CT C0 C1) (hDl : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyPlancherelDifferenceOperator Fm Cg cb Cu cT CT C0 C1)
    (hJ90 : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyBesselDegreeNormalization Fm Cg cb Cu cT CT C0 C1) (hHH : ∀ Cg cb Cu cT CT C0 A, VanishingOnXAndXPlus.FamilyTermMassEstimate Fm Cg cb Cu cT CT C0 A)
    (hVol : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyTermVolumeBound Fm C1 X Y Cg cb Cu cT CT C0 A)
    (hWeyl : VanishingOnXAndXPlusBranching.FamilyTwelfthHypothesis Fm) (hSchur : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlusBranching.FamilyWeylAndVandermonde Fm Cg cb Cu cT CT C0 C1)
    (hWeylU : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0) :
    VanishingOnXAndXPlus.AdmF Fm C1 X Y :=
  ⟨hM1, hM2, hMV, hmult, hhad, htr, hmk, hWeyl, VanishingOnXAndXPlus.family_hermitian_words_of_source Fm ha.2.1, VanishingOnXAndXPlus.family_gluing_twelve_of_setting Fm ha.2.2.1,
    VanishingOnXAndXPlus.family_size_bounds_of_source Fm ha.2.2.2.1, VanishingOnXAndXPlus.family_gluing_fourteen_of_setting Fm ha.2.2.2.2.1, VanishingOnXAndXPlus.family_lemma_E_prime_of_source Fm ha.2.2.2.2.2, hb.1, VanishingOnXAndXPlus.family_second_sum_of_source Fm hb.2.1, hb.2.2.1,
    fun Cg cb Cu cT CT C0 A =>
    ⟨hPT Cg cb Cu cT CT C0, hSum Cg cb Cu cT CT C0, hDl Cg cb Cu cT CT C0, hJ90 Cg cb Cu cT CT C0, hJ90p Cg cb Cu cT CT C0, hMOM Cg cb Cu cT CT C0,
      VanishingOnXAndXPlus.family_mass_of_source Fm Cg cb Cu cT CT C0 A (hb.2.2.2 Cg cb Cu cT CT C0 A).1, hSW Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.family_temperature_product_asymptotic_of_bessel_bound Fm Cg cb Cu cT CT C0 (h27 Cg cb Cu cT CT C0) (hE Cg cb Cu cT CT C0),
      hTl Cg cb Cu cT CT C0, hForm Cg cb Cu cT CT C0 A, hSchur Cg cb Cu cT CT C0, hWeylU Cg cb Cu cT CT C0, (hb.2.2.2 Cg cb Cu cT CT C0 A).1, (hb.2.2.2 Cg cb Cu cT CT C0 A).2.1, (hb.2.2.2 Cg cb Cu cT CT C0 A).2.2.1, (hb.2.2.2 Cg cb Cu cT CT C0 A).2.2.2,
      VanishingOnXAndXPlus.family_amplitude_of_source Fm Cg cb Cu cT CT C0 A C1 (hc Cg cb Cu cT CT C0 A), hHH Cg cb Cu cT CT C0 A, hVol Cg cb Cu cT CT C0 A⟩⟩
end VanishingOnXAndXPlus
end Formalism.MainNotions
