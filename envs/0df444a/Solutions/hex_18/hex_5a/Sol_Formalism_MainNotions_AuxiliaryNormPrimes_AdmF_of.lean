-- Prove2me | solution 1 for Formalism.MainNotions.AuxiliaryNormPrimes.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:44.020135+00:00
-- url     : https://prove2.me/submissions/a7ee82e9-75f3-4c31-8075-b0ec8fa93cbc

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
import Theorems.hex_40.hex_40.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_family_mass_third_of_source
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
namespace AuxiliaryNormPrimes
theorem _root_.solution
    (hb1 : ∀ Cg cb Cu cT CT C0 A, VanishingOnXAndXPlusMass.Conclusion1Family Fm Cg cb Cu cT CT C0 A) (hc1 : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlusBranching.ConclusionF1 Fm Cg cb Cu cT CT C0 C1)
    (h27 : ∀ Cg cb Cu cT CT C0, LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT)
    (hPT : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyPlancherelOneParameter Fm Cg cb Cu cT CT C0 C1) (hMOM : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1)
    (hJ90p : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyDegreeRatioUnitStep Fm Cg cb Cu cT CT C0 C1)
    (hM1 : AuxiliaryNormPrimes.SecondSizeStatement Fm) (hMV : AuxiliaryNormPrimes.FamilyGaugeMassVolumes Fm)
    (hM2 : AuxiliaryNormPrimes.BesselFormLine Fm) (hmult : AuxiliaryNormPrimes.UnitaryBranchingMultiplicityOne) (hhad : AuxiliaryNormPrimes.HadamardDeterminantInequality) (htr : AuxiliaryNormPrimes.BanaszczykTransferenceBound) (hmk : AuxiliaryNormPrimes.MinkowskiFiniteSubgroupOrder)
    (hSW : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.LocalGenericDensity Fm Cg cb Cu cT CT C0 A) (hForm : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyFormulaUnderLoopData Fm Cg cb Cu cT CT C0 A)
    (hE : ∀ Cg cb Cu cT CT C0, EpsTF Fm Cg cb Cu cT CT C0) (hTl : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyCriticalTemperatureLower Fm Cg cb Cu cT CT C0)
    (hSum : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyPlancherelFiniteSums Fm Cg cb Cu cT CT C0 C1) (hDl : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyPlancherelDifferenceOperator Fm Cg cb Cu cT CT C0 C1)
    (hJ90 : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyBesselDegreeNormalization Fm Cg cb Cu cT CT C0 C1) (hVol : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyTermVolumeBound Fm C1 X Y Cg cb Cu cT CT C0 A) :
    AuxiliaryNormPrimes.AdmF Fm C1 X Y :=
  ⟨hM1, hM2, hMV, hmult, hhad, htr, hmk, fun Cg cb Cu cT CT C0 A =>
    ⟨AuxiliaryNormPrimes.family_mass_third_of_source Fm Cg cb Cu cT CT C0 A (hb1 Cg cb Cu cT CT C0 A), hSW Cg cb Cu cT CT C0 A, hForm Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.family_temperature_product_asymptotic_of_bessel_bound Fm Cg cb Cu cT CT C0 (h27 Cg cb Cu cT CT C0) (hE Cg cb Cu cT CT C0),
      hTl Cg cb Cu cT CT C0, hPT Cg cb Cu cT CT C0, hSum Cg cb Cu cT CT C0, hDl Cg cb Cu cT CT C0, hJ90 Cg cb Cu cT CT C0, hJ90p Cg cb Cu cT CT C0, hMOM Cg cb Cu cT CT C0, hc1 Cg cb Cu cT CT C0, hVol Cg cb Cu cT CT C0 A⟩⟩
end AuxiliaryNormPrimes
end Formalism.MainNotions
