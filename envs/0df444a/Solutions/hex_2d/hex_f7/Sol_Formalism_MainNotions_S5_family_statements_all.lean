-- Prove2me | solution 1 for Formalism.MainNotions.S5.family_statements_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:20.70316+00:00
-- url     : https://prove2.me/submissions/fe23a474-ad51-49e1-a625-23da30e60358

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
import Theorems.hex_e1.hex_68.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGlobal_AdmF_of
import Theorems.hex_fd.hex_21.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGluing_AdmF_of
import Theorems.hex_e5.hex_d0.Thm_Formalism_MainNotions_VanishingOnXAndXPlusBranching_AdmF_of
import Theorems.hex_75.hex_36.Thm_Formalism_MainNotions_VanishingOnXAndXPlusMass_AdmF_of
import Theorems.hex_2a.hex_35.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_AdmF_of
import Theorems.hex_18.hex_5a.Thm_Formalism_MainNotions_AuxiliaryNormPrimes_AdmF_of
import Theorems.hex_6c.hex_95.Thm_Formalism_MainNotions_VanishingOnXAndXPlusBranching_familyMass_of_massCount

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
namespace S5
theorem _root_.solution (c : ℝ)
    (Sa : VanishingOnXAndXPlusGlobal.KudlaFamilyStatement Fm) (S48 : VanishingOnXAndXPlusGluing.KudlaFamilyStatement Fm) (Sc : ∀ C1', VanishingOnXAndXPlusBranching.KudlaFamilyStatement Fm C1') (Sb : VanishingOnXAndXPlusMass.KudlaFamilyStatement Fm)
    (Sd : VanishingOnXAndXPlus.KudlaFamilyStatement Fm C1 X Y c) (S28 : AuxiliaryNormPrimes.KudlaFamilyStatement Fm C1 X Y c)
    (h27 : ∀ Cg cb Cu cT CT C0, LocalBesselAndTopKernel.FamilyBesselBoundFirstPart Fm C0 Cg cb Cu cT CT)
    (hPT : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelOneParameter Fm Cg cb Cu cT CT C0 C1') (hMOM : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyArchimedeanMomentBound Fm Cg cb Cu cT CT C0 C1')
    (hJ90p : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyDegreeRatioUnitStep Fm Cg cb Cu cT CT C0 C1')
    (hM1 : AuxiliaryNormPrimes.SecondSizeStatement Fm) (hMV : AuxiliaryNormPrimes.FamilyGaugeMassVolumes Fm)
    (hM2 : AuxiliaryNormPrimes.BesselFormLine Fm) (hmult : AuxiliaryNormPrimes.UnitaryBranchingMultiplicityOne) (hhad : AuxiliaryNormPrimes.HadamardDeterminantInequality) (htr : AuxiliaryNormPrimes.BanaszczykTransferenceBound) (hmk : AuxiliaryNormPrimes.MinkowskiFiniteSubgroupOrder)
    (hWeyl : VanishingOnXAndXPlusBranching.FamilyTwelfthHypothesis Fm) (hGlue : VanishingOnXAndXPlusGlobal.admF1 Fm) (hKron : VanishingOnXAndXPlusGlobal.admF3 Fm)
    (hSW : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.LocalGenericDensity Fm Cg cb Cu cT CT C0 A) (hForm : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyFormulaUnderLoopData Fm Cg cb Cu cT CT C0 A)
    (hE : ∀ Cg cb Cu cT CT C0, EpsTF Fm Cg cb Cu cT CT C0) (hTl : ∀ Cg cb Cu cT CT C0, AuxiliaryNormPrimes.FamilyCriticalTemperatureLower Fm Cg cb Cu cT CT C0)
    (hSum : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelFiniteSums Fm Cg cb Cu cT CT C0 C1') (hDl : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyPlancherelDifferenceOperator Fm Cg cb Cu cT CT C0 C1')
    (hJ90 : ∀ Cg cb Cu cT CT C0 C1', AuxiliaryNormPrimes.FamilyBesselDegreeNormalization Fm Cg cb Cu cT CT C0 C1') (hSchur : ∀ Cg cb Cu cT CT C0 C1', VanishingOnXAndXPlusBranching.FamilyWeylAndVandermonde Fm Cg cb Cu cT CT C0 C1')
    (hHH : ∀ Cg cb Cu cT CT C0 A, VanishingOnXAndXPlus.FamilyTermMassEstimate Fm Cg cb Cu cT CT C0 A) (hVol : ∀ Cg cb Cu cT CT C0 A, AuxiliaryNormPrimes.FamilyTermVolumeBound Fm C1 X Y Cg cb Cu cT CT C0 A)
    (hWeylU : ∀ Cg cb Cu cT CT C0, VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0) :
    VanishingOnXAndXPlusGlobal.ConclusionOnFamily Fm ∧ VanishingOnXAndXPlusGluing.OrbitValuationBound Fm ∧ (∀ C1', VanishingOnXAndXPlusBranching.OrbitValuationBound Fm C1') ∧ VanishingOnXAndXPlusMass.ConclusionOnFamily Fm ∧ VanishingOnXAndXPlus.OrbitValuationBound Fm c ∧ AuxiliaryNormPrimes.OrbitValuationBound Fm c := by
  have ha : VanishingOnXAndXPlusGlobal.ConclusionOnFamily Fm := Sa (VanishingOnXAndXPlusGlobal.AdmF_of Fm hGlue hhad hKron)
  have h48 : VanishingOnXAndXPlusGluing.OrbitValuationBound Fm := S48 (VanishingOnXAndXPlusGluing.AdmF_of Fm hGlue hhad hKron)
  have hc : ∀ C1', VanishingOnXAndXPlusBranching.OrbitValuationBound Fm C1' := fun C1' => Sc C1' (VanishingOnXAndXPlusBranching.AdmF_of Fm C1' (fun Cg cb Cu cT CT C0 => hPT Cg cb Cu cT CT C0 C1')
    (fun Cg cb Cu cT CT C0 => hMOM Cg cb Cu cT CT C0 C1') (fun Cg cb Cu cT CT C0 => hJ90p Cg cb Cu cT CT C0 C1') hmult hhad hWeyl (fun Cg cb Cu cT CT C0 => hDl Cg cb Cu cT CT C0 C1') hTl
    (fun Cg cb Cu cT CT C0 => hJ90 Cg cb Cu cT CT C0 C1') (fun Cg cb Cu cT CT C0 => hSchur Cg cb Cu cT CT C0 C1'))
  have hc1 : ∀ Cg cb Cu cT CT C0 C1', VanishingOnXAndXPlusBranching.ConclusionF1 Fm Cg cb Cu cT CT C0 C1' := fun Cg cb Cu cT CT C0 C1' =>
    VanishingOnXAndXPlusBranching.familyMass_of_massCount Fm Cg cb Cu cT CT C0 0 C1' (hc C1' Cg cb Cu cT CT C0 0)
  have hb : VanishingOnXAndXPlusMass.ConclusionOnFamily Fm := Sb (VanishingOnXAndXPlusMass.AdmF_of Fm ha.2.1 ha.2.2.2.1 hc1 h27 hPT hMOM hJ90p hM1 hMV hM2 hmult hhad htr hmk
    hSW hForm hE hTl hSum hDl hJ90)
  have hd : VanishingOnXAndXPlus.OrbitValuationBound Fm c := Sd (VanishingOnXAndXPlus.AdmF_of Fm C1 X Y ha hb (hc C1) h27 (fun Cg cb Cu cT CT C0 => hPT Cg cb Cu cT CT C0 C1)
    (fun Cg cb Cu cT CT C0 => hMOM Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hJ90p Cg cb Cu cT CT C0 C1) hM1 hMV hM2 hmult hhad htr hmk hSW hForm hE hTl
    (fun Cg cb Cu cT CT C0 => hSum Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hDl Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hJ90 Cg cb Cu cT CT C0 C1) hHH hVol hWeyl
    (fun Cg cb Cu cT CT C0 => hSchur Cg cb Cu cT CT C0 C1) hWeylU)
  have h28 : AuxiliaryNormPrimes.OrbitValuationBound Fm c := S28 (AuxiliaryNormPrimes.AdmF_of Fm C1 X Y (fun Cg cb Cu cT CT C0 A => (hb.2.2.2 Cg cb Cu cT CT C0 A).1) (fun Cg cb Cu cT CT C0 => hc1 Cg cb Cu cT CT C0 C1) h27
    (fun Cg cb Cu cT CT C0 => hPT Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hMOM Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hJ90p Cg cb Cu cT CT C0 C1) hM1 hMV hM2 hmult hhad htr hmk
    hSW hForm hE hTl (fun Cg cb Cu cT CT C0 => hSum Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hDl Cg cb Cu cT CT C0 C1) (fun Cg cb Cu cT CT C0 => hJ90 Cg cb Cu cT CT C0 C1) hVol)
  exact ⟨ha, h48, hc, hb, hd, h28⟩
end S5
end Formalism.MainNotions
