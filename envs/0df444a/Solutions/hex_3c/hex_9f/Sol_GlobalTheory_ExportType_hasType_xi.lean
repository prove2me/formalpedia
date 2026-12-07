-- Prove2me | solution 1 for GlobalTheory.ExportType.hasType_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:35:44.056541+00:00
-- url     : https://prove2.me/submissions/8d792fd0-95f0-4bb3-ae79-bfa0510a3ca5

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenPlacesAdmissibleGoodSetup
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistingCharacterAdmissibleGaloisTwistGood
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_c9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_72.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevel
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_1b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLevelTypeFormsOfUniversalCoeffReading
import Theorems.hex_31.hex_0c.Thm_GlobalTheory_ExportType_xiCoef_type
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_78.hex_e2.Thm_GlobalTheory_ChoiceAdm_adm_half_of_good_of_split_disjoint
import Theorems.hex_0a.hex_ee.Thm_GlobalTheory_ExportSeries_Base_isAdmFam_univFam
import Theorems.hex_f9.hex_05.Thm_GlobalTheory_SeriesTie_Setup_Good_weil_base
import Theorems.hex_b6.hex_48.Thm_GlobalTheory_SeriesTie_isSplit_of_mem_admissibleConjugatePairPlaces
import Theorems.hex_2c.hex_85.Thm_GlobalTheory_UnivGood_univOf_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF Vc Wc)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
variable {D : D7} {S T : HSp D}
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.SeriesTie
open Formalism.MainNotions.IntegralHeckeForms (TwOK UnrG Fm0 ExpDat)
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {ρ : Setup X} {hρ : ρ.Good}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : Fin D.R.m} {b : Bool} {rd : Rd ρ Y i j b}
include hρ
namespace GlobalTheory.ExportType
theorem _root_.solution {Q} (hQ : Disjoint Q (X.S0 i)) (M h P a) : HasType ρ i j b (ρ.xi i j b Y Q M h P a) := fun _ hH _ hκ g =>
  xiCoef_type (hρ.base i j b) (D.sp.V_sig _) (GlobalTheory.UnivGood.univOf_good D N X ρ hρ Y i Q M)
    (GlobalTheory.ChoiceAdm.adm_half_of_good_of_split_disjoint D N X ρ hρ i j b _ (fun _ h => isSplit_of_mem_admissibleConjugatePairPlaces h) (hQ.mono_left (admissibleConjugatePairPlaces_subset i Q M)))
    (Base.isAdmFam_univFam _ _ _) (hρ.weil_base i j b) hH hκ h P a g
end GlobalTheory.ExportType
