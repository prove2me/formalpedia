-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerCopy.sideB_tau_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:46:48.661127+00:00
-- url     : https://prove2.me/submissions/cee393ee-f941-458e-ba4c-4cfc50bc08e9

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DofOTw
import Definitions.hex_2d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideTw
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KeepSideBMtVPlaces
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SideBTies
import Definitions.hex_7e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_YsOfFi
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassSumEq
import Definitions.hex_cb.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScalarP
import Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTauFamily
import Definitions.hex_7b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedEqDatTw
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedStateTransportHeqLevelsStatement
import Definitions.hex_85.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondStepNoFormsOutsideLiftRange
import Definitions.hex_83.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceOfLocalAdmissibleStatement
import Definitions.hex_f6.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistDataLowerBlockUniversalCharacterStatement
import Definitions.hex_36.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNewThetaDataSeriesClassSumsLatticesStatement
import Definitions.hex_bc.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNewTwistLamFull
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting.Up GlobalTheory.Mem.R3.Tr
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerCopy
namespace GlobalTheory.HeightCounting.SerCopy
theorem _root_.solution {D : D7} {cf cf' : CharFrame D} {Rw : RowSide D} {low : Finset ℕ}
    {Pq Pq' : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host} {S S' : RatDat D.ntw}
    {hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)} {hL' : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S'.WL j)}
    {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0} {θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ}
    (e1 : cf = cf') (e4 : Pq = Pq') (e5 : S = S') (e6 : HEq hL hL')
    (h : ∃ Bs : SideB D cf Rw low Pq S hL eig θ, TauTrue Bs.exp) : ∃ Bs : SideB D cf' Rw low Pq' S' hL' eig θ, TauTrue Bs.exp := by
  subst e1 e4 e5
  cases e6
  exact h
end GlobalTheory.HeightCounting.SerCopy
