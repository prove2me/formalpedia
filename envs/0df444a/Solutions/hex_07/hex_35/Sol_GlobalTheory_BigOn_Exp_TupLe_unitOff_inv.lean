-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TupLe.unitOff_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T13:19:44.519368+00:00
-- url     : https://prove2.me/submissions/907871a4-4044-43cb-8a95-f8934f7ea439

import Mathlib
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_51.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentRowsMap
import Definitions.hex_67.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedThetaGeneratorEqClassSumIntegralForm
import Definitions.hex_84.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefLatLeTranslateSplitPlacesPrimeToL
import Definitions.hex_b5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSplitSupportedRepFiniteUnitaryClass
import Definitions.hex_7b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvPlaceNormProductMemCoefficientRing
import Definitions.hex_07.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesTranslationLatticeBoundedNorm
import Definitions.hex_cf.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdelicPointLatticeIsLattice
import Definitions.hex_c7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualWeylLatticeExistsNatPowSmulMem
import Definitions.hex_f1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeFamilyAdoptionSecond
import Definitions.hex_81.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTranslatedDatumAtTranslatedClass
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatTranslateOfPrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie GlobalTheory.ExportSeries
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.ConjTwist (BaseOf UnitOff ser)
open GlobalTheory.FlatVecSum (princ)
open GlobalTheory.IndefiniteRowSideFullHecke.ToricLatticeDenominators (FmExt eExt incl)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TupLe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.BigOn.Exp.TupLe
theorem _root_.solution {N : ℕ} {u : ℂ} (hu : UnitOff N u) : UnitOff N u⁻¹ := by
  obtain ⟨u0, a, a1, a2⟩ := hu
  exact ⟨inv_ne_zero u0, a, a2, by rwa [inv_inv]⟩
end GlobalTheory.BigOn.Exp.TupLe
