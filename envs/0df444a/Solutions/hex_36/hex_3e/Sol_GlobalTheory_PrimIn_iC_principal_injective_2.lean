-- Prove2me | solution 2 for GlobalTheory.PrimIn.iC_principal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:47.820496+00:00
-- url     : https://prove2.me/submissions/04274b44-4e44-4b69-b2b8-a52260011b59

import Mathlib
import Definitions.hex_af.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RegularisedSiegelWeilFirstTerm
import Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
import Definitions.hex_fc.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses2
import Definitions.hex_c8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveComplexCoordsPrincipalLevel
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_2b.hex_f5.Thm_Formalism_IndefR_Cx_BlockGood_toF_mem
import Theorems.hex_32.hex_c4.Thm_Formalism_IndefR_Rat_lin_injective
import Theorems.hex_32.hex_89.Thm_Formalism_L2_DIV_BlockDat_toF_injective
import Theorems.hex_ec.hex_35.Thm_Formalism_MainNotions_S_ArithAx_toF
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_ba.hex_5e.Thm_GlobalTheory_QPosCompare_isForm_jX
import Theorems.hex_a9.hex_c7.Thm_GlobalTheory_TwistPlacesObj_isForm_tw
import Theorems.hex_94.hex_78.Thm_GlobalTheory_TwistPlacesObj_lin_injective
import Theorems.hex_de.hex_69.Thm_GlobalTheory_TwistPlacesObj_toF_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn
noncomputable section
open GlobalTheory GlobalTheory.PrimIn
namespace GlobalTheory.PrimIn
theorem _root_.solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3), A3.fam3.Ok3 1 → R.WeakCharacterisation F → (R.toCx3 F).zs.InBlock → ∀ t, Function.Injective ((R.toCx3 F).iC (crdOf3 A3 ⊥ 1 F.P1 F.ψ1 F.Dc F.Sp F.Zsc) false t) := by
  intro D G _ _ Pl0 I0 T0 A3 Ks _ _ _ R F _hOk hC _hIB t
  have hj : GlobalTheory.QPosCompare.IsForm ((R.toCx3 F).jR t) :=
    GlobalTheory.TwistPlacesObj.isForm_tw _ R.toRealDat.emb0 (GlobalTheory.QPosCompare.isForm_jX hC.base.models t)
  exact GlobalTheory.TwistPlacesObj.lin_injective ((R.toCx3 F).Θ t) hj
    ((A3.A.fam.R t).toF (A3.A.fam.lvl ⊥ 1) ((R.toCx3 F).zs.Z t))
    (BlockDat.toF_injective _ _ _) (fun y => GlobalTheory.TwistPlacesObj.toF_mem _ _ _ y)
end GlobalTheory.PrimIn
