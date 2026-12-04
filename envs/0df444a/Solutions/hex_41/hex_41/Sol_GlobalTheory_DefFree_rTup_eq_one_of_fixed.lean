-- Prove2me | solution 1 for GlobalTheory.DefFree.rTup_eq_one_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:29:51.624585+00:00
-- url     : https://prove2.me/submissions/26cbdebc-9411-45ea-9486-4ed127e979cd

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPartStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointActsLinearlyOnMultiplicityValuesPosDefStatement
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPosStatement
import Definitions.hex_78.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefiniteStatement
import Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
import Definitions.hex_1d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOfFinOrderOfConjMemSelfDualLatticeStabilizerStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDefiniteSelfDualOfBaseFramePosDefStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeMonoidAlgebraOfCharacterVanishesOffOneStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishesStatement
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabelsStatement
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimesStatement
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGLStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProductStatement
import Definitions.hex_6a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQDStatement
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Theorems.hex_94.hex_30.Thm_GlobalTheory_DefFree_eq_one_of_unipotent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_82.hex_bd.Thm_Formalism_L2_DIV_conjIn_apply
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_8a.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.DefFree
theorem _root_.solution {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : LevDat D.host.E ℂ V.rank}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} (hU : IsDefUnimod D.sp.cm V.gram Λ) (hβ : IsFrame β Λ)
    (hr : L.r = V.rank) (PP : L.Pg) {p : ℕ} (hp : p.Prime) (hc : CharP (kP PP.1) p)
    (hbig : Module.finrank ℚ D.host.E * V.rank + 1 < p) (x κ : UA D.sp.cm V.gram)
    (hκ : (κ : GL (Fin V.rank) (EAf D)) ∈ parLev D.sp.cm V.gram β L)
    (hn : IsNilpotent ((rTup β L (κ : GL (Fin V.rank) (EAf D)) PP).val - 1))
    (hfix : (Quotient.mk'' (x * κ) : Cl D.sp.cm V.gram (lev D.sp.cm V.gram β (flag1L L))) = Quotient.mk'' x) :
    rTup β L (κ : GL (Fin V.rank) (EAf D)) = 1 := by
  obtain ⟨γ, hγ, k, hk, e⟩ := DoubleCoset.rel_iff.1 (Quotient.exact' hfix.symm)
  obtain ⟨u, hu, hu'⟩ := hγ
  have hk1 : (k : GL (Fin V.rank) (EAf D)) ∈ parLev D.sp.cm V.gram β L := hk.1
  have hk2 : rTup β L (k : GL (Fin V.rank) (EAf D)) = 1 := hk.2
  have e' : (x : GL (Fin V.rank) (EAf D)) * κ = γ * x * k := congrArg Subtype.val e
  have hu'' : Formalism.UG.bc (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) u = (γ : GL (Fin V.rank) (EAf D)) := hu'
  have e2 : conjIn D.sp.cm V.gram (x : GL (Fin V.rank) (EAf D)) ⟨u, hu⟩ = (κ : GL (Fin V.rank) (EAf D)) * (k : GL (Fin V.rank) (EAf D))⁻¹ := by
    rw [conjIn_apply, hu'', eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, ← mul_assoc (γ : GL (Fin V.rank) (EAf D)), ← e', inv_mul_cancel_left]
  have e3 : rTup β L ((κ : GL (Fin V.rank) (EAf D)) * (k : GL (Fin V.rank) (EAf D))⁻¹) = rTup β L κ := by
    rw [rTup_mul hκ (inv_mem hk1), rTup_inv hk1, hk2, inv_one, mul_one]
  have h1 := eq_one_of_unipotent hU hβ hr PP hp hc hbig ⟨u, hu⟩ x (by rw [e2]; exact mul_mem hκ (inv_mem hk1))
    (by rw [e2, e3]; exact hn)
  rw [← e3, ← e2, h1, map_one, rTup_one]
end GlobalTheory.DefFree
