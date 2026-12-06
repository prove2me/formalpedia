-- Prove2me | solution 1 for GlobalTheory.DistRel.unram_at_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:36:25.264855+00:00
-- url     : https://prove2.me/submissions/2a490d2b-be1d-4c75-a0b0-9b5e6506a1a9

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_ba.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardInversePrimeRepsIntegralRightMulHecke
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumHeckeIndicatorIntegralEqPrimitiveStatement
import Definitions.hex_d7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceChartFiniteAdeleTensorLevelsStatement
import Definitions.hex_b1.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumUniversalDeterminantDatumCoeffEqPrimitiveStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinMapSplitPlaceUniformiserEqFrobeniusInvStatement
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplitStatement
import Definitions.hex_fb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryGroupCharacterOfHeckeChar
import Definitions.hex_d4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationCommFockPolynomialVectors
import Definitions.hex_8a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlacesStatement
import Definitions.hex_33.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvNatPowRpowNegHalfEvenEqPow
import Definitions.hex_87.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDetRootOfDetAt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_62.hex_31.Thm_GlobalTheory_DistRel_finPart_idem_mem
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemAt
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_ExportSeries_SplitSet_mul_conj
import Theorems.hex_2b.hex_db.Thm_GlobalTheory_ExportSeries_SplitSet_mul_eq_zero
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_ae.hex_7a.Thm_GlobalTheory_SmoothAutCheck_mul_conj
import Theorems.hex_ba.hex_5e.Thm_GlobalTheory_SplitDivisors_one_mem_int
import Theorems.hex_e5.hex_d4.Thm_GlobalTheory_StepVec_infPart_idemAt
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.DistRel
variable {D : D7} {S T : HSp D}
open Classical
namespace GlobalTheory.DistRel
theorem _root_.solution {A : Type} [CommGroup A] {χ : (AE D)ˣ →* A} {Q S' : Finset (Pl D.host.E)} (hχ : UnramOutside χ Q)
    (hS : SplitSet S') (hQ : Q ⊆ S') {P : Pl D.host.E} (hP : P ∈ S') (hn : P ∉ Q) (y : (AE D)ˣ)
    (h1 : (1 - idemAt P) * (y : AE D) = 1 - idemAt P) (h2 : finPart D (idemAt P * (y : AE D)) ∈ intAE D)
    (h3 : finPart D (idemAt P * ((y⁻¹ : (AE D)ˣ) : AE D)) ∈ intAE D) : χ y = 1 := by
  have he := hS.isIdemAt hP
  have h1' : (1 - idemAt P) * ((y⁻¹ : (AE D)ˣ) : AE D) = 1 - idemAt P := by
    conv_lhs => rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  have key : ∀ z : AE D, (1 - idemAt P) * z = 1 - idemAt P → finPart D (idemAt P * z) ∈ intAE D → finPart D z ∈ intAE D :=
    fun z a b => by
      have : z = idemAt P * z + 1 - idemAt P := by linear_combination a
      rw [this, RingHom.map_sub, RingHom.map_add, RingHom.map_one]
      exact sub_mem (add_mem b (GlobalTheory.SplitDivisors.one_mem_int D)) (finPart_idem_mem he)
  have hinf : infPart D (y : AE D) = 1 := by
    have h0 : infPart D (idemAt P) = 0 := GlobalTheory.StepVec.infPart_idemAt he
    have : (y : AE D) = idemAt P * (y : AE D) + (1 - idemAt P) := by linear_combination h1
    rw [this, RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, h0]
    ring
  refine hχ y hinf (key _ h1 h2) (key _ h1' h3) ?_
  have h0 : idemAt P * (idem Q + cA D (idem Q)) = 0 := by
    rw [mul_add, idem, map_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_eq_zero fun j hj => hS.mul_eq_zero hP (hQ hj) fun e => hn (e ▸ hj),
      Finset.sum_eq_zero fun j hj => hS.mul_conj hP (hQ hj), add_zero]
  linear_combination (idem Q + cA D (idem Q)) * h1 + ((y : AE D) - 1) * h0
end GlobalTheory.DistRel
