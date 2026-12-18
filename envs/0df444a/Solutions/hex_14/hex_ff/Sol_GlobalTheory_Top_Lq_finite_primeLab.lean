-- Prove2me | solution 1 for GlobalTheory.Top.Lq.finite_primeLab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:49:21.852956+00:00
-- url     : https://prove2.me/submissions/e50945e5-504e-44fa-8a66-ca70eb7df94d

import Mathlib
import Definitions.hex_9a.hex_4c.Def_Formalism_LocalToGlobal_TieTwRecOf
import Definitions.hex_7d.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_JoinSISel
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_5a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaLSeriesWeightsOfGreenCuspidalParametrisatio
import Definitions.hex_0f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonListLength
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumCentralIdempotentOfIrrCharacterEqSimpleStatement
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspidalCharacterIffIsCuspidalGLnFiniteFieldStatement
import Definitions.hex_e3.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceHarishChandraInducedEqProductCharactersStatement
import Definitions.hex_92.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsConstituentHarishChandraRepIffPairingNeZeroStatement
import Definitions.hex_b5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBlocksOfCuspidalCharacterListStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_ee.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLabelWeightsOfGreenCuspidalParametrisa
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_f2.hex_69.Thm_GlobalTheory_OneForm_OneVector_ne_zero
import Theorems.hex_cd.hex_89.Thm_GlobalTheory_Parabolic_HasCuspSupport_of_equiv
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
open GlobalTheory GlobalTheory.Top GlobalTheory.Top.Lq
open CategoryTheory Polynomial GlobalTheory.GLq Formalism.IrreducibleCountingLemmas.TYPES UniqueFactorizationMonoid GlobalTheory.SerCmp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.Top.Lq
theorem _root_.solution (d : ℕ) : {P : (ZMod g)[X] | IsPrimeLab d P}.Finite := by
  haveI : NeZero g := ⟨(Fact.out : g.Prime).ne_zero⟩
  haveI : Finite (Polynomial.degreeLT (ZMod g) (d + 1)) :=
    Finite.of_equiv _ (Polynomial.degreeLTEquiv (ZMod g) (d + 1)).symm.toEquiv
  refine (Set.toFinite (Polynomial.degreeLT (ZMod g) (d + 1) : Set (ZMod g)[X])).subset fun P hP => ?_
  have h := Polynomial.degree_eq_natDegree hP.1.ne_zero
  rw [SetLike.mem_coe, Polynomial.mem_degreeLT, h, hP.2.2.2]
  exact_mod_cast Nat.lt_succ_self d
end GlobalTheory.Top.Lq
