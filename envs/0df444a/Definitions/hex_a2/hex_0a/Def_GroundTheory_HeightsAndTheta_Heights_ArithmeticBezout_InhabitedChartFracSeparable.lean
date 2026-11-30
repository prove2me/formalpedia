-- Prove2me | Definitions.hex_a2.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_InhabitedChartFracSeparable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:30:59.508429+00:00
-- url     : https://prove2.me/theorems/a20aaee1-442e-5aa7-8e00-d98e215b4578
-- title:
--   Inhabited Chart Frac Separable
-- statement:
--   Definitions and structural lemmas for Inhabited Chart Frac Separable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/InhabitedChartFracSeparable.lean

import Mathlib
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_00.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PIncIdealBelow
import Definitions.hex_1a.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartLocDomain
import Definitions.hex_ad.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartKernel
import Definitions.hex_80.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartIncDomain
import Definitions.hex_de.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChartNormSep
import Theorems.hex_44.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_ChartIncDomain_proof_664cc0fc0418
import Theorems.hex_b6.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_ChartKernel_proof_1e8f34be57ab
import Theorems.hex_b6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChartLocDomain_proof_34872f657b6a
import Theorems.hex_de.hex_48.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_full_a1a443495caf
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_b4.hex_42.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_full_170d305c33fb
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_87.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_full_3c77610d8bea
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_98.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_full_c041cab9ec81
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_ba.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_full_e01f5bc142f0
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_99.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_proof_347cc2a95877
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_49.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_full_6783f27ff1f2
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_45.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_full_2ed6f60b95ac
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_50.hex_55.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_full_fd16d306f769
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_79.hex_42.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isChowForm_line_d0d771512121
import Theorems.hex_3f.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LineChowForm_isProjPrime_line_6c88d2fbf567
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_full_c65cd628d2cf
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_bf.hex_87.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_full_a5b1dec7ff9b
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_9e.hex_51.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_full_95d9082050e7
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_2d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_SectionLine_linearFormX1_ne_zero_7f7180d46aac
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open MvPolynomial LineChowForm SectionLine
noncomputable section
namespace ChartFracSeparableInhabited
theorem chartLocDomain : ChartLocDomain.Statement :=
  ChartLocDomain.proof (IncIdealBelow.proof ChowFormMultiHomog.full) ChartIncDomain.proof
    (ChartKernel.proof IncidenceGeneric.full ChartIncDomain.proof)
theorem line_domain (F : Type) [Field F] (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    IsDomain (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p) ∧
      Function.Injective (algebraMap (Localization.AtPrime p)
        (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) := by
  obtain ⟨hdom, hinj, -⟩ := chartLocDomain F 2 1 ⊥ D2 (coeffX1 F) p isProjPrime_line isChowForm_line
    (linearFormX1_ne_zero F)
  exact ⟨hdom, hinj⟩
scoped instance line_isDomain (F : Type) [Field F] (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    IsDomain (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p) :=
  (line_domain F p).1
scoped instance line_isTorsionFree (F : Type) [Field F] (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    Module.IsTorsionFree (Localization.AtPrime p) (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (line_domain F p).2
set_option synthInstance.maxHeartbeats 400000 in

scoped instance line_faithfulSMul (F : Type) [Field F] (p : Ideal (MvPolynomial (Fin 1 × Fin 2) F)) [p.IsPrime] :
    FaithfulSMul (Localization.AtPrime p) (FractionRing (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq (Localization.AtPrime p)
    (ChartLoc (⊥ : Ideal (MvPolynomial (Fin 2) F)) (coeffX1 F) 1 p)]
  rw [RingHom.coe_comp]
  exact (IsFractionRing.injective _ _).comp (line_domain F p).2
end ChartFracSeparableInhabited
end
end GroundTheory.Heights₂.Heights


