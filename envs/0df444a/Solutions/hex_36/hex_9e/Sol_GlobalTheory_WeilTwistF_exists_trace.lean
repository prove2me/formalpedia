-- Prove2me | solution 1 for GlobalTheory.WeilTwistF.exists_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:31.146273+00:00
-- url     : https://prove2.me/submissions/4b4000a1-2e8e-4498-9859-7ff41c566029

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBase
import Theorems.hex_dd.hex_99.Thm_GlobalTheory_WeilTwistF_conjE_ne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_cb.hex_da.Thm_GlobalTheory_AdLat_aut_eq_one_or_of_finrank_two
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_68.hex_3d.Thm_GlobalTheory_LFun_InertChart_conj_conj
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilTwistF
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.WeilTwistF
theorem _root_.solution (hcm : IsCMExt F E σ) (x : E) : ∃ t : F, algebraMap F E t = x + σ x := by
  haveI : Algebra.IsQuadraticExtension F E := ⟨hcm.2.2.1⟩
  have hfix : ∀ t : E ≃ₐ[F] E, t (x + σ x) = x + σ x := by
    intro t
    rcases GlobalTheory.AdLat.aut_eq_one_or_of_finrank_two (conjE hcm) hcm.2.2.1 (conjE_ne hcm) t with h | h
    · rw [h]; rfl
    · rw [h]
      change σ (x + σ x) = x + σ x
      rw [map_add, InertChart.conj_conj hcm, add_comm]
  obtain ⟨t, ht⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).2 hfix
  exact ⟨t, ht⟩
end GlobalTheory.WeilTwistF
