-- Prove2me | solution 1 for GlobalTheory.CuspDec.cuspDecomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:34.187482+00:00
-- url     : https://prove2.me/submissions/c43767b1-2319-408b-90e4-f0b4030a3e95

import Mathlib
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_73.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankKilledEqOfEqualMultiplicities
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_d2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenSubgroupFiniteSubset
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_f5.hex_21.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AdmissibleSmoothRepresentations
import Definitions.hex_fa.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixed
import Theorems.hex_9b.hex_d0.Thm_GlobalTheory_CuspDec_isDecomp_of_form
import Theorems.hex_66.hex_d0.Thm_GlobalTheory_CuspDec_finRep_mem
import Theorems.hex_b7.hex_aa.Thm_GlobalTheory_CuspDec_isMultiplicityInner_finRep
import Theorems.hex_7b.hex_6a.Thm_GlobalTheory_CuspDec_finiteDimensional_fixed
import Theorems.hex_3e.hex_d0.Thm_GlobalTheory_CuspDec_exists_compact_open
import Theorems.hex_93.hex_d3.Thm_Formalism_IndefR_Mult_hasPeterssonInner_unique
import Theorems.hex_87.hex_3a.Thm_Formalism_IndefR_Mult_ipM_spec
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_GardingVec_sm_ne_bot
import Theorems.hex_30.hex_77.Thm_GlobalTheory_Ker_CongTop_adelicUnitary_top_cong
import Theorems.hex_ce.hex_41.Thm_GlobalTheory_Mem_AdelicGroupFund_rightInvariant_and_exists_fundamentalDomain
import Theorems.hex_48.hex_09.Thm_GlobalTheory_MultFinite_schurMult
import Theorems.hex_42.hex_99.Thm_GlobalTheory_SchurConst_exists_vec
import Theorems.hex_cd.hex_63.Thm_GlobalTheory_SchurConst_ipM_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.CuspMult GlobalTheory.PRep
open scoped TensorProduct InnerProductSpace Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDec
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D} {S : D.what₂.Tau → SPar}
  {M : DSModel V S}
namespace GlobalTheory.CuspDec
theorem _root_.solution : GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, CuspDecomp D := by
  intro hP hQ D θ hθ V S M
  obtain ⟨_, _, _, _, _, -⟩ := GlobalTheory.Ker.CongTop.adelicUnitary_top_cong D V
  have hμ : (Measure.haar : Measure (GA D V)).IsHaarMeasure := inferInstance
  obtain ⟨𝓕, hF⟩ := (GlobalTheory.Mem.AdelicGroupFund.rightInvariant_and_exists_fundamentalDomain D V _ hμ).2
  have hS : SchurMult θ M ∅ (fun _ => 1) _ 𝓕 := GlobalTheory.MultFinite.schurMult hQ Measure.haar 𝓕
  obtain ⟨h1, h2⟩ := GlobalTheory.SchurConst.ipM_posDef D θ V S M _ _ _ 𝓕 hθ hμ hF hS (GlobalTheory.GardingVec.sm_ne_bot D V S M)
  obtain ⟨v, hv⟩ := GlobalTheory.SchurConst.exists_vec M (GlobalTheory.GardingVec.sm_ne_bot D V S M)
  obtain ⟨K, ho, hc⟩ := exists_compact_open V
  refine isDecomp_of_form (finRep M) _ finRep_mem (ipM M Measure.haar 𝓕) h1 h2 (fun g T hT T' hT' => ?_)
    (finiteDimensional_fixed hP hθ) ho hc
  have h := isMultiplicityInner_finRep hμ hF g hT hT' (ipM_spec M _ 𝓕 T T' (hS hθ hμ hF T hT T' hT'))
  exact hasPeterssonInner_unique M _ 𝓕 _ _ v hv (ipM_spec M _ 𝓕 _ _ ⟨_, h⟩) h
end GlobalTheory.CuspDec
