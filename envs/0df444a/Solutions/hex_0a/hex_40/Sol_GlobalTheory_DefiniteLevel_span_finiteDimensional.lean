-- Prove2me | solution 1 for GlobalTheory.DefiniteLevel.span_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T04:58:41.287332+00:00
-- url     : https://prove2.me/submissions/a8af4799-66b8-4052-a2f8-73b2ba8fb135

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblOpOfConst
import Definitions.hex_0d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnlyTrivialPartner
import Definitions.hex_52.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeFixedAtOfSummands
import Definitions.hex_91.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsComplAtBot
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_42.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceTripleStabilizerFixed
import Definitions.hex_ac.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCompactArchimedeanMaximal
import Definitions.hex_a9.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanFiniteDimensional
import Theorems.hex_52.hex_fa.Thm_GlobalTheory_DefiniteLevel_eq_neg_one_of_hasSig
import Theorems.hex_fb.hex_b0.Thm_GlobalTheory_DefiniteLevel_compArch_mul_finPart
import Theorems.hex_e4.hex_c4.Thm_GlobalTheory_DefiniteLevel_finPart_inf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4e.hex_fe.Thm_GlobalTheory_ThK_ConeEuler_compArch_mem
import Theorems.hex_30.hex_3e.Thm_GlobalTheory_ThK_UnifLevel_continuous_idemU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftInv GlobalTheory.ThK.LiftSemis
open GlobalTheory GlobalTheory.DefiniteLevel
open GlobalTheory.ThK.ConeEuler GlobalTheory.ThK.UnifLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.DefiniteLevel
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n s : ℕ) (X : Spc F E n), B.IsGood σ → X.IsHerm σ B 0 s →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : UA σ X.J →* Module.End ℂ V) (x : V) (S : Submodule ℂ V), FiniteDimensional ℂ S →
    (∀ k ∈ KInf σ X B.emb, ρ k x ∈ S) → ∀ U : Subgroup (UA σ X.J), IsOpen (U : Set (UA σ X.J)) →
    (∀ k ∈ U, (mat k).map (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) = 1 → ρ k x = x) →
    ∃ U' : Subgroup (UA σ X.J), IsOpen (U' : Set (UA σ X.J)) ∧ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun u : U' => ρ u x)) := by
  intro F E _ _ _ _ _ σ B n s X _ hX V _ _ ρ x S hS hK U hU hfix
  refine ⟨U.comap (finPart X.J), hU.preimage (continuous_idemU _ _ _), ?_⟩
  have hle : Submodule.span ℂ (Set.range fun u : U.comap (finPart X.J) => ρ u x) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    show ρ u.1 x ∈ S
    have h1 : ρ (finPart X.J u.1) x = x := hfix _ u.2 (finPart_inf _ _)
    have h2 : compArch σ X.J u.1 ∈ KInf σ X B.emb := by
      refine ⟨compArch_mem u.1, fun w => ?_⟩
      rw [eq_neg_one_of_hasSig (hX.sig w) (hX.cartan w)]
      exact Commute.neg_one_right _
    have h3 : ρ u.1 x = ρ (compArch σ X.J u.1) x := by
      conv_lhs => rw [← compArch_mul_finPart X.J u.1]
      rw [map_mul, Module.End.mul_apply, h1]
    rw [h3]
    exact hK _ h2
  exact Submodule.finiteDimensional_of_le hle
end GlobalTheory.DefiniteLevel
