-- Prove2me | solution 2 for GlobalTheory.BCT.KapMul.isCompact_zpowers_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:16.19537+00:00
-- url     : https://prove2.me/submissions/a12555ed-f2ec-4345-bc3e-b2b1f1ec9716

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_48.hex_b2.Thm_GlobalTheory_BCT_KapMul_isCompact_zpowers_map
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
open Topology
variable {G₁ G₂ G : Type} [Group G₁] [Group G₂] [Group G] [TopologicalSpace G₁] [TopologicalSpace G₂]
  [TopologicalSpace G]
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution [T2Space G₁] [T2Space G₂] (x : G₁) (y : G₂) :
    IsCompact (closure (Subgroup.zpowers (x, y) : Set (G₁ × G₂))) ↔
      IsCompact (closure (Subgroup.zpowers x : Set G₁)) ∧ IsCompact (closure (Subgroup.zpowers y : Set G₂)) := by
  refine ⟨fun h => ⟨isCompact_zpowers_map (MonoidHom.fst G₁ G₂) continuous_fst (x := (x, y)) h,
    isCompact_zpowers_map (MonoidHom.snd G₁ G₂) continuous_snd (x := (x, y)) h⟩, fun h => ?_⟩
  refine (h.1.prod h.2).of_isClosed_subset isClosed_closure (closure_minimal ?_ (isClosed_closure.prod isClosed_closure))
  rintro _ ⟨k, rfl⟩
  exact ⟨subset_closure ⟨k, rfl⟩, subset_closure ⟨k, rfl⟩⟩
end GlobalTheory.BCT.KapMul
