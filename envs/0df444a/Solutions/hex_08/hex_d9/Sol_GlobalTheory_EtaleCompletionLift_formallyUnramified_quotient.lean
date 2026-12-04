-- Prove2me | solution 1 for GlobalTheory.EtaleCompletionLift.formallyUnramified_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:16:10.041598+00:00
-- url     : https://prove2.me/submissions/12e6a5ca-8fdb-4b1d-b86d-a3282d31a4c6

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_10.hex_c3.Thm_GlobalTheory_EtaleCompletionLift_finite_quotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_map_map
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift
variable {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing S] [IsLocalRing S]
  [IsNoetherianRing S] [Algebra O S]
omit [IsNoetherianRing O]
namespace GlobalTheory.EtaleCompletionLift
theorem _root_.solution (hm : (maximalIdeal O).map (algebraMap O S) = maximalIdeal S)
    [Module.Finite O (S ⧸ maximalIdeal S)] [Algebra.FormallyUnramified O (S ⧸ maximalIdeal S)] (n : ℕ) :
    Algebra.FormallyUnramified O (S ⧸ (maximalIdeal O ^ (n + 1)).map (algebraMap O S)) := by
  have := finite_quotient hm n
  set J := (maximalIdeal O ^ (n + 1)).map (algebraMap O S) with hJ
  have hle : J ≤ maximalIdeal S := by
    rw [hJ, Ideal.map_pow, hm]; exact Ideal.pow_le_self n.succ_ne_zero
  have : Nontrivial (S ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr <| ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hle
  have : IsLocalRing (S ⧸ J) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hmk : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal S).map (Ideal.Quotient.mk J) = maximalIdeal (S ⧸ J) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have H : (maximalIdeal O).map (algebraMap O (S ⧸ J)) = maximalIdeal (S ⧸ J) := by
    rw [← hmap, ← hm, Ideal.map_map]; rfl
  have : IsLocalHom (algebraMap O (S ⧸ J)) :=
    ((local_hom_TFAE (algebraMap O (S ⧸ J))).out 2 0 rfl rfl).mp H.le
  let g : (S ⧸ maximalIdeal S) →ₐ[O] ResidueField (S ⧸ J) :=
    Ideal.Quotient.liftₐ _ ((IsScalarTower.toAlgHom O (S ⧸ J) (ResidueField (S ⧸ J))).comp (Ideal.Quotient.mkₐ O J))
      fun a ha => by
        change residue (S ⧸ J) (Ideal.Quotient.mk J a) = 0
        rw [residue_eq_zero_iff, ← hmap]
        exact Ideal.mem_map_of_mem _ ha
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩
  have : Algebra.FormallyUnramified O (ResidueField (S ⧸ J)) := .of_surjective g hg
  have : Algebra.FormallyUnramified (ResidueField O) (ResidueField (S ⧸ J)) := .of_restrictScalars O _ _
  have : Module.Finite O (ResidueField (S ⧸ J)) := .of_surjective g.toLinearMap hg
  have : Module.Finite (ResidueField O) (ResidueField (S ⧸ J)) := .of_restrictScalars_finite O _ _
  have : Algebra.IsSeparable (ResidueField O) (ResidueField (S ⧸ J)) := Algebra.FormallyUnramified.isSeparable _ _
  exact Algebra.FormallyUnramified.of_map_maximalIdeal H
end GlobalTheory.EtaleCompletionLift
