-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_idealSys_map_eq_extend_252923a3e4c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:22:11.922159+00:00
-- url     : https://prove2.me/submissions/704d0b2f-3979-48ca-9df3-d9eede4fcbd2

import Mathlib
import Definitions.hex_ec.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsGenericRestrLen
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_19.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFiniteSections
import Definitions.hex_31.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreSectionsFlat
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenericRestrLen
import Theorems.hex_dd.hex_50.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_mem_span_of_mem_map_23f260566073
import Theorems.hex_97.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_exists_monos_map_78062567800a
import Theorems.hex_81.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_homogeneousComponent_map_eq_c75b8e5ef470
import Theorems.hex_43.hex_24.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_map_mem_monos_1c3de4584cdf
import Theorems.hex_2c.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_span_extend_span_c9691f2c572e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {F : Type u} [Field F] [Algebra S F] {N : ℕ}
variable [IsFractionRing S F] {Ω : Type w} [Field Ω] [Algebra S Ω] [Algebra F Ω] [IsScalarTower S F Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (x : Fin (N + 1) → Ω) (qq : Ideal (Poly S N))
    (hq : ∀ p ∈ qq, ∀ d : ℕ, homogeneousComponent d p ∈ qq) :
    idealSys x (qq.map (MvPolynomial.map (algebraMap S F))) = (idealSys x qq).extend F := by
  refine SubSystem.ext_sub fun I => le_antisymm ?_ ?_
  · change idealMod _ I ≤ Submodule.span (chartRing F x I) (idealMod qq I : Set Ω)
    unfold idealMod
    rw [span_extend_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, s, e, hf, hs, hfe, hse, rfl⟩
    obtain ⟨s', hs', rfl⟩ := exists_monos_map (S := S) hs
    have hinj : Function.Injective (algebraMap S F) := IsFractionRing.injective S F
    have hse' : s'.IsHomogeneous e := fun d hd => hse (by
      rw [coeff_map]; exact fun h => hd (hinj (h.trans (map_zero _).symm)))
    rw [SetLike.mem_coe, ← homogeneousComponent_eq_self hfe, aeval_map_algebraMap]
    refine Submodule.span_induction (p := fun g _ => aeval x (homogeneousComponent e g) / aeval x s' ∈
      Submodule.span (chartRing F x I) {a | ∃ (f s : Poly S N) (e : ℕ), f ∈ qq ∧ s ∈ monos I.1 ∧
        f.IsHomogeneous e ∧ s.IsHomogeneous e ∧ a = aeval x f / aeval x s}) ?_ ?_ ?_ ?_
      (mem_span_of_mem_map qq hf)
    · rintro _ ⟨p, hp, rfl⟩
      rw [homogeneousComponent_map_eq, aeval_map_algebraMap]
      exact Submodule.subset_span ⟨_, s', e, hq p hp e, hs', homogeneousComponent_isHomogeneous e p, hse', rfl⟩
    · rw [map_zero, map_zero, zero_div]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add, map_add, add_div]; exact Submodule.add_mem _ ha hb
    · intro c g _ hg
      rw [map_smul, map_smul, smul_div_assoc]
      exact Submodule.smul_of_tower_mem _ c hg
  · change Submodule.span (chartRing F x I) (idealMod qq I : Set Ω) ≤ idealMod _ I
    unfold idealMod
    rw [span_extend_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨f, s, e, hf, hs, hfe, hse, rfl⟩
    exact ⟨map (algebraMap S F) f, map (algebraMap S F) s, e, Ideal.mem_map_of_mem _ hf, map_mem_monos hs,
      hfe.map _, hse.map _, by rw [aeval_map_algebraMap, aeval_map_algebraMap]⟩
end GroundTheory.Heights₂.Heights.Kleiman
