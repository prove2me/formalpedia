-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.isSmooth_leviJacquetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:47:34.234351+00:00
-- url     : https://prove2.me/submissions/cfc4f31c-5e31-4b2a-baaa-3f979cf6159d

import Mathlib
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_93.hex_05.Def_GroundTheory_AutomorphicForms_LeviStagesJacquet
import Theorems.hex_79.hex_80.Thm_GroundTheory_Automorphic_Parabolic_Refines_coe_leviToLeviPar
import Theorems.hex_42.hex_3d.Thm_GroundTheory_Automorphic_Parabolic_Refines_continuous_leviIncl
import Theorems.hex_f5.hex_72.Thm_GroundTheory_Automorphic_Parabolic_invSqrtModularLeviPar_of_mem_integralGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa MeasureTheory Measure Topology Set ValuativeRel Measures GLnLocal
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (h : Refines β γ) {σ : Representation ℂ (levi F n β) W}
    (hσ : IsSmooth σ) : IsSmooth (leviJacquetRep h σ) := by
  intro x
  obtain ⟨w, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  refine Subgroup.isOpen_mono (H₁ := (stabilizerOf σ w).comap (h.leviIncl F) ⊓
    (integralGL F n).subgroupOf (levi F n γ)) (fun m hm => ?_) ?_
  · obtain ⟨hm1, hm2⟩ := Subgroup.mem_inf.1 hm
    have hw : σ (h.leviIncl F m) w = w := mem_stabilizerOf.1 (Subgroup.mem_comap.1 hm1)
    have hm2' : ((h.leviToLeviPar F m : leviPar F n β γ) : GL (Fin n) F) ∈ integralGL F n := by
      rw [h.coe_leviToLeviPar]
      exact Subgroup.mem_subgroupOf.1 hm2
    have hc := invSqrtModularLeviPar_of_mem_integralGL (h.leviToLeviPar F m) hm2'
    rw [mem_stabilizerOf, leviJacquetRep_mk, hw, hc, one_smul]
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact ((hσ w).preimage h.continuous_leviIncl).inter
      ((isOpen_integralGL F n).preimage continuous_subtype_val)
end GroundTheory.Automorphic.Parabolic
