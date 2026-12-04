-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.memLocalizedStd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:09:10.669468+00:00
-- url     : https://prove2.me/submissions/9b150537-4880-47d1-b9fb-5d95655365c7

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Theorems.hex_e7.hex_bc.Thm_Formalism_L2_GenusGluing_Gen_idempotentIntegral_holds
import Theorems.hex_9f.hex_e7.Thm_Formalism_L2_GenusGluing_Gen_idempotentDenominator_holds
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3e.hex_ac.Thm_Formalism_UG_P_csGlob_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : MemLocFStd := by
  intro F E _ _ _ _ _ n v z
  have halg : ∀ r : 𝓞 F, algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) r) = algebraMap (𝓞 F) E r :=
    fun r => (IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E r).symm
  constructor
  · rintro ⟨s, hs, hsz⟩
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.1 hs
    have hr' : r ∉ v.asIdeal := hr
    intro i
    obtain ⟨b, hb⟩ := Submodule.mem_one.1 ((Submodule.mem_pi.1 hsz) i (Set.mem_univ i))
    refine idempotentIntegral_holds F E v r hr' _ ?_
    rw [← map_mul]
    have : algebraMap (𝓞 F) E r * z i = algebraMap (𝓞 E) E b := by
      rw [hb, ← halg]
      rfl
    rw [this]
    exact Formalism.UG.CS.incl_int b
  · intro h
    have h' : ∀ i, ∃ r : 𝓞 F, r ∉ v.asIdeal ∧ IsIntegral ℤ (algebraMap (𝓞 F) E r * z i) := by
      intro i
      obtain ⟨r, hr, hm⟩ := idempotentDenominator_holds F E v _ (h i)
      rw [← map_mul] at hm
      exact ⟨r, hr, Formalism.UG.P.csGlob_int _ hm⟩
    choose r hr hint using h'
    refine ⟨algebraMap (𝓞 F) (𝓞 E) (∏ i, r i),
      Submonoid.mem_map_of_mem _ (Submonoid.prod_mem _ (fun i _ => (hr i : r i ∈ v.asIdeal.primeCompl))), ?_⟩
    refine Submodule.mem_pi.2 (fun i _ => Submodule.mem_one.2 ?_)
    obtain ⟨b, hb⟩ : ∃ b : 𝓞 E, algebraMap (𝓞 E) E b = algebraMap (𝓞 F) E (r i) * z i :=
      ⟨⟨_, hint i⟩, rfl⟩
    refine ⟨algebraMap (𝓞 F) (𝓞 E) (∏ j ∈ Finset.univ.erase i, r j) * b, ?_⟩
    show _ = algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) (∏ i, r i)) * z i
    rw [map_mul, hb, halg, halg, ← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i), map_mul]
    ring
end Formalism.L2.GenusGluing.Gen
