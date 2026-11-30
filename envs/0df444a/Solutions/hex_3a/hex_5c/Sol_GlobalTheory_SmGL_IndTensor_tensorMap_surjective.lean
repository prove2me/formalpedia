-- Prove2me | solution 1 for GlobalTheory.SmGL.IndTensor.tensorMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:20.331524+00:00
-- url     : https://prove2.me/submissions/5740efc7-b494-44cd-8598-aaa1d400bce7

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
import Theorems.hex_73.hex_c0.Thm_GlobalTheory_SmGL_IndTensor_mem_span_of_fixed
import Theorems.hex_5c.hex_30.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_piTensor
import Theorems.hex_82.hex_0f.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_bump
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_SmGL_IndDual_mem_span_bump
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_45.hex_fd.Thm_GlobalTheory_SmGL_isSmooth_smoothRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.IndDual
open scoped TensorProduct
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.IndTensor
variable {α : Type} [Fintype α] {G V : α → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {P : ∀ i, Subgroup (G i)} (τ : ∀ i, Representation ℂ (P i) (V i))
variable (ρ : Representation ℂ (Subgroup.pi Set.univ P) (⨂[ℂ] i, V i))
  (hρ : ∀ p, ρ p = piTensor τ fun i => ⟨p.1 i, p.2 i trivial⟩)
namespace GlobalTheory.SmGL.IndTensor
theorem _root_.solution [∀ i, T2Space (G i)] (hτ : ∀ i, IsSmooth (τ i)) {K : ∀ i, Subgroup (G i)}
    (hP : ∀ i, IsClosed (P i : Set (G i))) (hK : ∀ i, IsCompact (K i : Set (G i)))
    (hPK : ∀ i (g : G i), ∃ p ∈ P i, ∃ x ∈ K i, g = p * x)
    (hb : ∀ i, ∀ U ∈ nhds (1 : G i), ∃ J : Subgroup (G i), IsOpen (J : Set (G i)) ∧ (J : Set (G i)) ⊆ U ∧
      J ≤ K i ∧ ∀ x ∈ K i, ∀ j ∈ J, x * j * x⁻¹ ∈ J) :
    Function.Surjective (tensorMap τ ρ hρ) := by
  intro f
  have hf : {g | smInd _ ρ g f = f} ∈ nhds (1 : ∀ i, G i) :=
    IsOpen.mem_nhds (isSmooth_smoothRep _ f) (by
      rw [Set.mem_ofPred_eq, map_one, Module.End.one_apply])
  rw [nhds_pi, Filter.mem_pi'] at hf
  obtain ⟨I, U, hU, hUf⟩ := hf
  choose J hJ hJU hle hn using fun i => hb i _ (hU i)
  have hJ' : IsOpen (Subgroup.pi Set.univ J : Set (∀ i, G i)) :=
    isOpen_set_pi Set.finite_univ fun i _ => hJ i
  have h1 := mem_span_bump ρ (K := Subgroup.pi Set.univ K) hJ' (isCompact_univ_pi hK)
    (fun g hg i _ => hle i (hg i trivial)) (fun x hx j hj i _ => hn i _ (hx i trivial) _ (hj i trivial))
    (fun g => by
      choose p hp x hx h using fun i => hPK i (g i)
      exact ⟨p, fun i _ => hp i, x, fun i _ => hx i, funext h⟩) f
    (fun j hj => hUf fun i _ => hJU i (hj i trivial))
  show f ∈ LinearMap.range (tensorMap τ ρ hρ)
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨z, -, w, rfl⟩
  suffices bump ρ hJ' w ∈ LinearMap.range (tensorMap τ ρ hρ) by
    obtain ⟨t, ht⟩ := this
    exact ⟨_, (tensorMap_piTensor τ ρ hρ z⁻¹ t).trans (by rw [ht])⟩
  have h2 := mem_span_of_fixed hτ (H := fun i => (J i).subgroupOf (P i))
    (fun i => (hP i).isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hK i).of_isClosed_subset ((J i).isClosed_of_isOpen (hJ i)) (hle i))) w.1 fun h hh => by
      have := mem_fixed_iff.1 w.2 ⟨fun i => h i, fun i _ => (h i).2⟩ fun i _ => hh i trivial
      rwa [hρ] at this
  let M := ((LinearMap.range (tensorMap τ ρ hρ)).comap (bump ρ hJ')).map (Submodule.subtype _)
  obtain ⟨w', hw', e⟩ : w.1 ∈ M := by
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨_, mem_fixed_iff.2 fun h hh => ?_⟩,
      ⟨_, tensorMap_bump τ ρ hρ hJ hJ' (fun i => ⟨v i, hv i⟩) _ rfl⟩, rfl⟩
    rw [hρ, piTensor_tprod]
    congr 1
    exact funext fun i => mem_fixed_iff.1 (hv i) _ (hh i trivial)
  obtain rfl : w' = w := Subtype.ext e
  exact hw'
end GlobalTheory.SmGL.IndTensor
