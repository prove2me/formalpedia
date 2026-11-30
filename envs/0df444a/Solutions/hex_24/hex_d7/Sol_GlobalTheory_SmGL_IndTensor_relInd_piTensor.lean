-- Prove2me | solution 1 for GlobalTheory.SmGL.IndTensor.relInd_piTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:19:46.647174+00:00
-- url     : https://prove2.me/submissions/22afe699-1a8c-4afb-ae15-0291f3300ce5

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_a5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalisedInductionProductParabolicPiTensor
import Theorems.hex_5c.hex_30.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_piTensor
import Theorems.hex_71.hex_0d.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_injective
import Theorems.hex_3a.hex_5c.Thm_GlobalTheory_SmGL_IndTensor_tensorMap_surjective
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_ee.hex_59.Thm_GlobalTheory_SmGL_LeviInt_levi_integral_facts
import Theorems.hex_0e.hex_7a.Thm_GlobalTheory_SmGL_exists_open_normalised_subgroup_subset
import Theorems.hex_d8.hex_a8.Thm_GlobalTheory_SmGL_isSmoothChar_deltaHalf
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field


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
namespace GlobalTheory.SmGL.IndTensor
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (α β : Type) [Fintype α] [Fintype β] [LinearOrder β] (m : α → Type) [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] (c : α → β → Type) [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] (f : ∀ i, (Σ j, c i j) ≃ m i) (Z : α → Type) [∀ i, AddCommGroup (Z i)] [∀ i, Module ℂ (Z i)] (σ : ∀ i, Representation ℂ (GlobalTheory.SmGL.Levi k (c i)) (Z i)), (∀ i, GlobalTheory.PRep.IsSmooth (σ i)) → Nonempty ((GlobalTheory.SmGL.relInd f (GlobalTheory.SmGL.piTensor σ)).Equiv (GlobalTheory.SmGL.piTensor fun i => GlobalTheory.SmGL.parInd (f i) (σ i))) := by
  intro k _ _ _ _ α β _ _ _ m _ _ c _ _ f Z _ _ σ hσ
  obtain ⟨_, _⟩ := SplitWeil.Model.secondCountable_and_t2_local_field (k := k)
  have facts := fun i => GlobalTheory.SmGL.LeviInt.levi_integral_facts k β (m i) (c i) (f i)
  let τ : ∀ i, Representation ℂ (parab k (f i)) (Z i) := fun i =>
    (twist (σ i) (deltaHalf k (c i))).comp (leviProj k (f i))
  let ρ : Representation ℂ (Subgroup.pi Set.univ fun i => parab k (f i)) (⨂[ℂ] i, Z i) :=
    (twist (piTensor σ) (relDeltaHalf k c)).comp (relProj k f)
  have hρ : ∀ p, ρ p = piTensor τ fun i => ⟨p.1 i, p.2 i trivial⟩ := by
    intro p
    ext v
    show (relDeltaHalf k c (relProj k f p) : ℂ) • piTensor σ (relProj k f p) (PiTensorProduct.tprod ℂ v) =
      piTensor τ _ (PiTensorProduct.tprod ℂ v)
    rw [piTensor_tprod, piTensor_tprod, relDeltaHalf_apply, Units.coe_prod, ← MultilinearMap.map_smul_univ]
    rfl
  have hbij : Function.Bijective (tensorMap τ ρ hρ) := ⟨tensorMap_injective τ ρ hρ,
    tensorMap_surjective τ ρ hρ (K := fun i => KO k (m i))
      (fun i => isSmooth_comp (isSmooth_twist (hσ i) (isSmoothChar_deltaHalf k)) _ (facts i).2.2.2.2.2.1)
      (fun i => (facts i).2.2.2.2.2.2.1) (fun _ => SplitFlip.isCompact_KO)
      (fun i => (facts i).2.2.2.2.2.2.2.2) fun i => exists_open_normalised_subgroup_subset k (m i)⟩
  let E : (piTensor fun i => parInd (f i) (σ i)).Equiv (relInd f (piTensor σ)) :=
    .mk (LinearEquiv.ofBijective (tensorMap τ ρ hρ) hbij) fun g =>
      LinearMap.ext fun t => tensorMap_piTensor τ ρ hρ g t
  exact ⟨E.symm⟩
end GlobalTheory.SmGL.IndTensor
