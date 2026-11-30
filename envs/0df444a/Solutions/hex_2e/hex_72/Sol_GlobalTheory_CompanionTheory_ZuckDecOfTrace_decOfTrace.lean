-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZuckDecOfTrace.decOfTrace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:34:05.064314+00:00
-- url     : https://prove2.me/submissions/768b8ceb-6451-444d-890c-8112622dc93b

import Mathlib
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_66.hex_24.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfTrace
import Theorems.hex_c8.hex_87.Thm_GlobalTheory_CompanionTheory_ZuckDecOfTrace_exists_basis
import Theorems.hex_16.hex_c0.Thm_GlobalTheory_CompanionTheory_ZuckDecOfTrace_exists_trace
import Theorems.hex_a0.hex_34.Thm_GlobalTheory_CompanionTheory_ZuckDecOfTrace_dec_of_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckDecOfTrace
universe u
variable {O : Type u} {N : O → Type} [∀ o, AddCommGroup (N o)] [∀ o, Module ℂ (N o)]
  {Hom : ∀ a b, (N a →ₗ[ℂ] N b) → Prop}
namespace GlobalTheory.CompanionTheory.ZuckDecOfTrace
theorem _root_.solution : DecOfTrace := by
  intro O N _ _ Hom hc P _ T hT κ _ par X Z io₁ io₂ pr₁ pr₂ hd₁ hd₂ Φ Φ₁ Φ₂ a b cs α β h₁ h₂ hΦ j q hj hq
    hqj hβ hrel I _ e he hone hzero
  have key : ∀ ν, Module.Finite ℂ (homSub hc (T ν) Z) ∧
      β * (Module.finrank ℂ (homSub hc (T ν) Z) : ℂ) =
        ∑ k ∈ univ.filter (fun k => par k = ν), (a k + b k + α - cs ν) := by
    intro ν
    obtain ⟨bs, -⟩ := exists_basis hc hT hd₁ ν
    haveI : Module.Finite ℂ (homSub hc (T ν) X) := Module.Finite.of_basis bs
    have hid : post hc (T ν) q hq ∘ₗ post hc (T ν) j hj = LinearMap.id := by
      ext w x
      exact LinearMap.congr_fun hqj (w.1 x)
    haveI hfin : Module.Finite ℂ (homSub hc (T ν) Z) :=
      Module.Finite.of_surjective (post hc (T ν) q hq) fun w =>
        ⟨post hc (T ν) j hj w, LinearMap.congr_fun hid w⟩
    refine ⟨hfin, ?_⟩
    obtain ⟨F₁, hF₁, t₁⟩ := exists_trace hc hT hd₁ ν Φ₁ a h₁
    obtain ⟨F₂, hF₂, t₂⟩ := exists_trace hc hT hd₂ ν Φ₂ b h₂
    obtain ⟨F₃, hF₃, t₃⟩ := exists_trace hc hT hd₁ ν ((α - cs ν) • LinearMap.id) (fun _ => α - cs ν)
      (fun k => by ext x; simp)
    have hA : β • (post hc (T ν) j hj ∘ₗ post hc (T ν) q hq) = F₁ + F₂ + F₃ := by
      ext w x
      have e1 : Φ (w.1 x) = cs ν • w.1 x := LinearMap.congr_fun (hΦ ν w.1 w.2) x
      rw [hrel] at e1
      simp only [LinearMap.add_apply, Submodule.coe_add, hF₁, hF₂, hF₃, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sub_apply] at e1 ⊢
      show β • j (q (w.1 x)) = _
      rw [sub_smul, ← e1]
      abel
    have ht := congrArg (LinearMap.trace ℂ _) hA
    rw [map_smul, LinearMap.trace_comp_comm', hid, LinearMap.trace_id, map_add, map_add, t₁, t₂, t₃,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, smul_eq_mul] at ht
    rw [ht]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hgen : ∀ i, ∃ g : homSub hc (T (e i)) Z, g ≠ 0 ∧ ∀ w, ∃ c : ℂ, c • g = w := by
    intro i
    have h := (key (e i)).2
    rw [hone i] at h
    have h' : (Module.finrank ℂ (homSub hc (T (e i)) Z) : ℂ) = 1 :=
      mul_left_cancel₀ hβ (by rw [h, mul_one])
    exact finrank_eq_one_iff'.1 (by exact_mod_cast h')
  choose g hg0 hg using hgen
  refine dec_of_gen hc hT hd₁ hj hq hqj he g hg0 hg fun ν hν w => ?_
  obtain ⟨hfin, h⟩ := key ν
  rw [hzero ν hν] at h
  have h' : Module.finrank ℂ (homSub hc (T ν) Z) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h).resolve_left hβ
  exact finrank_zero_iff_forall_zero.1 h' w
end GlobalTheory.CompanionTheory.ZuckDecOfTrace
