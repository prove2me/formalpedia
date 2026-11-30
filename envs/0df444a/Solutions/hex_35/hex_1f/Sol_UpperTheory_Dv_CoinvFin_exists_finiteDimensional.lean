-- Prove2me | solution 1 for UpperTheory.Dv.CoinvFin.exists_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:52.237777+00:00
-- url     : https://prove2.me/submissions/51299747-18fb-45c0-8ecd-15f2a82b9baa

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_09.hex_18.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CoinvFin
import Theorems.hex_90.hex_a6.Thm_UpperTheory_Dv_CoinvFin_mem_fixed
import Theorems.hex_62.hex_2e.Thm_UpperTheory_Dv_CoinvFin_av_fixed
import Theorems.hex_3d.hex_3d.Thm_UpperTheory_Dv_CoinvFin_finite_quot
import Theorems.hex_3b.hex_d8.Thm_UpperTheory_Dv_CoinvFin_mem_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Topology Filter
open UpperTheory UpperTheory.Dv UpperTheory.Dv.CoinvFin
namespace UpperTheory.Dv.CoinvFin
theorem _root_.solution {G₁ G₂ V S X J : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup X] [Module ℂ X] [Finite J]
    (π : Representation ℂ G₂ V) (ω₁ : Representation ℂ G₁ S) (ω₂ : Representation ℂ G₂ S) (ζ : Representation ℂ G₁ X)
    (b : V →ₗ[ℂ] S →ₗ⋆[ℂ] X) (D : J → Submodule ℂ S) (hπ : IsAdmissible π)
    (hD : ∀ j g, ∀ Ψ ∈ D j, ω₁ g Ψ ∈ D j) (eq1 : ∀ g u Ψ, ζ g (b u Ψ) = b u (ω₁ g Ψ))
    (eq2 : ∀ h u Ψ, b (π h u) (ω₂ h Ψ) = b u Ψ)
    (sm1 : ∀ j, ∀ Ψ ∈ D j, IsOpen (stab ω₁ Ψ : Set G₁)) (sm2 : ∀ j, ∀ Ψ ∈ D j, IsOpen (stab ω₂ Ψ : Set G₂))
    (K₂ : Subgroup G₂) (o₂ : IsOpen (K₂ : Set G₂)) (c₂ : IsCompact (K₂ : Set G₂)) (K : Subgroup G₁) (c : IsCompact (K : Set G₁))
    (hgen : ∀ j, ∃ A : Set S, A.Finite ∧ (∀ a ∈ A, a ∈ D j) ∧
      ∀ Ψ ∈ D j, (∀ k ∈ K, ω₁ k Ψ = Ψ) → Ψ ∈ Submodule.span ℂ {x | ∃ a ∈ A, ∃ h, x = ω₂ h a}) :
    ∃ W₀ : Submodule ℂ X, FiniteDimensional ℂ W₀ ∧
      ∀ φ ∈ Submodule.span ℂ {y | ∃ j u, ∃ Ψ ∈ D j, y = b u Ψ}, (∀ k ∈ K, ζ k φ = φ) → φ ∈ W₀ := by
  choose A hAf hAD hA using hgen
  haveI : ∀ j, Finite (A j) := fun j => hAf j
  have hc : ∀ j (a : A j), IsCompact ((K₂ ⊓ stab ω₂ a.1 : Subgroup G₂) : Set G₂) := fun j a =>
    c₂.inter_right ((stab ω₂ a.1).isClosed_of_isOpen (sm2 j _ (hAD j _ a.2)))
  haveI : ∀ j (a : A j), FiniteDimensional ℂ (fixed π (K₂ ⊓ stab ω₂ a.1)) := fun j a =>
    hπ.2 _ (o₂.inter (sm2 j _ (hAD j _ a.2))) (hc j a)
  let W₀ : Submodule ℂ X := ⨆ j, ⨆ a : A j, (fixed π (K₂ ⊓ stab ω₂ a.1)).map (b.flip a.1)
  have h1 : ∀ j (a : A j) u, b u a.1 ∈ W₀ := by
    intro j a u
    haveI := finite_quot (K' := stab π u) (hc j a) (hπ.1 u)
    letI := Fintype.ofFinite ((K₂ ⊓ stab ω₂ a.1 : Subgroup G₂) ⧸ (stab π u).subgroupOf (K₂ ⊓ stab ω₂ a.1))
    have h2 : b (av π (K₂ ⊓ stab ω₂ a.1) (stab π u) u) a.1 ∈ W₀ :=
      Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem a ⟨_, mem_fixed.2 (av_fixed π _ _ le_rfl), rfl⟩)
    have h3 : ∀ k ∈ K₂ ⊓ stab ω₂ a.1, b (π k u) a.1 = b u a.1 := fun k hk => by
      rw [← eq2 k u, show ω₂ k a.1 = a.1 from hk.2]
    rw [av, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun q _ => h3 _ (q.out).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, Finset.card_univ] at h2
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)).1 h2
  refine ⟨W₀, inferInstance, fun φ hφ hfix => mem_of_span ζ c _ W₀ ?_ hφ hfix⟩
  rintro _ ⟨j, u, Ψ, hΨ, rfl⟩
  refine ⟨stab ω₁ Ψ, sm1 j Ψ hΨ, fun K' h _ => ?_⟩
  have h4 : av ζ K K' (b u Ψ) = b u (av ω₁ K K' Ψ) := by simp only [av, eq1, map_sum]
  rw [h4]
  refine (Submodule.span_le (p := W₀.comap (b u))).2 ?_
    (hA j _ (Submodule.sum_mem _ fun q _ => hD j _ _ hΨ) (av_fixed ω₁ K K' h))
  rintro _ ⟨a, ha, g, rfl⟩
  have h5 := eq2 g (π g⁻¹ u) a
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h5
  show b u (ω₂ g a) ∈ W₀
  rw [h5]
  exact h1 j ⟨a, ha⟩ _
end UpperTheory.Dv.CoinvFin
