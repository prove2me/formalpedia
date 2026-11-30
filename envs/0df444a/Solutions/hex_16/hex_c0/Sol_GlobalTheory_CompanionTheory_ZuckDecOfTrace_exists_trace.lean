-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZuckDecOfTrace.exists_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:12:42.001067+00:00
-- url     : https://prove2.me/submissions/e66e30f5-b1ee-48dc-b11b-a365f49494d7

import Mathlib
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_66.hex_24.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfTrace
import Theorems.hex_c8.hex_87.Thm_GlobalTheory_CompanionTheory_ZuckDecOfTrace_exists_basis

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
theorem _root_.solution (hc : IsLinCat N Hom) {P : Type} [DecidableEq P] {T : P → O} (hT : IsSimpleFam Hom T)
    {κ : Type} [Fintype κ] {par : κ → P} {X : O} {io : ∀ k, N (T (par k)) →ₗ[ℂ] N X}
    {pr : ∀ k, N X →ₗ[ℂ] N (T (par k))} (hd : IsDec Hom X (fun k => T (par k)) io pr) (ν : P)
    (Φ : Module.End ℂ (N X)) (a : κ → ℂ) (h : ∀ k, Φ ∘ₗ io k = a k • io k) :
    ∃ F : Module.End ℂ (homSub hc (T ν) X), (∀ w, (F w).1 = Φ ∘ₗ w.1) ∧
      LinearMap.trace ℂ _ F = ∑ k ∈ univ.filter (fun k => par k = ν), a k := by
  classical
  obtain ⟨b, hb⟩ := exists_basis hc hT hd ν
  refine ⟨b.constr ℂ fun k => a k.1 • b k, ?_, ?_⟩
  · have : (homSub hc (T ν) X).subtype ∘ₗ (b.constr ℂ fun k => a k.1 • b k) =
        (LinearMap.llcomp ℂ _ _ _ Φ) ∘ₗ (homSub hc (T ν) X).subtype := by
      refine b.ext fun k => ?_
      obtain ⟨θ, hθ⟩ := hb k
      simp only [LinearMap.comp_apply, Module.Basis.constr_basis, Submodule.subtype_apply,
        Submodule.coe_smul, LinearMap.llcomp_apply', hθ]
      rw [← LinearMap.comp_assoc, h, LinearMap.smul_comp]
    intro w
    exact LinearMap.congr_fun this w
  · rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace,
      Finset.sum_subtype (univ.filter fun k => par k = ν) (p := fun k => par k = ν) (by simp)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [LinearMap.toMatrix_apply]
end GlobalTheory.CompanionTheory.ZuckDecOfTrace
