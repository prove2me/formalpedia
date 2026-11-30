-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Basis.linearIndependent_of_span_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:49:11.18969+00:00
-- url     : https://prove2.me/submissions/9d06a4c3-e0a0-4319-b87f-d4e7efacb1e4

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis
namespace GlobalTheory.CompanionTheory.Ar.Basis
theorem _root_.solution {R M ι : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Fintype ι] (e : ι → M)
    (hs : Submodule.span R (Set.range e) = ⊤) (hc : Fintype.card ι = Module.finrank R M) :
    LinearIndependent R e := by
  classical
  let f : (ι → R) →ₗ[R] M := Fintype.linearCombination R e
  have hr : LinearMap.range f = ⊤ := by
    rw [Fintype.range_linearCombination, hs]
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker f)
  rw [f.quotKerEquivRange.finrank_eq, hr, finrank_top, Module.finrank_pi, hc] at h1
  have h0 : Module.finrank R (LinearMap.ker f) = 0 := by omega
  have hk : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, ha, hax⟩ := Module.finrank_eq_zero_iff.1 h0 ⟨x, hx⟩
    have h2 : a • x = 0 := congrArg Subtype.val hax
    exact (smul_eq_zero.1 h2).resolve_left ha
  refine Fintype.linearIndependent_iff.2 fun c hcz i => ?_
  have hmem : c ∈ LinearMap.ker f := by
    simpa [f, Fintype.linearCombination_apply] using hcz
  rw [hk, Submodule.mem_bot] at hmem
  exact congrFun hmem i
end GlobalTheory.CompanionTheory.Ar.Basis
