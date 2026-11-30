-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Alg.Iso2.iso_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:46.573526+00:00
-- url     : https://prove2.me/submissions/f8295af6-6bc8-4f17-9b84-85f376186176

import Definitions.hex_d0.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_IsoOfTrace
import Definitions.hex_ac.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_TraceAlgebra_RestrictionHomomorphisms_ResHomApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Alg PositivityTheory.RgUd.T.Alg.Iso2
variable {k : Type} [Field k] [CharZero k]
namespace PositivityTheory.RgUd.T.Alg.Iso2
theorem _root_.solution {K W W' : Type} [Field K] [Algebra k K] [FiniteDimensional k K]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
    (σ : K →ₐ[k] Module.End k W) (σ' : K →ₐ[k] Module.End k W') (h : finrank k W = finrank k W') :
    ∃ φ : W ≃ₗ[k] W', ∀ c w, φ (σ c w) = σ' c (φ w) := by
  classical
  letI : Module K W := Module.compHom W σ.toRingHom
  letI : Module K W' := Module.compHom W' σ'.toRingHom
  haveI : IsScalarTower k K W := ⟨fun a c w => by
    show σ (a • c) w = a • σ c w
    rw [map_smul]
    rfl⟩
  haveI : IsScalarTower k K W' := ⟨fun a c w => by
    show σ' (a • c) w = a • σ' c w
    rw [map_smul]
    rfl⟩
  haveI : FiniteDimensional K W := Module.Finite.of_restrictScalars_finite k K W
  haveI : FiniteDimensional K W' := Module.Finite.of_restrictScalars_finite k K W'
  have hK : 0 < finrank k K := Module.finrank_pos
  have h2 : finrank K W = finrank K W' := by
    apply Nat.eq_of_mul_eq_mul_left hK
    rw [Module.finrank_mul_finrank, Module.finrank_mul_finrank, h]
  let ψ : W ≃ₗ[K] W' := LinearEquiv.ofFinrankEq W W' h2
  refine ⟨ψ.restrictScalars k, fun c w => ?_⟩
  exact ψ.map_smul c w
end PositivityTheory.RgUd.T.Alg.Iso2
