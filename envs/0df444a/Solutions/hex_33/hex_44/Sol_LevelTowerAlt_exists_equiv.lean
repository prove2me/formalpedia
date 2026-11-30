-- Prove2me | solution 1 for LevelTowerAlt.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:45:54.835867+00:00
-- url     : https://prove2.me/submissions/fb88a0c4-4dc3-4e82-8c32-fcebd7c796ea

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Definitions.hex_1d.hex_c3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeIsometryTransport
import Theorems.hex_3b.hex_18.Thm_LevelTowerAlt_precomp_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g g' : ℕ} {Λ Λ' : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] [AddCommGroup Λ'] [Module (𝓞 E) Λ'] {Ψ : Type} [Fintype Ψ]
  (R : RiemLat E g Λ) (R' : RiemLat E g' Λ') (φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ))
namespace LevelTowerAlt
theorem _root_.solution (h1 : φ '' Set.range R.P = Set.range R'.P) (h3 : ∀ a x, φ (R.B a x) = R'.B a (φ x)) :
    ∃ α : Λ ≃ₗ[𝓞 E] Λ', ∀ v, R'.P (α v) = φ (R.P v) := by
  have h4 : ∀ v, ∃ v', R'.P v' = φ (R.P v) := fun v => by
    have h : φ (R.P v) ∈ Set.range R'.P := h1 ▸ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact h
  choose f hf using h4
  let α : Λ →ₗ[𝓞 E] Λ' :=
    { toFun := f
      map_add' := fun v w => precomp_injective R' (by rw [map_add, hf, hf, hf, map_add, map_add])
      map_smul' := fun a v => precomp_injective R' (by rw [RingHom.id_apply, R'.act, hf, hf, R.act, h3]) }
  refine ⟨LinearEquiv.ofBijective α ⟨fun v w h => ?_, fun v' => ?_⟩, hf⟩
  · have h' : f v = f w := h
    exact precomp_injective R (φ.injective (by rw [← hf, ← hf, h']))
  · have h : R'.P v' ∈ φ '' Set.range R.P := h1.symm ▸ ⟨v', rfl⟩
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h
    exact ⟨v, precomp_injective R' ((hf v).trans hv)⟩
end LevelTowerAlt
