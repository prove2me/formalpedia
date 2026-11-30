-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.analyticAt_of_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:37:56.221893+00:00
-- url     : https://prove2.me/submissions/156b7f67-69f4-4c3c-975c-395607958b15

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {e e' : ℕ} {N : Type} [Fintype N] {f : (Fin e → ℂ) → N → ℂ}
    {h : (Fin e' → ℂ) → Fin e → ℂ} {g : (Fin e' → ℂ) → N → ℂ} {y : Fin e' → ℂ} (hf : AnalyticAt ℂ f (h y))
    (hker : (fderiv ℂ f (h y)).ker = ⊥) (hh : ContinuousAt h y) (hg : AnalyticAt ℂ g y)
    (hE : ∀ᶠ y' in 𝓝 y, f (h y') = g y') : AnalyticAt ℂ h y := by
  obtain ⟨l, hl⟩ := (fderiv ℂ f (h y)).toLinearMap.exists_leftInverse_of_injective hker
  let L : (N → ℂ) →L[ℂ] (Fin e → ℂ) := LinearMap.toContinuousLinearMap l
  have hLe : L.comp (fderiv ℂ f (h y)) =
      ((ContinuousLinearEquiv.refl ℂ (Fin e → ℂ) : (Fin e → ℂ) ≃L[ℂ] (Fin e → ℂ)) : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ)) := by
    refine ContinuousLinearMap.ext fun v => ?_
    exact LinearMap.congr_fun hl v
  have hφ : HasStrictFDerivAt (fun x => L (f x))
      ((ContinuousLinearEquiv.refl ℂ (Fin e → ℂ) : (Fin e → ℂ) ≃L[ℂ] (Fin e → ℂ)) : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ))
      (h y) := by
    rw [← hLe]
    exact L.hasStrictFDerivAt.comp _ hf.hasStrictFDerivAt
  let Φ := hφ.toOpenPartialHomeomorph (fun x => L (f x))
  have hΦ : ∀ x, Φ x = L (f x) := fun x => rfl
  have hpS : h y ∈ Φ.source := hφ.mem_toOpenPartialHomeomorph_source
  have hφan : AnalyticAt ℂ Φ (h y) := AnalyticAt.comp (g := L) (f := f) (L.analyticAt _) hf
  have hsymm : AnalyticAt ℂ Φ.symm (Φ (h y)) :=
    Φ.analyticAt_symm' (i := ContinuousLinearEquiv.refl ℂ (Fin e → ℂ)) hpS hφan hφ.hasFDerivAt.fderiv
  have h1 : AnalyticAt ℂ (fun y' => L (g y')) y := AnalyticAt.comp (g := L) (f := g) (L.analyticAt _) hg
  have h2 : Φ (h y) = L (g y) := by rw [hΦ, hE.self_of_nhds]
  rw [h2] at hsymm
  refine (AnalyticAt.comp (g := Φ.symm) (f := fun y' => L (g y')) hsymm h1).congr ?_
  filter_upwards [hE, hh (Φ.open_source.mem_nhds hpS)] with y' h3 h4
  simp only [Function.comp_apply]
  rw [← h3, ← hΦ, Φ.left_inv h4]
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
