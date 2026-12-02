-- Prove2me | solution 1 for PositivityTheory.HtPt.Qam.CoreP.sum_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:09:01.875099+00:00
-- url     : https://prove2.me/submissions/60c9085e-6978-41ba-8bf7-69b844973a36

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_61.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArtinSchreierCocycleRootStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleCocyclePullbackTransformStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TruncatedExpansionPthPowerCoeffStatement
import Definitions.hex_cf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
import Definitions.hex_b9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUniqueStatement
import Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Qam PositivityTheory.HtPt.Qam.CoreP
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
namespace PositivityTheory.HtPt.Qam.CoreP
theorem _root_.solution (m : ℕ) {Y' : Scheme.{0}} (g : Y' ⟶ Ym G x m) (π' : Y' ⟶ pullback G.hom x)
    (e : g ≫ prZ G x m = π') (δ' : Γ(Y', ⊤)) (eδ : (g.appTop).hom (dlt G x m) = δ')
    (W : (pullback G.hom x).Opens) (V' : Y'.Opens) (hV : V' ≤ g ⁻¹ᵁ (prZ G x m ⁻¹ᵁ W)) (hV' : V' ≤ π' ⁻¹ᵁ W)
    (c : Fin (m + 1) → Γ(pullback G.hom x, W)) :
    (g.appLE (prZ G x m ⁻¹ᵁ W) V' hV).hom (∑ i, ((prZ G x m).app W).hom (c i) * dltOn G x m _ ^ (i : ℕ)) =
      ∑ i, (π'.appLE W V' hV').hom (c i) * ((Y'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op).hom δ') ^ (i : ℕ) := by
  subst e
  subst eδ
  have e1 : ∀ i, (g.appLE (prZ G x m ⁻¹ᵁ W) V' hV).hom (((prZ G x m).app W).hom (c i)) =
      ((g ≫ prZ G x m).appLE W V' hV').hom (c i) := by
    intro i
    have := Scheme.Hom.appLE_comp_appLE g (prZ G x m) W _ V' (le_refl _) hV
    rw [← Scheme.Hom.app_eq_appLE] at this
    exact congrArg (fun q => q.hom (c i)) this
  have e2 : (g.appLE (prZ G x m ⁻¹ᵁ W) V' hV).hom (dltOn G x m _) =
      (Y'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op).hom ((g.appTop).hom (dlt G x m)) := by
    have h1 := Scheme.Hom.map_appLE g hV (homOfLE (le_top : prZ G x m ⁻¹ᵁ W ≤ ⊤)).op
    exact congrArg (fun q => q.hom (dlt G x m)) h1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, e1, e2]
end PositivityTheory.HtPt.Qam.CoreP
