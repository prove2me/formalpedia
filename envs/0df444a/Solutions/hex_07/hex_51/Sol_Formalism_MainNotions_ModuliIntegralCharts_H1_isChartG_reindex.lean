-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.isChartG_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:26:53.815574+00:00
-- url     : https://prove2.me/submissions/e4bc5976-f14d-4e08-8a4b-e92947808fb4

import Definitions.hex_76.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartTransportSt
import Definitions.hex_07.hex_16.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartSt
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_8d.hex_84.Thm_Formalism_L2_Pj_SaturatedCharts_chartTan_of
import Theorems.hex_a4.hex_fe.Thm_Formalism_L2_Pj_SaturatedCharts_combAt_of_prodPts
import Theorems.hex_2d.hex_03.Thm_Formalism_L2_Pj_SaturatedCharts_fst_comp_jetTan
import Theorems.hex_5a.hex_59.Thm_Formalism_L2_Pj_SaturatedCharts_prodPts_of_combAt
import Theorems.hex_bf.hex_ec.Thm_Formalism_L2_Pj_SaturatedCharts_tanAt_of
import Theorems.hex_24.hex_8b.Thm_P2M_Formalism_L2_Pj_SaturatedCharts_isTan_iff__d04a1e6c1c1d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.L2.Pj.SaturatedCharts (toT prodPts_of_combAt combAt_of_prodPts chartTan_of tanAt_of isTan_iff' fst_comp_jetTan)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}}
namespace Formalism.MainNotions.ModuliIntegralCharts.H1
theorem _root_.solution (t : SAB H X0) {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) (d : ℕ) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (F : Fin d → MvPowerSeries (Fin 2 × Fin d) S)
    (act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S) (tg : κ → (Sp (DualNumber S) ⟶ t.G.left))
    (uvec : κ → Fin d → S) (x : ∀ m, jOG x0 d m 1 ⟶ t.G) (h : IsChartG t x0 d F act tg uvec x) (e : κ' ≃ κ) :
    IsChartG t x0 d F act (fun ℓ => tg (e ℓ)) (fun ℓ => uvec (e ℓ)) x where
  zero := h.zero
  trunc := h.trunc
  law := h.law
  act := h.act
  tan := fun ℓ => h.tan (e ℓ)
  basis := fun v => by
    obtain ⟨b, hb, hbu⟩ := h.basis v
    refine ⟨fun ℓ => b (e ℓ), fun j => ?_, fun a ha => ?_⟩
    · rw [← hb j]
      exact Equiv.sum_comp e (fun ℓ => b ℓ * uvec ℓ j)
    · have h1 : (fun ℓ => a (e.symm ℓ)) = b := hbu _ fun j => by
        rw [← ha j, ← Equiv.sum_comp e (fun ℓ => a (e.symm ℓ) * uvec ℓ j)]
        simp only [Equiv.symm_apply_apply]
      funext ℓ
      rw [← h1]
      simp only [Equiv.symm_apply_apply]
end Formalism.MainNotions.ModuliIntegralCharts.H1
