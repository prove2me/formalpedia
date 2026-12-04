-- Prove2me | solution 1 for GlobalTheory.FactorDepth.detDepth_le_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:29:33.314234+00:00
-- url     : https://prove2.me/submissions/08e6dd9a-0abc-4ce7-b2b2-670f54cbdbc5

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_42.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Theorems.hex_2d.hex_cb.Thm_GlobalTheory_FactorDepth_detDepth_le_of_transF
import Theorems.hex_2e.hex_62.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpUniqLoc_law
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_T_formal_biextensions_related_of_triple_map_over_id
import Theorems.hex_61.hex_be.Thm_GlobalTheory_T_pushChartAlt
import Theorems.hex_69.hex_6c.Thm_GlobalTheory_T_universalJetCoordinates_dim_unique
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv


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
open GlobalTheory GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp GlobalTheory.CharDepth ReciprocityTheory.PGsh GlobalTheory.FGDepth GlobalTheory.LawLog
namespace GlobalTheory.FactorDepth
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    [StarRing (𝓞 E)] (hs : ∀ a : 𝓞 E, star a = H.bar a)
    (V : Type) [CommRing V] [IsLocalRing V] (t t' : SAB H (Sp V)) (n : SABMap t t' (𝟙 (Sp V)))
    (hsurj : Function.Surjective (t'.G ⊗ t'.G).hom.appTop.hom) (d d' : ℕ)
    (B : FB V d (𝓞 E)) (B' : FB V d' (𝓞 E))
    (tg : Fin d → (Sp (DualNumber V) ⟶ t.G.left)) (tg' : Fin d' → (Sp (DualNumber V) ⟶ t'.G.left))
    (uv : Fin d → Fin d → V) (uv' : Fin d' → Fin d' → V)
    (x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G) (x' : ∀ m, jOG (𝟙 (Sp V)) d' m 1 ⟶ t'.G)
    (e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m) (e' : ∀ m, FrTyG t' (𝟙 (Sp V)) d' x' m)
    (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uv x)
    (hc' : IsChartG t' (𝟙 (Sp V)) d' B'.G.F B'.A.act tg' uv' x')
    (hu : GlobalTheory.PowGerm.IsUnivJ t.G (Fin 1 × Fin d) x) (hu' : GlobalTheory.PowGerm.IsUnivJ t'.G (Fin 1 × Fin d') x')
    (hf : IsFrameG t (𝟙 (Sp V)) d x B.G.F B.A.act B.ph1 B.ph2 B.sy B.ad e)
    (hf' : IsFrameG t' (𝟙 (Sp V)) d' x' B'.G.F B'.A.act B'.ph1 B'.ph2 B'.sy B'.ad e')
    {i : ℕ} (u : Fin i → Fin d → V) (u' : Fin i → Fin d' → V)
    (w : Fin i → (Sp (DualNumber V) ⟶ t.G.left))
    (hw : ∀ ℓ, IsCombAtG t (𝟙 (Sp V)) (dirs x) (u ℓ) (w ℓ))
    (hw' : ∀ ℓ, IsCombAtG t' (𝟙 (Sp V)) (dirs x') (u' ℓ) (w ℓ ≫ n.φ))
    {C : Type} [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (j : V →+* C) (hj : ∀ r, IsIntV v (j r))
    (L : FGLaw C d) (L' : FGLaw C d') (hL : ∀ a, L.F a = MvPowerSeries.map j (B.G.F a))
    (hL' : ∀ a, L'.F a = MvPowerSeries.map j (B'.G.F a))
    (hI : ∀ a, MvIsInt v (MvPowerSeries.subst (twoVars C d) (L.F a)))
    (hI' : ∀ a, MvIsInt v (MvPowerSeries.subst (twoVars C d') (L'.F a))) (k : ℕ) :
    detDepth (logFGLOf v L' hI') (fun a e => j (u' a e)) k ≤ detDepth (logFGLOf v L hI) (fun a e => j (u a e)) k := by
  have hd : d = d' := by
    obtain ⟨x'', -, h2, -⟩ := GlobalTheory.T.pushChartAlt E H V t t' n d x
    exact GlobalTheory.T.universalJetCoordinates_dim_unique V t'.G d d' x'' x' (h2 hu) hu'
  subst hd
  obtain ⟨φ, φi, hJ, hdir⟩ := GlobalTheory.T.formal_biextensions_related_of_triple_map_over_id E H hs V t t' n hsurj d B B' (Fin d) (Fin d) tg tg' uv uv' x x' e e'
    hc hc' hu hu' hf hf'
  obtain ⟨ε, hε⟩ := hJ 0
  exact detDepth_le_of_transF v j hj _ _ B.G.const φ φi hε.inv hε.law L L' hL hL' hI hI' u u'
    (fun a => hdir _ _ _ (hw a) (hw' a)) k
end GlobalTheory.FactorDepth
