-- Prove2me | solution 1 for GlobalTheory.FrameSym.corr_sym_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:10:27.654298+00:00
-- url     : https://prove2.me/submissions/67280ecb-5097-4df2-a222-5cba7d5802b8

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
import Theorems.hex_0b.hex_a7.Thm_GlobalTheory_FrameSym_val_tie
import Theorems.hex_db.hex_d0.Thm_GlobalTheory_FrameSym_val_scale
import Theorems.hex_fa.hex_5d.Thm_GlobalTheory_FrameSym_good_exists
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
open GlobalTheory GlobalTheory.FrameSym
variable {X X' Y : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K K₁ : Type} [Fintype K] [Fintype K₁]
namespace GlobalTheory.FrameSym
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (w : LB.Iso L' (L.pull F)) (φ' : K → (Y ⟶ X')) (ε : K → ℤ)
    (a : LB.Gen (LB.LinComb L' φ' ε)) (c : LB.Gen (LB.LinComb L (fun k => φ' k ≫ F) ε))
    (hm : LB.Gen.Maps (LB.linCombIso w φ' ε) a (flatGen L F φ' ε c))
    (φ : K₁ → (Y ⟶ X)) (ε₁ : K₁ → ℤ) (e : LB.Gen (LB.LinComb L φ ε₁)) (hc : LB.Gen.Corr L _ _ _ _ c e)
    (s : Y ⟶ Y) (hs : FormEq φ' ε (fun k => s ≫ φ' k) ε) (u : Γ(Y, ⊤)ˣ) :
    LB.Gen.Corr L _ _ _ _ e (scale _ _ u (LB.pullGen L φ ε₁ e s)) ↔
      LB.Gen.Corr L' _ _ _ _ a (scale _ _ u (LB.pullGen L' φ' ε a s)) := by
  have key : ∀ (y : Y) J J', Good L y J → Good L' y J' →
      (val e (𝟙 Y) y J = val (scale _ _ u (LB.pullGen L φ ε₁ e s)) (𝟙 Y) y J ↔
        val a (𝟙 Y) y J' = val (scale _ _ u (LB.pullGen L' φ' ε a s)) (𝟙 Y) y J') := by
    intro y J J' hJ hJ'
    rw [val_scale _ _ _ _ hJ, val_scale _ _ _ _ hJ', val_pull hJ, val_pull hJ', ← val_corr hJ hc, ← val_corr hJ hc,
      val_tie w φ' ε a c hm _ y hJ hJ', val_tie w φ' ε a c hm _ y hJ hJ']
    have h := hs _ (fun ψ => gw w ψ y (J (ψ ≫ F)) (J' ψ))
    simp only [Category.id_comp]
    rw [← h, mul_left_comm, mul_right_inj]
  constructor
  · intro h
    refine corr_of_val hL' fun y J' hJ' => ?_
    obtain ⟨J, hJ⟩ := good_exists hL y
    exact (key y J J' hJ hJ').1 (val_corr hJ h _)
  · intro h
    refine corr_of_val hL fun y J hJ => ?_
    obtain ⟨J', hJ'⟩ := good_exists hL' y
    exact (key y J J' hJ hJ').2 (val_corr hJ' h _)
end GlobalTheory.FrameSym
