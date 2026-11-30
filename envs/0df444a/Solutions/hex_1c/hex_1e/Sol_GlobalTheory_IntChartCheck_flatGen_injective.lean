-- Prove2me | solution 1 for GlobalTheory.IntChartCheck.flatGen_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:20:26.157989+00:00
-- url     : https://prove2.me/submissions/36d7144c-8de7-451c-8570-070dfacc9f46

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective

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
open GlobalTheory GlobalTheory.IntChartCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IntChartCheck
theorem _root_.solution {X X' Y : Scheme.{0}} (L : LB X) (F : X' ⟶ X) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X')) (ε : K → ℤ) (a b : LB.Gen (LB.LinComb L (fun k => φ k ≫ F) ε))
    (h : flatGen L F φ ε a = flatGen L F φ ε b) : a = b := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  congr 1
  funext j
  have h1 := congrFun (congrArg LB.Gen.s h) (fun k _ => j k)
  have hU : LB.wchart (L.pull F) φ (fun k _ => j k) = LB.wchart L (fun k => φ k ≫ F) j := by
    refine le_antisymm (wchart_pull_le L F φ _) ?_
    intro y hy
    refine Set.mem_iInter.2 fun k => Set.mem_iInter.2 fun _ => ?_
    exact Set.mem_iInter.1 hy k
  have h2 := congrArg (res hU.ge) h1
  have key : ∀ u : Γ(Y, LB.wchart L (fun k => φ k ≫ F) j)ˣ,
      res hU.ge (res hU.le u) = u := fun u => by
    ext
    simp only [res, Units.coe_map, MonoidHom.coe_coe, ← CommRingCat.comp_apply, ← Functor.map_comp]
    erw [show ((homOfLE hU.le).op ≫ (homOfLE hU.ge).op) = 𝟙 _ from Subsingleton.elim _ _, Y.presheaf.map_id]
    rfl
  exact (key (a j)).symm.trans (h2.trans (key (b j)))
end GlobalTheory.IntChartCheck
