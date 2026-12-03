-- Prove2me | Definitions.hex_5c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TranslateDivAdditive
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TranslateDivAdditive
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:52:33.234827+00:00
-- url     : https://prove2.me/theorems/5c5b053c-6059-5ea6-8a9e-d8b69f6275bb
-- title:
--   Translate Div Additive
-- statement:
--   Definitions and structural lemmas for Translate Div Additive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/TranslateDivAdditive.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.TranslateAdditive
noncomputable def chartPullTw {X Y : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (ε : K → ℤ)
    {φ₀ φ₁ φ₂ : K → (Y ⟶ X)} {A₀ A₁ A₂ : LB Y} (a₀ : ChartPull A₀ (LB.LinComb L φ₀ ε) (𝟙 Y))
    (a₁ : ChartPull A₁ (LB.LinComb L φ₁ ε) (𝟙 Y)) (a₂ : ChartPull A₂ (LB.LinComb L φ₂ ε) (𝟙 Y)) :
    ChartPull (LB.div (tw A₁ A₂ 1) A₀)
      (LB.LinComb L (Sum.elim φ₁ (Sum.elim φ₂ φ₀)) (Sum.elim ε (Sum.elim ε fun k => - ε k))) (𝟙 Y) :=
  have le : ∀ p : (A₁.ι × A₂.ι) × A₀.ι, (LB.div (tw A₁ A₂ 1) A₀).U p ≤
      LB.wchart L (Sum.elim φ₁ (Sum.elim φ₂ φ₀))
        (Sum.elim (a₁.idx p.1.1) (Sum.elim (a₂.idx p.1.2) (a₀.idx p.2))) := fun p y hy =>
    Set.mem_iInter.2 (by
      rintro (k | k | k)
      · exact Set.mem_iInter.1 (a₁.le _ hy.1.1) k
      · exact Set.mem_iInter.1 (a₂.le _ hy.1.2) k
      · exact Set.mem_iInter.1 (a₀.le _ hy.2) k)
  { idx := fun p => Sum.elim (a₁.idx p.1.1) (Sum.elim (a₂.idx p.1.2) (a₀.idx p.2))
    le := le
    g := fun y p q hp hq => by
      refine Eq.trans ?_ (gm_linComb L _ _ (𝟙 Y) y _ _ (le p hp) (le q hq)).symm
      have e₀ := (a₀.g y p.2 q.2 hp.2 hq.2).trans (gm_linComb L φ₀ ε (𝟙 Y) y _ _ (a₀.le _ hp.2) (a₀.le _ hq.2))
      have e₁ := (a₁.g y p.1.1 q.1.1 hp.1.1 hq.1.1).trans
        (gm_linComb L φ₁ ε (𝟙 Y) y _ _ (a₁.le _ hp.1.1) (a₁.le _ hq.1.1))
      have e₂ := (a₂.g y p.1.2 q.1.2 hp.1.2 hq.1.2).trans
        (gm_linComb L φ₂ ε (𝟙 Y) y _ _ (a₂.le _ hp.1.2) (a₂.le _ hq.1.2))
      have e₃ : gm (𝟙 Y) y _ ((pw A₂ (-1)).g p.1.2 q.1.2) = (gm (𝟙 Y) y _ (A₂.g p.1.2 q.1.2)) ^ (-1 : ℤ) :=
        map_zpow _ _ _
      have e₄ := (gm_div (pw A₂ (-1)) A₁ (𝟙 Y) y p.1 q.1 ⟨hp.1, hq.1⟩).trans
        (congrArg₂ (fun a b => a * b⁻¹) e₁ (e₃.trans (congrArg (· ^ (-1 : ℤ)) e₂)))
      refine ((gm_div A₀ (tw A₁ A₂ 1) (𝟙 Y) y p q ⟨hp, hq⟩).trans
        (congrArg₂ (fun a b => a * b⁻¹) e₄ e₀)).trans ?_
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      refine (_root_.mul_assoc _ _ _).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) ?_ ?_))
      · rw [zpow_neg_one, inv_inv]; rfl
      · rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun k _ => (zpow_neg _ _).symm }
end GlobalTheory.TranslateAdditive


