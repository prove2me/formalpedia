-- Prove2me | solution 1 for GlobalTheory.TranslMove.exists_genRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:37:46.774874+00:00
-- url     : https://prove2.me/submissions/d2aa0292-eab3-4f87-9861-1c30962b2cd5

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Theorems.hex_af.hex_aa.Thm_GlobalTheory_TranslMove_val_move
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_gen_move
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
variable {X X' Y Y' : Scheme.{0}} {L₀ : LB X} {L₁ : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.TranslMove
theorem _root_.solution (hL₀ : L₀.IsLB) (hL₁ : L₁.IsLB) {w : LB.Iso L₁ (L₀.pull F)} (hw : w.IsGen) (h : Y' ⟶ Y)
    {a₀ b₀ : Y ⟶ X} {a b : Y' ⟶ X'} (ha : h ≫ a₀ = a ≫ F) (hb : h ≫ b₀ = b ≫ F) {m n : ℤ}
    (t : LB.Gen (LB.LinComb L₀ (K := Fin 2) ![a₀, b₀] ![m, n])) (ht : t.IsGen) :
    ∃ u : LB.Gen (LB.LinComb L₁ (K := Fin 2) ![a, b] ![m, n]), u.IsGen ∧ GenRel w h t u := by
  have hc : ∀ k, (![a, b] : Fin 2 → _) k ≫ F = h ≫ (![a₀, b₀] : Fin 2 → _) k := fun k => by
    fin_cases k
    · exact ha.symm
    · exact hb.symm
  obtain ⟨u, hu, hm⟩ := H1.exists_gen_move hL₀ hL₁ w ((isGen_iff w).1 hw) ![a₀, b₀] ![a, b] ![m, n] h hc t ht
  refine ⟨u, hu, fun Z r z J₀ J hJ₀ hJ => (val_move hc hm r hJ₀ hJ).trans ?_⟩
  rw [Fin.prod_univ_two]
  rfl
end GlobalTheory.TranslMove
