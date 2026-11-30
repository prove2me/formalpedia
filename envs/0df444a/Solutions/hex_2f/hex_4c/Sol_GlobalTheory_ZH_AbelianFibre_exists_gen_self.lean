-- Prove2me | solution 1 for GlobalTheory.ZH.AbelianFibre.exists_gen_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:21.636658+00:00
-- url     : https://prove2.me/submissions/e7c792d6-f6c4-4cd3-be8b-faa8f3fcac9f

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.AbelianFibre
variable {k : Type} [Field k]
namespace GlobalTheory.ZH.AbelianFibre
theorem _root_.solution {X Y : Scheme.{0}} {L : LB X} (hL : L.IsLB) (f f' : Y ⟶ X) (h : f' = f) :
    ∃ t : (LB.LinComb L (K := Fin 2) ![f', f] ![1, -1]).Gen, t.IsGen := by
  subst h
  have le : ∀ j : Fin 2 → L.ι, LB.wchart L ![f', f'] j ≤ f' ⁻¹ᵁ (L.U (j 0) ⊓ L.U (j 1)) := fun j y hy =>
    ⟨Set.mem_iInter.1 hy 0, Set.mem_iInter.1 hy 1⟩
  refine ⟨⟨fun j => res (le j) (pullU f' _ (L.g (j 0) (j 1)))⟩, fun (p q : Fin 2 → L.ι) => unit_ext fun y hy => ?_⟩
  have v : ∀ j : Fin 2 → L.ι, y ∈ LB.wchart L ![f', f'] j → gm (𝟙 Y) y (LB.wchart L ![f', f'] j)
      (res (le j) (pullU f' _ (L.g (j 0) (j 1)))) = gm f' y _ (L.g (j 0) (j 1)) := fun j hj =>
    (gm_res (𝟙 Y) y (le j) hj _).trans ((gm_pull (𝟙 Y) f' y _ (le j hj) _).trans (by rw [Category.id_comp]))
  refine ((gm_res (𝟙 Y) y _ hy _).trans (v p hy.1)).trans (Eq.symm ((map_mul _ _ _).trans ((congrArg₂ (· * ·)
    (gm_linComb L _ _ (𝟙 Y) y p q hy.1 hy.2) ((gm_res (𝟙 Y) y _ hy _).trans (v q hy.2))).trans ?_)))
  have e₁ := gm_cocycle hL f' y (le p hy.1).1 (le p hy.1).2 (le q hy.2).2
  have e₂ := gm_cocycle hL f' y (le p hy.1).1 (le q hy.2).1 (le q hy.2).2
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Category.id_comp, zpow_one, zpow_neg_one]
  rw [mul_right_comm, mul_inv_eq_iff_eq_mul]
  exact e₂.trans e₁.symm
end GlobalTheory.ZH.AbelianFibre
