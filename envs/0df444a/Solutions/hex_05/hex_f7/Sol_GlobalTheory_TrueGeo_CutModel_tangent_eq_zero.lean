-- Prove2me | solution 1 for GlobalTheory.TrueGeo.CutModel.tangent_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:48:50.375198+00:00
-- url     : https://prove2.me/submissions/085efd5b-7728-456f-8427-e3de73f25760

import Mathlib
import Definitions.hex_b3.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTangent
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentOrigin
import Theorems.hex_6a.hex_87.Thm_GlobalTheory_TrueGeo_CutModel_exists_poly_quot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.ProjVar GlobalTheory.ProjSpace Formalism.BasicNotions
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.CutModel
variable {F : Type} [Field F] [NumberField F] (Y : Var F) (E : Type) [Field E] [NumberField E] [Algebra F E] {n : ℕ}
  (w : Fin n → Y.Fn) (c : Fin Y.dim → Fin n → 𝓞 E)
variable (F) (N : ℕ)
omit [NumberField F] [NumberField E]
namespace GlobalTheory.TrueGeo.CutModel
theorem _root_.solution {F : Type} [Field F] [Algebra F E] (Y : Var F) {i : Fin (Y.N + 1)}
    (hi : Y.ι (genericPoint Y.X) ∈ chart F Y.N i) (y : GeomPt Y E) (hx : Y.ι (below y.1) ∈ chart F Y.N i)
    (u : Fin (Y.N + 1) → Y.X.presheaf.stalk (below y.1)) (hu : ∀ l, algebraMap _ Y.Fn (u l) = Y.coordFn hi l)
    (δ : Y.X.presheaf.stalk (below y.1) →+ AlgebraicClosure E) (hδ : IsTangent Y E y δ)
    (h : ∀ l, δ (u l) = 0) : δ = 0 := by
  have key (p : MvPolynomial (Fin (Y.N + 1)) F) :
      ∃ b, algebraMap _ Y.Fn b = aeval (Y.coordFn hi) p ∧ δ b = 0 := by
    induction p using MvPolynomial.induction_on with
    | C t =>
      obtain ⟨b, hb⟩ := Y.regAt_algebraMap (below y.1) t
      exact ⟨b, by rw [algHom_C, hb], hδ.2 b t hb⟩
    | add p q hp hq =>
      obtain ⟨a, ha, ha'⟩ := hp
      obtain ⟨b, hb, hb'⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb], by rw [map_add, ha', hb', add_zero]⟩
    | mul_X p j hp =>
      obtain ⟨a, ha, ha'⟩ := hp
      exact ⟨a * u j, by rw [map_mul, map_mul, ha, hu, aeval_X],
        by rw [hδ.1, ha', h, mul_zero, mul_zero, add_zero]⟩
  ext a
  obtain ⟨p, q, ⟨b, hb, eb⟩, e⟩ := exists_poly_quot Y hi hx a
  obtain ⟨b', eb', hb'⟩ := key q
  obtain ⟨d, ed, hd⟩ := key p
  obtain rfl := IsFractionRing.injective _ Y.Fn (eb.trans eb'.symm)
  obtain rfl : a * b = d := IsFractionRing.injective _ Y.Fn (by rw [map_mul, eb, ed, e])
  rw [hδ.1, hb', mul_zero, zero_add] at hd
  exact (mul_eq_zero.1 hd).resolve_left (hb.map _).ne_zero
end GlobalTheory.TrueGeo.CutModel
