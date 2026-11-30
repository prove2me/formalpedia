-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.eq_one_of_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:17.350569+00:00
-- url     : https://prove2.me/submissions/1e9ed426-0a31-4897-84ba-2375568f8ba6

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
variable {H M : Type*} [CommGroup H] [AddCommGroup M] {n : ℕ}
variable {B : H → H → M} (hB : ∀ x x' y, B (x * x') y = B x y + B x' y) (hs : ∀ x y, B x y = B y x)
include hB hs
omit hB hs
namespace GlobalTheory.MatrixBundle
theorem _root_.solution {E : Matrix (Fin n) (Fin n) ℤ} (hE : E.det = 1) (x : Fin n → H)
    (h : ∀ v, ∏ u, x u ^ E u v = 1) (u : Fin n) : x u = 1 := by
  have e : E * E.adjugate = 1 := by rw [Matrix.mul_adjugate, hE, one_smul]
  have e₁ : ∏ v, (∏ w, x w ^ E w v) ^ E.adjugate v u = ∏ w, x w ^ (E * E.adjugate) w u := by
    simp only [← Finset.prod_zpow, ← zpow_mul, Matrix.mul_apply]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun w _ => ?_
    exact (map_sum (zpowersHom H (x w)).toAdditiveRight _ _).symm
  simp only [h, one_zpow, Finset.prod_const_one, e, Matrix.one_apply] at e₁
  rw [Finset.prod_eq_single u (fun b _ hb => by rw [if_neg hb, zpow_zero]) (by simp), if_pos rfl, zpow_one] at e₁
  exact e₁.symm
end GlobalTheory.MatrixBundle
