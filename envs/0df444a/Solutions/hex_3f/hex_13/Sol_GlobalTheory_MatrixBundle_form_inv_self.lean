-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.form_inv_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:27.051042+00:00
-- url     : https://prove2.me/submissions/b0d9212b-0b1e-4072-a10c-4b5bf938303f

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_f3.hex_9d.Thm_GlobalTheory_MatrixBundle_form_mul_left
import Theorems.hex_c7.hex_c5.Thm_GlobalTheory_MatrixBundle_form_one_left
import Theorems.hex_6e.hex_36.Thm_GlobalTheory_MatrixBundle_form_mul_right
import Theorems.hex_4a.hex_35.Thm_GlobalTheory_MatrixBundle_form_one_right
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
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (W : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → H) : form B W x⁻¹ x⁻¹ = form B W x x := by
  have a := form_mul_left hB W x⁻¹ x x⁻¹
  have b := form_mul_right hB hs W x x⁻¹ x
  rw [inv_mul_cancel] at a b
  rw [form_one_left hB] at a
  rw [form_one_right hB hs] at b
  rw [eq_neg_of_add_eq_zero_left a.symm, eq_neg_of_add_eq_zero_right b.symm]
end GlobalTheory.MatrixBundle
