-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.form_subst_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:24.334621+00:00
-- url     : https://prove2.me/submissions/71544a0b-faa9-4c19-894a-3920a3bed346

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_3f.hex_90.Thm_GlobalTheory_BilinCalc_map_prod_zpow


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
theorem _root_.solution (W c : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → H) :
    form B W x (fun v => ∏ j, y j ^ c v j) = form B (W * c) x y := by
  have e : ∀ u v, B (x u) (∏ j, y j ^ c v j) = ∑ j, c v j • B (x u) (y j) := fun u v =>
    BilinCalc.map_prod_zpow (fun z => B (x u) z) (fun a b => by simp only [hs (x u), hB]) _ _
  simp only [form, e, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
end GlobalTheory.MatrixBundle
