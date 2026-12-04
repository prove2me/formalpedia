-- Prove2me | solution 1 for GlobalTheory.BoxFamily.famMult_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:46.765641+00:00
-- url     : https://prove2.me/submissions/2a2f4d7b-dafa-4e67-831f-96ee4968e803

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_43.hex_95.Thm_GlobalTheory_BoxFamily_psi_val
import Theorems.hex_c1.hex_ad.Thm_GlobalTheory_BoxFamily_rig_val
import Theorems.hex_ab.hex_21.Thm_GlobalTheory_BoxFamily_famMult_val
import Theorems.hex_8d.hex_27.Thm_GlobalTheory_BoxFamily_prod_delta_zero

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {R : Type} [CommRing R] [IsDomain R] {j : ℕ} {D' D : DegPre R} (pD : IsPowDeg D' D j)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.BoxFamily
theorem _root_.solution (k : ℕ) (α mu : D'.X) (y : (TF (R := R) F).left) {J J'}
    (hJ : Good D.P.L y J) (hJ' : Good D'.P.L y J') :
    (∏ a, om pD.w y J J' ((DegPre.zF D' F).left ≫ DegPre.deltaφ D' F k α mu a) ^ DegPre.deltaε k a) *
      val (Z := (TF (R := R) F).left) (DegPre.famMult D' F k mu α) (𝟙 _) y J' =
      ∏ i, val (Z := (TF (R := R) F).left) (DegPre.famMult D F k (pD.xe mu i) (pD.xe α i)) (𝟙 _) y J := by
  have a₁ : ∀ χ, (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) ≫ D'.xK χ = (cP D' (TF (R := R) F) χ).left := fun χ =>
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  have a₂ : (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) ≫ (toUnit (TK R)).left ≫ eSec D'.P.A =
      (1 : TF (R := R) F ⟶ D'.P.A).left :=
    (Category.assoc _ _ _).trans ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  have b₁ := fun χ => (congrArg (fun q => (om pD.w y J J' q)⁻¹ *
    val (D'.psi χ) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J') (a₁ χ)).symm.trans
    (psi_val pD hJ hJ' χ (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F))
  have b₂ := rig_val pD hJ hJ' (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F)
  rw [a₂] at b₂
  have b₃ := (b₁ (mu + α)).trans (Finset.prod_congr rfl fun i _ => congrArg
    (fun χ => val (D.psi χ) (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) y J)
    (show pD.xe (mu + α) i = pD.xe mu i + pD.xe α i by rw [map_add]; rfl))
  rw [prod_delta_zero F D' k α mu (om pD.w y J J'), famMult_val F hJ']
  simp only [famMult_val F hJ, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib]
  rw [← b₃, ← b₁ mu, ← b₁ α, ← b₂]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_pow]
  module
end GlobalTheory.BoxFamily
