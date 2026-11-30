-- Prove2me | Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharBundlePrimitive
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharBundlePrimitive
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:06:28.432815+00:00
-- url     : https://prove2.me/theorems/a3a9a952-f5ae-576b-8e47-d0265f5dee12
-- title:
--   Char Bundle Primitive
-- statement:
--   Definitions and structural lemmas for Char Bundle Primitive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CharBundlePrimitive.lean

import Mathlib
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_2d.hex_28.Thm_GlobalTheory_CoordToExt_Refines_exists_gen
import Theorems.hex_c5.hex_49.Thm_GlobalTheory_CoordToExt_Refines_linComb
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CoordToExt_c_add
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_CoordToExt_c_zero
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_CoordToExt_isGen_one
import Theorems.hex_e8.hex_c8.Thm_GlobalTheory_CoordToExt_prod_O
import Theorems.hex_56.hex_d7.Thm_GlobalTheory_CoordToExt_prod_square
import Theorems.hex_00.hex_0d.Thm_GlobalTheory_CoordToExt_refines_self
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_c7.hex_2a.Thm_GlobalTheory_WeightGen_HasGen_exists_gen
import Theorems.hex_a3.hex_71.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_O__comp_24bcd133e28a
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TorusModel
open CoordToExt
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
abbrev charBundle (χ : D.X) : LB D.P.A.left := LB.LinComb D.P.L (D.Oφ (𝟙 D.P.A) χ) Oε
theorem comp_Oφ_id {T : Over (Spec (CommRingCat.of R))} (x : T ⟶ D.P.A) (χ : D.X) (k : Fin 4) :
    x.left ≫ D.Oφ (𝟙 D.P.A) χ k = D.Oφ x χ k :=
  (WeightPf.Oφ_comp x (𝟙 _) χ k).trans (by rw [Category.comp_id])
theorem charBundle_rig (χ : D.X) : ∃ t : LB.Gen ((charBundle D χ).pull (eSec D.P.A)), t.IsGen := by
  refine ((refines_self _ _).linComb (fun _ : PUnit => eSec D.P.A) (fun _ => 1)).exists_gen D.P.isLB
    (fun U _ h => ?_) _ isGen_one
  refine (Fintype.prod_empty _).trans (Eq.symm ?_)
  have e : (η[D.P.A] : 𝟙_ _ ⟶ D.P.A) = 1 := by simp [Hom.one_def]
  rw [Fintype.prod_prod_type, Fintype.prod_unique]
  simp only [_root_.mul_one, eSec, comp_Oφ_id]
  refine (prod_O D η[D.P.A] χ h).trans ?_
  rw [e, _root_.mul_one]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel
theorem charBundle_add (χ χ' : D.X) :
    ∃ t : LB.Iso (charBundle D χ') (LB.div (charBundle D (χ + χ')) (charBundle D χ)), t.IsGen := by
  refine (((refines_self _ _).div (refines_self _ _)).div (refines_self _ _)).exists_gen D.P.isLB (fun U _ h => ?_)
    _ (DVR.pullGen_isGen _ _ _ _ D.cub.isGen (lift (toUnit _ ≫ D.c χ) (lift (toUnit _ ≫ D.c χ') (𝟙 D.P.A))).left)
  refine (prod_cub (toUnit _ ≫ D.c χ) (toUnit _ ≫ D.c χ') (𝟙 D.P.A) h).trans (Eq.symm ?_)
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (prod_O D (𝟙 D.P.A) _ h) (congrArg (·⁻¹) (prod_O D (𝟙 D.P.A) _ h)))
    (congrArg (·⁻¹) (prod_O D (𝟙 D.P.A) _ h))).trans ?_
  rw [c_add]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
theorem charBundle_zero : ∃ t : LB.Gen (charBundle D 0), t.IsGen := by
  refine (refines_self _ _).exists_gen D.P.isLB (fun U _ h => ?_) _ isGen_one
  refine (Fintype.prod_empty _).trans (Eq.symm ((prod_O D (𝟙 D.P.A) _ h).trans ?_))
  rw [c_zero, _root_.one_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel
theorem charBundle_primitive (χ : D.X) : ∃ t : LB.Gen (abelian₂ D.P.A (charBundle D χ)), t.IsGen := by
  refine ((refines_self _ _).linComb _ _).exists_gen D.P.isLB (fun U _ h => ?_)
    _ (DVR.pullGen_isGen _ _ _ _ D.cub.isGen (lift (toUnit _ ≫ D.c χ) (lift (x2 D.P.A 0) (x2 D.P.A 1))).left)
  refine (prod_cub (toUnit _ ≫ D.c χ) (x2 D.P.A 0) (x2 D.P.A 1) h).trans (Eq.symm ?_)
  rw [Fintype.prod_prod_type]
  simp only [zpow_mul, Finset.prod_zpow, comp_Oφ_id]
  refine (prod_square (x2 D.P.A) (fun x => ∏ k, h (D.Oφ x χ k) ^ Oε k)).trans ?_
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (prod_O D _ _ h) (congrArg (·⁻¹) (prod_O D _ _ h)))
    (congrArg (·⁻¹) (prod_O D _ _ h))) (prod_O D _ _ h)).trans ?_
  rw [_root_.mul_one, ← _root_.mul_assoc (toUnit _ ≫ D.c χ)]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel
def splitExt : SplitExt (Spec (CommRingCat.of R)) where
  B := D.P.A
  isAbelian := D.P.isAb
  X := D.X
  O χ := ⟨charBundle D χ, (charBundle_rig D χ).choose, DVR.linComb_isLB _ D.P.isLB _ _,
    (charBundle_rig D χ).choose_spec⟩
  addIso := charBundle_add D
  zeroTriv := charBundle_zero D
  primitive := charBundle_primitive D
variable {D} {H : Over (Spec (CommRingCat.of R))} [GrpObj H] [IsCommMonObj H]
instance isIso_thick_bot : IsIso (thick R ⊥ 0) := by
  have : IsIso (CommRingCat.ofHom (Ideal.Quotient.mk ((⊥ : Ideal R) ^ (0 + 1)))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (Ideal.Quotient.mk_bijective_iff_eq_bot _ |>.2 (by simp))
  infer_instance
instance isIso_fstG_bot : IsIso (fstG (⊥ : Ideal R) 0 H).left :=
  inferInstanceAs (IsIso (pullback.fst H.hom (thick R ⊥ 0)))
end GlobalTheory.TorusModel


