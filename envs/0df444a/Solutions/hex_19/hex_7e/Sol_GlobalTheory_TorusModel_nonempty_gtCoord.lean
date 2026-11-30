-- Prove2me | solution 1 for GlobalTheory.TorusModel.nonempty_gtCoord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:43:28.145375+00:00
-- url     : https://prove2.me/submissions/b6ca7384-276b-4e2c-80fa-920c17249f09

import Mathlib
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_c6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAbelianSchemeThick
import Definitions.hex_1c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyGtCoordOfIsGt
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_a3.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharBundlePrimitive
import Theorems.hex_2d.hex_28.Thm_GlobalTheory_CoordToExt_Refines_exists_gen
import Theorems.hex_c5.hex_49.Thm_GlobalTheory_CoordToExt_Refines_linComb
import Theorems.hex_bd.hex_db.Thm_GlobalTheory_CoordToExt_isGen_one
import Theorems.hex_00.hex_0d.Thm_GlobalTheory_CoordToExt_refines_self
import Theorems.hex_24.hex_c0.Thm_GlobalTheory_GtBaseChange_isGt_extBC
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_c7.hex_2a.Thm_GlobalTheory_WeightGen_HasGen_exists_gen
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_nonempty_gtCoord_of_isGt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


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
open GlobalTheory GlobalTheory.TorusModel
open CoordToExt
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
variable {D} {H : Over (Spec (CommRingCat.of R))} [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.TorusModel
theorem _root_.solution (hG : GlobalFnsSt) (h : (splitExt D).IsGt H) (I : Ideal R) (e : ℕ) :
    Nonempty (GtCoord I D e H) := by
  obtain ⟨d⟩ := h
  refine nonempty_gtCoord_of_isGt hG R I D e H (GtBaseChange.extBC (thick R I e) (splitExt D)) (Iso.refl _)
    (AddEquiv.refl _) (inferInstanceAs (IsMonHom (𝟙 (thickObj R I e D.P.A)))) (fun χ => ?_)
    (GtBaseChange.isGt_extBC _ _ H d)
  refine ((refines_self _ _).div ((refines_self (D.Oφ (𝟙 D.P.A) χ) Oε).linComb
    (fun _ : PUnit => pullback.fst D.P.A.hom (thick R I e)) (fun _ => 1))).exists_gen D.P.isLB
    (fun U _ h => ?_) _ isGen_one
  refine (Fintype.prod_empty _).trans (Eq.symm ((Fintype.prod_sum_type _).trans ?_))
  simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
  rw [Fintype.prod_prod_type, mul_inv_eq_one, eq_comm, Fintype.prod_unique]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [_root_.mul_one]
  have e₀ : ((Over.map (thick R I e)).map (𝟙 (thickObj R I e D.P.A)) ≫ D.prBe I e).left =
      pullback.fst D.P.A.hom (thick R I e) := Category.id_comp _
  exact congrArg (fun q => h (q ≫ D.Oφ (𝟙 D.P.A) χ k) ^ Oε k) e₀.symm
end GlobalTheory.TorusModel
