-- Prove2me | solution 1 for GlobalTheory.UU.KModel.inK_of_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:34:40.361789+00:00
-- url     : https://prove2.me/submissions/10086cb0-5d6b-48c3-a0fb-7790a5ebf3ab

import Mathlib
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
import Definitions.hex_24.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_InKLbPowIffPowEqOne
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.KModel
variable {S : Scheme.{0}} {B : Over S} [GrpObj B] {L : LB B.left} {T : Over S}
namespace GlobalTheory.UU.KModel
theorem _root_.solution {B' : Over S} [GrpObj B'] (F : B' ⟶ B) [IsMonHom F] {L' : LB B'.left} (hL : L.IsLB) (hL' : L'.IsLB)
    (hw : LBIso L' (L.pull F.left)) (x : T ⟶ B') (hx : InK B L (x ≫ F)) : InK B' L' x := by
  obtain ⟨w, hw⟩ := hw
  have H := ((inK_iff_locGen _).1 hx).baseChange (π' := (fst T B').left) (T ◁ F).left (𝟙 _)
    ((congrArg (fun q => q.left) (whiskerLeft_fst T F)).trans (Category.comp_id _).symm)
    (φ' := fun k => (![(translPt B' x).left, (snd T B').left] : Fin 2 → _) k ≫ F.left) fun k => by
      fin_cases k
      · show (T ◁ F ≫ ((fst T B ≫ x ≫ F) * snd T B)).left = (((fst T B' ≫ x) * snd T B') ≫ F).left
        rw [MonObj.comp_mul, MonObj.mul_comp, whiskerLeft_fst_assoc, whiskerLeft_snd, Category.assoc]
      · exact congrArg (fun q => q.left) (whiskerLeft_snd T F)
  refine (inK_iff_locGen x).2 fun p => ?_
  obtain ⟨V, hV, t⟩ := H p
  obtain ⟨t, ht⟩ := t.pull (𝟙 _) (φ' := fun k => (((fst T B').left ⁻¹ᵁ V).ι ≫
    (![(translPt B' x).left, (snd T B').left] : Fin 2 → _) k) ≫ F.left) fun k => by
      rw [Category.id_comp, Category.assoc]
  exact ⟨V, hV, exists_down ((isGen_iff w).1 hw) hL hL' t ht⟩
end GlobalTheory.UU.KModel
