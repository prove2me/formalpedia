-- Prove2me | solution 1 for GlobalTheory.Vert.Model.GenIso.isEff_cls_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:58.188847+00:00
-- url     : https://prove2.me/submissions/a9fe91a5-ba7a-45c1-8980-f86d3006722f

import Mathlib
import Definitions.hex_64.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsEffAddNsmulDiv
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_11.hex_59.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomFromSpecResidueField
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoGenResMapSmulHom
import Theorems.hex_fe.hex_4e.Thm_GlobalTheory_Vert_Model_GenIso_eqn_div_of_hom
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_AbLaw_Segre_val_res
import Theorems.hex_7a.hex_81.Thm_GlobalTheory_Cartier_ext_germK
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_fe.Thm_GlobalTheory_Vert_Model_resG_injective
import Theorems.hex_74.hex_18.Thm_GlobalTheory_Vert_VertDiv_Extends_cls_eq_ofEff
import Theorems.hex_98.hex_f0.Thm_GlobalTheory_Vert_VertDiv_extends_one
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.LB (resG_resG resG_self val_res toMod coord ofSec)
open GlobalTheory.Cartier (IsRegularFn IsRegularSec SecMaps germ_resG ext_germK)
open GlobalTheory.VB (IsVB IsFrame IsSubbundle Chart det)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM)
open GlobalTheory GlobalTheory.Vert
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open GlobalTheory.Vert.Model
variable (Z : Model O)
variable {Z} {Z₁ : Model O} {E E' E'' : Z.X.Modules} {r : ℕ}
open GlobalTheory.Vert.Model.GenIso
variable (φ : Z.GenIso E E')
variable (hE : IsVB E r) (hE' : IsVB E' r) (hE'' : IsVB E'' r)
variable {φ} {ψ : E' ⟶ E}
namespace GlobalTheory.Vert.Model.GenIso
theorem _root_.solution (hψ : φ.inv = Z.genRes.map ψ) : IsEff (φ.div hE hE').cls := by
  let s : (φ.div hE hE').M.Sec :=
    ⟨fun p : Chart E r × Chart E' r => (p.1.isFrame.basis (inf_le_left : p.1.U ⊓ p.2.U ≤ _)).det
      fun i => ψ.app _ (resM E' inf_le_right (p.2.e i)), fun p q =>
      Z.resG_injective inf_le_right le_rfl <| by
        change resG _ _ (resG _ _ _) = resG _ _ (_ * resG _ _ _)
        rw [map_mul, resG_resG, resG_resG]
        exact (eqn_div_of_hom hE hE' hψ p.1 p.2 (inf_le_inf_left _ inf_le_left) le_rfl).symm.trans
          (((φ.div hE hE').eqn_rel p q _ _ _).trans (congrArg _
            (eqn_div_of_hom hE hE' hψ q.1 q.2 (inf_le_inf_left _ inf_le_right) le_rfl)))⟩
  have h : (φ.div hE hE').Extends 1 s := VertDiv.extends_one (LB.sec_ext fun p =>
    (eqn_div_of_hom hE hE' hψ p.1 p.2 le_rfl le_rfl).symm.trans (resG_self _ _))
  exact ⟨_, h.cls_eq_ofEff.symm⟩
end GlobalTheory.Vert.Model.GenIso
