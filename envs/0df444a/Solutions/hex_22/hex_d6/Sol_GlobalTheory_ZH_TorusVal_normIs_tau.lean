-- Prove2me | solution 1 for GlobalTheory.ZH.TorusVal.normIs_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:07:32.843759+00:00
-- url     : https://prove2.me/submissions/ba07ca31-594a-4ac9-8f21-821b7ca787f0

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_52.hex_52.Thm_GlobalTheory_ZH_TorusVal_normIs_int
import Theorems.hex_32.hex_b2.Thm_GlobalTheory_ZH_TorusVal_tf_hom
import Theorems.hex_0b.hex_18.Thm_GlobalTheory_ZH_TorusVal_normIs_psi
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorusVal
open GlobalTheory.ZH.GeoModel ReciprocityTheory.ChartRestriction.G.DVR
variable {p : ℕ} [Fact p.Prime]
variable {z : Sp (PadicAlgCl p)}
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
  {ρ : S.Real} {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.TorusVal
theorem _root_.solution (l : u.Lab) {J} (hJ : u.IntGood J) (hG : Good u.D.toPre.P.L z J) (y χ : u.D.toPre.X) :
    NormIs z (val (u.D.toPre.tau y χ) (jFK (R := u.V) (PadicAlgCl p)) z J)
      (Real.exp (-QuadraticMap.polar l.q y χ)) := by
  have hr : NormIs z (val u.D.toPre.rigK (jFK (R := u.V) (PadicAlgCl p)) z J) 1 := by
    rw [DegPre.rigK, val_pull hG]
    refine normIs_int u.D.toPre.rig (spMap u.j) (fun k => ?_) tf_hom.symm hJ
    simp [eSec]
  have e := (((normIs_psi (z := z) l hJ (y + χ)).mul (normIs_psi l hJ y).inv).mul (normIs_psi l hJ χ).inv).mul hr.inv
  rw [DegPre.tau, val_mul hG, val_mul hG, val_mul hG, val_inv, val_inv, val_inv]
  convert e using 1
  rw [inv_one, _root_.mul_one, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, QuadraticMap.polar]
  congr 1; ring
end GlobalTheory.ZH.TorusVal
