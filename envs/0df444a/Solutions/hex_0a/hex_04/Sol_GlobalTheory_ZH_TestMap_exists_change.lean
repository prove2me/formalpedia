-- Prove2me | solution 1 for GlobalTheory.ZH.TestMap.exists_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:07:38.955002+00:00
-- url     : https://prove2.me/submissions/60a4a2d8-4194-4af5-8c67-f18591e4c7fe

import Mathlib
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByWeightZeroStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyTestModelToClosure
import Theorems.hex_cf.hex_df.Thm_GlobalTheory_ZH_TestMap_exists_matrix
import Theorems.hex_af.hex_cd.Thm_GlobalTheory_ZH_TestMap_basis_mem_O
import Theorems.hex_c2.hex_ea.Thm_GlobalTheory_ZH_TestMap_val_c_mul
import Theorems.hex_bc.hex_a6.Thm_GlobalTheory_ZH_TestMap_span_val
import Theorems.hex_43.hex_1e.Thm_GlobalTheory_ZH_TestMap_gPt_eq
import Theorems.hex_cf.hex_52.Thm_GlobalTheory_ZH_TestMap_gPt_mem
import Theorems.hex_ef.hex_a5.Thm_GlobalTheory_ZH_TestMap_le_preimage_yV
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_ZH_RatModel_val_spMap_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestMap
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
variable {M : RatModel o Ω} {U₀ : M.Z.Opens} {EE : M.Lat S.J} (Q : Clos ρ M U₀ EE)
variable {Q} {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ M.Z} {y₀ : S.R →+* PadicAlgCl p} {t : ρ.GeoTest p y₀}
  (c : Q.Fac y t.u)
include c
namespace GlobalTheory.ZH.TestMap
theorem _root_.solution (hE : S.IsEE M U₀ EE) {l : Q.Λ} (hl : y (cPt p) ∈ Q.W l) :
    t.b.det ≠ 0 ∧ ∃ m : Matrix S.J S.J t.u.V, IsUnit m.det ∧ (Q.B l).map (M.val (gPt p ≫ y)) =
      (m.map fun a => (t.u.j a : PadicAlgCl p)) * t.b.map (algebraMap _ (PadicAlgCl p)) := by
  let x : Sp (FractionRing t.u.V) ⟶ M.Z := c.yK ≫ U₀.ι
  have hz : x (IsLocalRing.closedPoint _) ∈ U₀ := Subtype.prop (c.yK _)
  have hx : x (IsLocalRing.closedPoint _) ∈ Q.W l := by
    rw [show x = _ from c.yK_fac]
    exact le_preimage_yV c hl (x := jK t.u.V _) trivial
  have e : ((Q.B l).map (M.val x)).map (algebraMap _ (PadicAlgCl p)) = (Q.B l).map (M.val (gPt p ≫ y)) := by
    refine Matrix.ext fun i j => ?_
    have := RatModel.val_spMap_comp (algebraMap _ (PadicAlgCl p)) x specializes_rfl
      ⟨_, basis_mem_O Q hE l hz hx i j⟩
    rw [RatModel.valLoc_eq_val] at this
    rw [gPt_eq c]
    exact this.symm
  rw [← e]
  refine exists_matrix t.u (Matrix.det_ne_zero_of_left_inverse (val_c_mul Q hE l x hz hx)) ?_
  rw [e, ← span_val Q hE l y (gPt_mem c _) hl, ← t.span]
  exact hE.2 _ p y y₀ t.τ ⟨rfl, by rintro _ ⟨w, rfl⟩; exact gPt_mem c w⟩ c.at_
end GlobalTheory.ZH.TestMap
