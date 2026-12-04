-- Prove2me | solution 1 for GlobalTheory.SelfUnif.expandsAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:05.035722+00:00
-- url     : https://prove2.me/submissions/96daac49-69c0-49bd-bf0b-22d196aaee90

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_ea.hex_fe.Thm_GlobalTheory_SelfUnif_wv_sv
import Theorems.hex_2c.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_of_val
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
  (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (eA : (Over.pullback (jK R)).obj D.toPre.P.A ≅ A.A)
  (hA : IsMonHom eA.hom)
  (hw : ∃ w : LB.Iso (A.L.pull eA.hom.left) (D.toPre.P.L.pull (pullback.fst D.toPre.P.A.hom (jK R))), w.IsGen)
namespace GlobalTheory.SelfUnif
theorem _root_.solution (e k : ℕ) (σ : H0 D.toPre.P.L k) (f : ∀ α : D.toPre.X, D.toPre.SecB k α) :
    (selfPre D A eA hA hw).ExpandsAt e k σ f ↔ ∀ (y : (thickObj R I e D.toPre.P.A).left) J, Good D.toPre.P.L y J →
      sval σ (DVR.fGl I D.toPre.P.A e) y J = sval (f 0) (DVR.fGl I D.toPre.P.A e) y J := by
  have hp : DVR.pGl (selfPre D A eA hA hw) e = DVR.fGl I D.toPre.P.A e := selfGt_pG_left I D.toPre e
  have ht : ∀ α y J, Good D.toPre.P.L y J → val (DVR.tG (selfPre D A eA hA hw) e α) (𝟙 _) y J = 1 :=
    fun α y J hJ => selfTorusExtensionCoord_values_eq_one I D.toPre e α _ y hJ
  constructor
  · intro h y J hJ
    obtain ⟨S, hS⟩ := DVR.expandsAt_val (selfPre D A eA hA hw) e k σ f h
    obtain ⟨h₀, h₁⟩ := hS _ (𝟙 _) y J hJ
    have E := h₁ _ (hJ (DVR.fGl I D.toPre.P.A e))
    rw [Category.id_comp, Category.id_comp, Finset.sum_eq_single 0
      (fun b _ hb => (hb (Subsingleton.elim _ _)).elim) (fun h0 => by
        rw [← Category.id_comp (DVR.pGl _ e), h₀ 0 h0, zero_mul]), ht 0 y J hJ, Units.val_one, _root_.mul_one] at E
    rw [hp] at E
    exact (wv_sv D A eA hA hw e k σ y hJ _ (hJ _)).symm.trans E
  · intro h
    refine DVR.expandsAt_of_val (selfPre D A eA hA hw) e k σ f {0} fun y J hJ => ⟨fun α hα => (hα (Finset.mem_singleton.2
      (Subsingleton.elim _ _))).elim, fun jL hL => ?_⟩
    rw [Finset.sum_singleton, ht 0 y J hJ, Units.val_one, _root_.mul_one, hp]
    exact (wv_sv D A eA hA hw e k σ y hJ jL hL).trans (h y J hJ)
end GlobalTheory.SelfUnif
