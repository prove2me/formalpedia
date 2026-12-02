-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoTorus.evV_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:11:52.423492+00:00
-- url     : https://prove2.me/submissions/f6651166-d25e-4140-9e5e-5647c9ea1430

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_7b.hex_25.Def_GroundTheory_ArithmeticGeometry_ModularCurves_WeierstrassGenus
import Definitions.hex_90.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusMonomialEvalCompat
import Theorems.hex_b3.hex_09.Thm_GroundTheory_Arith_Modular_awayToSection_fromZero
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_divisorEquiv_apply_toPlace
import Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace
attribute [local simp] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoTorus
variable {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ}
namespace GlobalTheory.CompanionTheory.GeoTorus
theorem _root_.solution (i : X ⟶ PSpace K N) (q : X ⟶ Spec (CommRingCat.of K)) (hq : i ≫ PSpace.str K N = q)
    {f : MvPolynomial (Fin (N + 1)) K} {a : ℕ} (hf : f ∈ grK K N a) (V : X.Opens)
    (hVf : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) f) (r : K) (hr : MvPolynomial.C r ∈ grK K N (0 • a)) :
    evV i f V hVf (HomogeneousLocalization.Away.mk (grK K N) hf 0 (MvPolynomial.C r) hr) = strV q V r := by
  subst hq
  have h0 : HomogeneousLocalization.Away.mk (grK K N) hf 0 (MvPolynomial.C r) hr =
      HomogeneousLocalization.fromZeroRingHom (grK K N) _ (algebraMap K (grK K N 0) r) := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.fromZeroRingHom]
  have e : (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (i ≫ PSpace.str K N).appLE ⊤ V le_top =
      CommRingCat.ofHom (algebraMap K (grK K N 0)) ≫ (Scheme.ΓSpecIso (CommRingCat.of (grK K N 0))).inv ≫
        (Proj.toSpecZero (grK K N)).appTop ≫ i.appLE ⊤ V le_top := by
    have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K (grK K N 0)))
    rw [reassoc_of% hn, Scheme.Hom.comp_appLE, PSpace.str, Scheme.Hom.comp_app, Category.assoc]
    rfl
  rw [h0]
  simp only [evV, RingHom.comp_apply, strV]
  rw [e, GroundTheory.Arith.Modular.awayToSection_fromZero (grK K N) hf]
  have h2 := Scheme.Hom.map_appLE i hVf (homOfLE (le_top : Proj.basicOpen (grK K N) f ≤ ⊤)).op
  exact congrArg (fun φ => φ.hom ((Scheme.Hom.appTop (Proj.toSpecZero (grK K N)))
    ((Scheme.ΓSpecIso (CommRingCat.of (grK K N 0))).inv (algebraMap K (grK K N 0) r)))) h2
end GlobalTheory.CompanionTheory.GeoTorus
