-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.EigVb.inc_mem_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:53:39.470348+00:00
-- url     : https://prove2.me/submissions/4546b3b6-f636-4513-b697-7d41a99fa898

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Theorems.hex_de.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigVb_gen_over
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spec_cancel
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_39.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_spec_comp__612e66254efe
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.EigVb
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.EigVb
theorem _root_.solution (Z : CptOver Y U) (hβ : Function.Injective β)
    (hfr : ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a) (p : Cpt (Z.ξ₀ ≫ Y.j)) (hp : p ∈ Z.genFib) (x : c.F) :
    Z.inc x ∈ regAt (Z.ξ₀ ≫ Y.j) p := by
  let t : Spec (Y.X.presheaf.stalk p.1) ⟶ Spec (CommRingCat.of O) := Y.X.fromSpecStalk p.1 ≫ Y.s
  let θ : O →+* Y.X.presheaf.stalk p.1 := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom θ) = t := by
    simp only [θ, CommRingCat.ofHom_hom, Spec.map_preimage]
  have hg : (genMap (Z.ξ₀ ≫ Y.j) p).comp θ = Z.inc.comp β := by
    refine LieVB.spec_cancel (𝟙 _) ?_
    rw [Category.comp_id, Category.comp_id, ← LieVB.spec_comp', ht]
    refine Eq.trans ?_ (gen_over Z)
    show _ ≫ Y.X.fromSpecStalk p.1 ≫ Y.s = _
    rw [← Category.assoc, LieCarrier.genMap_fromSpecStalk p]
  have hu : ∀ b : O, β b ≠ 0 → IsUnit (θ b) := by
    intro b hb
    by_contra hn
    have hm : θ b ∈ IsLocalRing.maximalIdeal (Y.X.presheaf.stalk p.1) := (IsLocalRing.mem_maximalIdeal _).2 hn
    obtain ⟨w, hw⟩ := hp
    have e1 : t (IsLocalRing.closedPoint _) = spMap β (pullback.snd Y.s (spMap β) w) := by
      show Y.s (Y.X.fromSpecStalk p.1 (IsLocalRing.closedPoint _)) = _
      rw [Scheme.fromSpecStalk_closedPoint, ← hw, ← Scheme.Hom.comp_apply, pullback.condition,
        Scheme.Hom.comp_apply]
    rw [← ht] at e1
    have e2 := congrArg (fun z : PrimeSpectrum O => z.asIdeal) e1
    have e3 : b ∈ (Spec.map (CommRingCat.ofHom θ) (IsLocalRing.closedPoint _)).asIdeal := hm
    have e4 : ∀ z : PrimeSpectrum c.F, z.asIdeal = ⊥ := fun z => Ideal.eq_bot_of_prime _
    simp only at e2
    rw [e2] at e3
    have e5 : β b ∈ (pullback.snd Y.s (spMap β) w).asIdeal := e3
    rw [e4 (pullback.snd Y.s (spMap β) w)] at e5
    exact hb e5
  obtain ⟨a, b, hb, hx⟩ := hfr x
  obtain ⟨u, hu'⟩ := hu b hb
  have h1 : genMap (Z.ξ₀ ≫ Y.j) p (θ b) = Z.inc (β b) := congrArg (fun f : O →+* Z.Ω => f b) hg
  have h2 : genMap (Z.ξ₀ ≫ Y.j) p (θ a) = Z.inc (β a) := congrArg (fun f : O →+* Z.Ω => f a) hg
  refine ⟨θ a * ↑u⁻¹, ?_⟩
  have h3 : genMap (Z.ξ₀ ≫ Y.j) p (θ b) * genMap (Z.ξ₀ ≫ Y.j) p ↑u⁻¹ = 1 := by
    rw [← map_mul, ← hu', Units.mul_inv, map_one]
  rw [map_mul, h2, ← hx, map_mul, ← h1, _root_.mul_assoc, h3, _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.Flat.EigVb
