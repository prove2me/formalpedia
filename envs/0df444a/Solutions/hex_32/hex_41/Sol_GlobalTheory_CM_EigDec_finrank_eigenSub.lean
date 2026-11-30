-- Prove2me | solution 1 for GlobalTheory.CM.EigDec.finrank_eigenSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:19:06.076018+00:00
-- url     : https://prove2.me/submissions/51fd5b13-3bbb-4e7d-b2ef-d523b1620dd5

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_8a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisEigen
import Definitions.hex_4a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LieMultIffFinrank
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Theorems.hex_5c.hex_79.Thm_GlobalTheory_CM_EigDec_exists_oAct
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_a8.hex_96.Thm_GlobalTheory_LieEigen_finrank_of_lieMult
import Theorems.hex_dc.hex_dc.Thm_GlobalTheory_LieExt_lieMult_extend_iff
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_LiePull_lieMult_pull
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d8.hex_a1.Thm_GlobalTheory_T_existsUnique_differential_monHom_lieBasis
import Theorems.hex_a6.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Chart_finrank_of_lieMult
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.EigDec
namespace GlobalTheory.CM.EigDec
theorem _root_.solution {K : Type} [Field K] [NumberField K] {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P)
    {O : Type} [CommRing O] (act : OAct O P.A) (r : O →+* Module.End K (Fin F.P₀.g → K))
    (hr : ∀ a, F.IsDiffOf F (act.act a) (r a)) {k : Type} [Field k] (j : K →+* k) (χ : O →+* K) {N : ℕ}
    (hN : LieMult act (spMap (j.comp (algebraMap (𝓞 K) K))) (j.comp χ) N) :
    Module.finrank K (EigenSplit.eigenSub r χ) = N := by
  classical
  have hA : ∀ c : Fin F.P₀.g → K, IsLieComb c F.v (ReciprocityTheory.ChartRestriction.G.Chart.prodPts c F.v) :=
    fun c => ⟨fun i => Chart.spMap (Chart.scaleD (c i)) ≫ F.v i, fun i => rfl, rfl⟩
  have hB : ∀ (c : Fin F.P₀.g → K) w, IsLieComb c F.v w → w = ReciprocityTheory.ChartRestriction.G.Chart.prodPts c F.v := by
    rintro c w ⟨u, hu, rfl⟩
    show (List.ofFn u).prod = (List.ofFn fun i => Chart.spMap (Chart.scaleD (c i)) ≫ F.v i).prod
    congr 1
    congr 1
    funext i
    apply Over.OverMorphism.ext
    rw [hu i]
    rfl
  have hl : ∀ a, ∃ f₀ : F.P₀.A ⟶ F.P₀.A, IsMonHom f₀ ∧ f₀.left ≫ F.φ = F.φ ≫ (act.act a).left ∧
      ∀ M, F.IsDiffOf F (act.act a) M → ∀ c w, IsLieComb c F.v w → IsLieComb (M c) F.v (w ≫ f₀) :=
    fun a => (GlobalTheory.T.existsUnique_differential_monHom_lieBasis K P F P F (act.act a) (act.hom a)).2
  choose b hb he hlie using hl
  obtain ⟨act', hact'⟩ := exists_oAct F.fib.2.1 act b hb he
  have ha : ∀ a, (act'.act a).left ≫ F.φ = F.φ ≫ (act.act a).left := by
    intro a
    rw [hact']
    exact he a
  have hρ : ∀ a c, ReciprocityTheory.ChartRestriction.G.Chart.prodPts (r a c) F.v = ReciprocityTheory.ChartRestriction.G.Chart.prodPts c F.v ≫ act'.act a := by
    intro a c
    rw [hact']
    exact (hB _ _ (hlie a (r a) (hr a) c _ (hA c))).symm
  haveI : IsCommMonObj F.P₀.A := F.P₀.isAb.comm
  haveI : Smooth F.P₀.A.hom := by
    haveI := F.P₀.smoothDim
    exact SmoothOfRelativeDimension.smooth F.P₀.g F.P₀.A.hom
  have hN1 : LieMult act (spMap j ≫ spMap (algebraMap (𝓞 K) K)) (j.comp χ) N := by
    rw [← spMap_comp]
    exact hN
  have hN2 := (GlobalTheory.LiePull.lieMult_pull O (Sp (𝓞 K)) (Sp K) P.A F.P₀.A (spMap (algebraMap (𝓞 K) K)) F.φ act act'
    F.fib.2.1 ha k (spMap j) (j.comp χ) N).mpr hN1
  have hN3 := (GlobalTheory.LieExt.lieMult_extend_iff j F.P₀.A act' χ N).mp hN2
  have hN4 := (GlobalTheory.LiePull.lieMult_pull O (Sp (𝓞 K)) (Sp K) P.A F.P₀.A (spMap (algebraMap (𝓞 K) K)) F.φ act act'
    F.fib.2.1 ha K (𝟙 _) χ N).mp hN3
  rw [Category.id_comp] at hN4
  exact GlobalTheory.LieEigen.finrank_of_lieMult F.fib.2.1 F.basis ha hρ hN4
end GlobalTheory.CM.EigDec
