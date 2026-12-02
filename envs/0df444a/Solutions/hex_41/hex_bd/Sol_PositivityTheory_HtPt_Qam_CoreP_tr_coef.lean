-- Prove2me | solution 1 for PositivityTheory.HtPt.Qam.CoreP.tr_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:06:39.179124+00:00
-- url     : https://prove2.me/submissions/efe8b530-13cf-45f2-9e79-0e59fe673dc4

import Mathlib
import Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
import Definitions.hex_61.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArtinSchreierCocycleRootStatement
import Definitions.hex_9b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleCocyclePullbackTransformStatement
import Definitions.hex_e0.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TruncatedExpansionPthPowerCoeffStatement
import Definitions.hex_cf.hex_73.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZeroSectionSurjectiveStatement
import Definitions.hex_b9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PowerSeriesExpansionInDeltaUniqueStatement
import Definitions.hex_e9.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_QamCore
import Theorems.hex_4c.hex_d3.Thm_P2M_PositivityTheory_HtPt_Qam_CoreP_trU_pull__53767cbc0620
import Theorems.hex_22.hex_e1.Thm_PositivityTheory_HtPt_Qam_CoreP_trU_congr
import Theorems.hex_82.hex_1d.Thm_PositivityTheory_HtPt_Qam_CoreP_sec_sum
import Theorems.hex_77.hex_71.Thm_PositivityTheory_HtPt_Qam_CoreP_le_sec
import Theorems.hex_17.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Coc_secZ_prZ
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_0b.hex_9a.Thm_GlobalTheory_T_power_series_expansion_in_delta_unique
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Coc
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Qam PositivityTheory.HtPt.Qam.CoreP
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0) (p : ℕ)
  (L : LB G.left) (a : Ym G x p ⟶ G.left)
namespace PositivityTheory.HtPt.Qam.CoreP
theorem _root_.solution (ha : secZ G x p ≫ a = pullback.fst G.hom x) (j j' : L.ι)
    (hA : prZ G x p ⁻¹ᵁ (pullback.fst G.hom x ⁻¹ᵁ L.U j ⊓ pullback.fst G.hom x ⁻¹ᵁ L.U j') ≤ a ⁻¹ᵁ (L.U j ⊓ L.U j'))
    (hB : prZ G x p ⁻¹ᵁ (pullback.fst G.hom x ⁻¹ᵁ L.U j ⊓ pullback.fst G.hom x ⁻¹ᵁ L.U j') ≤
      (prZ G x p ≫ pullback.fst G.hom x) ⁻¹ᵁ (L.U j ⊓ L.U j')) :
    ∃ u : Fin (p + 1) → Γ(pullback G.hom x, pullback.fst G.hom x ⁻¹ᵁ L.U j ⊓ pullback.fst G.hom x ⁻¹ᵁ L.U j'),
      (trU L a (prZ G x p ≫ pullback.fst G.hom x) j j' _ hA hB).val =
        ∑ i, ((prZ G x p).app _).hom (u i) * dltOn G x p _ ^ (i : ℕ) ∧ u 0 = 1 := by
  obtain ⟨u, hu, -⟩ := GlobalTheory.T.power_series_expansion_in_delta_unique X0 G k x p _ (trU L a (prZ G x p ≫ pullback.fst G.hom x) j j' _ hA hB).val
  refine ⟨u, hu, ?_⟩
  have hs := le_sec G x p (pullback.fst G.hom x ⁻¹ᵁ L.U j ⊓ pullback.fst G.hom x ⁻¹ᵁ L.U j')
  rw [← sec_sum G x p _ hs u, ← hu]
  have e : secZ G x p ≫ prZ G x p ≫ pullback.fst G.hom x = pullback.fst G.hom x := by
    rw [← Category.assoc, secZ_prZ, Category.id_comp]
  have h1 := trU_pull' L a (prZ G x p ≫ pullback.fst G.hom x) j j' _ hA hB (secZ G x p) _ hs
    (pullback.fst G.hom x) (pullback.fst G.hom x) ha e le_rfl le_rfl
  exact congrArg Units.val (h1.trans (trU_congr _ _ _ _ _ _ _))
end PositivityTheory.HtPt.Qam.CoreP
