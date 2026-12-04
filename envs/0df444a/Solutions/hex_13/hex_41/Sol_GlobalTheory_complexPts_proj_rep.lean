-- Prove2me | solution 1 for GlobalTheory.complexPts_proj_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:31:15.23031+00:00
-- url     : https://prove2.me/submissions/0ef9fd80-4e2b-4789-967c-1768a1e78fd9

import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeAppLEChartIff
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_f7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveProjectiveEmbedding
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_53.hex_04.Thm_GlobalTheory_Points_PtsOver_isClosedEmbedding_map
import Theorems.hex_73.hex_6f.Thm_GlobalTheory_ProjSpace_span_range_eq_top_iff_ne_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points GlobalTheory.CxPts
open scoped LinearAlgebra.Projectivization
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (k : Type) [CommRing k] (X : Scheme.{0}) (p : X ⟶ Sp k) (σ : k →+* ℂ) (N : ℕ) (i : X ⟶ PSpace k N) [IsClosedImmersion i], i ≫ PSpace.str k N = p → ∃ F : CxPts p σ → ℙ ℂ (Fin (N + 1) → ℂ), Function.Injective F ∧ ∀ (a : Fin (N + 1)) (y : CxPts p σ), y ∈ ptsIn p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a) → ∃ h : (fun j => ev p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a) (GlobalTheory.ProjSpace.pullRatio i _ a le_rfl j) y) ≠ 0, F y = Projectivization.mk ℂ _ h := by
  intro k _ X p σ N i _ hi
  classical
  have hm : Function.Injective (PtsOver.map i hi (spMap σ)) :=
    (PtsOver.isClosedEmbedding_map i hi (spMap σ)).injective
  choose v hv using fun y : CxPts p σ => projPt_surjective σ (PtsOver.map i hi (spMap σ) y)
  have hv1 : ∀ y : CxPts p σ, y.1 ≫ i = GlobalTheory.ProjSpace.pt σ (v y).1 (v y).2 := fun y =>
    (congrArg Subtype.val (hv y)).symm
  refine ⟨fun y => Projectivization.mk ℂ (v y).1
    (GlobalTheory.ProjSpace.span_range_eq_top_iff_ne_zero.1 (v y).2), ?_, ?_⟩
  · intro y y' h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h
    apply hm
    rw [← hv y, ← hv y']
    exact ((projPt_eq_iff σ _ _).2 ⟨c, hc.symm⟩).symm
  · intro a y hy
    have hy' : ⊤ ≤ GlobalTheory.ProjSpace.pt σ (v y).1 (v y).2 ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a := by
      rw [← hv1 y]; exact hy
    have hu : IsUnit ((v y).1 a) := (le_pt_preimage_chart_iff σ _ _ a).1 hy'
    have hval : ∀ j, ev p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a)
        (GlobalTheory.ProjSpace.pullRatio i _ a le_rfl j) y = (v y).1 j * Ring.inverse ((v y).1 a) := by
      intro j
      change valR y.1 _ _ = _
      rw [GlobalTheory.ZH.LinFrame.valR_pullRatio y.1 i le_rfl hy j, hv1 y]
      exact valR_pt_ratio σ _ _ hu j
    have hw : (fun j => ev p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a)
        (GlobalTheory.ProjSpace.pullRatio i _ a le_rfl j) y) = Ring.inverse ((v y).1 a) • (v y).1 := by
      funext j; rw [hval, Pi.smul_apply, smul_eq_mul, mul_comm]
    have h0 : (fun j => ev p σ (i ⁻¹ᵁ GlobalTheory.ProjSpace.chart k N a)
        (GlobalTheory.ProjSpace.pullRatio i _ a le_rfl j) y) ≠ 0 := by
      intro h0
      have := congrFun h0 a
      rw [hval, Ring.mul_inverse_cancel _ hu] at this
      exact one_ne_zero this
    refine ⟨h0, ?_⟩
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(v y).1 a, ?_⟩
    rw [hw, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
end GlobalTheory
