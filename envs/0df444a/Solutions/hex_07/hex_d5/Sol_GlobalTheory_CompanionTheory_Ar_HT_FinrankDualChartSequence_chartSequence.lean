-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence.chartSequence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:04:49.916027+00:00
-- url     : https://prove2.me/submissions/c336287a-0ab0-4165-aab9-0a7eaf65451c

import Mathlib
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_92.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDualPairingStatement
import Definitions.hex_50.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartTestPointStatement
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartNonUnitPStatement
import Definitions.hex_15.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDifferentBoundStatement
import Definitions.hex_c9.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartDivisibilityStatement
import Definitions.hex_16.hex_75.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectiveSplitModuloElementStatement
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_d9.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartSequenceHolds
import Theorems.hex_fc.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_HT_FinrankDualChartSequence_finrank_dual_eq_of_projective
import Theorems.hex_8d.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_HT_FinrankDualChartSequence_ringOfIntegers_mem_range
import Theorems.hex_e4.hex_2b.Thm_GlobalTheory_T_hodge_tate_chart_different_bound
import Theorems.hex_60.hex_84.Thm_GlobalTheory_T_hodge_tate_chart_divisibility
import Theorems.hex_e7.hex_83.Thm_GlobalTheory_T_hodge_tate_chart_dual_pairing
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_T_hodge_tate_chart_non_unit_p
import Theorems.hex_36.hex_0a.Thm_GlobalTheory_T_hodge_tate_chart_test_point
import Theorems.hex_3a.hex_04.Thm_GlobalTheory_T_projective_split_modulo_element


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence
namespace GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence
theorem _root_.solution : ChartSequence := by
  intro A K _ _ _ _ _ _ _ _ E _ _ c hc p R N _ Ω _ _ _ _ D κ m hdiv hT hproj
  have hκR : κ ∣ (p : A) ^ R := dvd_trans (dvd_mul_right _ _) hdiv
  have h1 := GlobalTheory.T.hodge_tate_chart_test_point A K E c hc p R N Ω D κ hκR hproj hT
  refine ⟨h1, ?_⟩
  intro σ d d' hd hd' hP1 hP2
  have hAK : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hnorm : ∀ (σ : E →+* K) (a : 𝓞 E), σ (a : E) ∈ (algebraMap A K).range :=
    fun σ a => ringOfIntegers_mem_range A K σ a
  obtain ⟨⟨i, hi⟩, -, hsplit⟩ := GlobalTheory.T.hodge_tate_chart_different_bound A K hAK E c hc p R N Ω D κ σ d m hnorm hd hdiv h1.2 hP2
  have hq := GlobalTheory.T.hodge_tate_chart_divisibility A K hAK E c hc p R N Ω D κ σ m (hnorm σ) hdiv h1.2
  have hq' := GlobalTheory.T.hodge_tate_chart_divisibility A K hAK E c hc p R N Ω D κ (σ.comp c.toRingHom) m (hnorm _) hdiv h1.2
  have hcomp := GlobalTheory.T.hodge_tate_chart_dual_pairing A K E c hc p R N Ω D κ σ d d' m i hdiv hd hd' h1.2 hP1 hP2 hT hi
  refine ⟨i, hi, hsplit i hi, fun x => ⟨?_, ?_⟩, hq.2.2⟩
  · rintro ⟨y, hy, hxy⟩
    by_cases hu : IsUnit (p : A)
    · obtain ⟨u, hu'⟩ := hu.pow m
      refine ⟨0, ((u⁻¹ : Aˣ) : A) • x, ?_⟩
      rw [map_zero, zero_add, ← hu', smul_smul, Units.mul_inv, one_smul]
    · haveI : Module.Finite A (D.omHT σ) := Module.Finite.iff_fg.2 hq.2.1
      haveI : Module.Finite A (D.omHT (σ.comp c.toRingHom)) := Module.Finite.iff_fg.2 hq'.2.1
      haveI := hP1
      haveI := hP2
      have hrank := GlobalTheory.T.hodge_tate_chart_non_unit_p A K E c hc p R N Ω D κ σ d d' hu hκR hd hd' hP1 hP2 hT
      rw [← finrank_dual_eq_of_projective A K (D.omHT (σ.comp c.toRingHom))] at hrank
      obtain ⟨r, hr⟩ := hsplit i hi
      let qL : (Fin N → A) →ₗ[A] D.omHT σ := LinearMap.codRestrict (D.omHT σ) (qLin D σ) hq.1
      refine GlobalTheory.T.projective_split_modulo_element A (Module.Dual A (D.omHT (σ.comp c.toRingHom))) (D.omHT σ) N ((p : A) ^ m)
        i r qL (by rw [add_comm]; exact hrank) hr ?_ ?_ x ⟨⟨y, hy⟩, Subtype.ext hxy⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, y', hy', e⟩ := hq.2.2 y hy
        exact ⟨x, ⟨y', hy'⟩, Subtype.ext e⟩
      · intro w
        obtain ⟨y, hy, e⟩ := hcomp w
        exact ⟨⟨y, hy⟩, Subtype.ext e⟩
  · rintro ⟨w, x', rfl⟩
    obtain ⟨y, hy, hy'⟩ := hcomp w
    refine ⟨y + D.q σ x', add_mem hy (hq.1 x'), ?_⟩
    have e1 := (qLin D σ).map_add (i w) (((p : A) ^ m) • x')
    have e2 := (qLin D σ).map_smul ((p : A) ^ m) x'
    change D.q σ _ = _
    change (qLin D σ) _ = _
    rw [e1, e2]
    change D.q σ (i w) + _ = _
    rw [hy', smul_add]
    rfl
end GlobalTheory.CompanionTheory.Ar.HT.FinrankDualChartSequence
