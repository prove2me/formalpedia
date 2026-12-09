-- Prove2me | solution 2 for PositivityTheory.Tls2.Nef.nefRR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T18:43:07.034398+00:00
-- url     : https://prove2.me/submissions/19b831d5-bb5c-4293-9805-9304b5674af3

import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Definitions.hex_12.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeLeSpanNormStatement
import Definitions.hex_b5.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeSpanTwistShiftStatement
import Definitions.hex_63.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimensionalChartLatticeStatement
import Definitions.hex_dc.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankLeAddOfMem
import Definitions.hex_f4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartLatticeDimensionUpperStatement
import Definitions.hex_a2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoOfAsymptoticBoundsStatement
import Definitions.hex_e4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefSectionsAsymptotic
import Definitions.hex_72.hex_eb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_NefDivisors_NefRR
import Theorems.hex_67.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Pub_NefRRModel_nefRR_dimZero
import Theorems.hex_22.hex_25.Thm_GlobalTheory_CompanionTheory_NefLower_nef_sections_lower
import Theorems.hex_27.hex_32.Thm_GlobalTheory_T_chart_lattice_dimension_upper
import Theorems.hex_ab.hex_5f.Thm_GlobalTheory_T_chart_lattice_le_span_norm
import Theorems.hex_8b.hex_da.Thm_GlobalTheory_T_chart_lattice_span_twist_shift
import Theorems.hex_5c.hex_dc.Thm_GlobalTheory_T_finiteDimensional_chart_lattice
import Theorems.hex_be.hex_b9.Thm_GlobalTheory_T_tendsto_of_asymptotic_bounds
import Theorems.hex_9b.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_finrank_eq_beef6e4ea699
import Theorems.hex_fc.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLatQ_eq_smul_one_a0692dd11672


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Nef
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
namespace PositivityTheory.Tls2.Nef
theorem _root_.solution : GlobalTheory.CompanionTheory.Ar.Pub.NefRR := by
  intro K _ ι _ Ω _ _ y D a hV hB hN
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · exact GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.nefRR_dimZero y a hV hB
  obtain ⟨e, c, hc, hmem⟩ := GlobalTheory.T.chart_lattice_span_twist_shift K ι Ω y D hV hB
  have hinj : Function.Injective (LinearMap.mulLeft ℚ c) := mul_right_injective₀ hc
  have hle : ∀ τ : ℕ, (Submodule.span ℚ (chartLatNm y a τ : Set Ω)).map (LinearMap.mulLeft ℚ c) ≤
      chartLatQ y ((τ : ℤ) • a + fun k => (e k : ℤ)) 1 := by
    intro τ
    rintro _ ⟨s, hs, rfl⟩
    exact hmem a τ s hs
  have hfd : ∀ τ : ℕ, FiniteDimensional ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω)) := by
    intro τ
    haveI := GlobalTheory.T.finiteDimensional_chart_lattice K ι Ω y D ((τ : ℤ) • a + fun k => (e k : ℤ)) hV
    haveI : FiniteDimensional ℚ ((Submodule.span ℚ (chartLatNm y a τ : Set Ω)).map (LinearMap.mulLeft ℚ c)) :=
      Submodule.finiteDimensional_of_le (hle τ)
    exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ hinj _).symm
  have hup : ∀ τ : ℕ, Module.finrank ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω)) ≤
      Module.finrank ℚ (chartLatQ y ((τ : ℤ) • a + fun k => (e k : ℤ)) 1) := by
    intro τ
    haveI := GlobalTheory.T.finiteDimensional_chart_lattice K ι Ω y D ((τ : ℤ) • a + fun k => (e k : ℤ)) hV
    rw [(Submodule.equivMapOfInjective _ hinj (Submodule.span ℚ (chartLatNm y a τ : Set Ω))).finrank_eq]
    exact Submodule.finrank_mono (hle τ)
  have hlow : ∀ τ : ℕ, Module.finrank ℚ (chartLatQ y ((τ : ℤ) • a + 0) 1) ≤
      Module.finrank ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω)) := by
    intro τ
    haveI := hfd τ
    have hsub : chartLatQ y ((τ : ℤ) • a + 0) 1 ≤ Submodule.span ℚ (chartLatNm y a τ : Set Ω) := by
      rw [add_zero, ← chartLatQ_eq_smul_one]
      exact GlobalTheory.T.chart_lattice_le_span_norm K ι Ω y a τ
    exact Submodule.finrank_mono hsub
  refine ⟨hfd, ?_⟩
  apply GlobalTheory.T.tendsto_of_asymptotic_bounds (fun τ => (Module.finrank ℚ (Submodule.span ℚ (chartLatNm y a τ : Set Ω)) : ℝ)) _ D
  · intro ε hε
    filter_upwards [GlobalTheory.CompanionTheory.NefLower.nef_sections_lower K ι Ω y D a 0 hD hV hB hN ε hε] with n hn
    exact hn.trans (by exact_mod_cast hlow n)
  · intro ε hε
    filter_upwards [GlobalTheory.T.chart_lattice_dimension_upper K ι Ω y D a (fun k => (e k : ℤ)) hD hV hB hN ε hε] with n hn
    exact le_trans (by exact_mod_cast hup n) hn
end PositivityTheory.Tls2.Nef
