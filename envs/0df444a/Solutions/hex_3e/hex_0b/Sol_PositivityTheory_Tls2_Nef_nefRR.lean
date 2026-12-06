-- Prove2me | solution 1 for PositivityTheory.Tls2.Nef.nefRR
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:37:40.010574+00:00
-- url     : https://prove2.me/submissions/599016bf-5a66-490a-95e3-4c8237445697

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
import Theorems.hex_0b.hex_34.Thm_GlobalTheory_CompanionTheory_NefLower_lower_of_pos
import Theorems.hex_27.hex_32.Thm_GlobalTheory_T_chart_lattice_dimension_upper
import Theorems.hex_ab.hex_5f.Thm_GlobalTheory_T_chart_lattice_le_span_norm
import Theorems.hex_8b.hex_da.Thm_GlobalTheory_T_chart_lattice_span_twist_shift
import Theorems.hex_5c.hex_dc.Thm_GlobalTheory_T_finiteDimensional_chart_lattice
import Theorems.hex_be.hex_b9.Thm_GlobalTheory_T_tendsto_of_asymptotic_bounds
import Theorems.hex_fc.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLatQ_eq_smul_one_a0692dd11672
import Theorems.hex_61.hex_1b.Thm_PositivityTheory_HtPt_Kra_kleiman_input_universe_zero
import Theorems.hex_b3.hex_58.Thm_PositivityTheory_HtPt_Ktw_k_twins
import Theorems.hex_a0.hex_ce.Thm_PositivityTheory_HtPt_Siua_siu_kodaira
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
namespace GlobalTheory.CompanionTheory.NefLower
theorem nef_sections_lower : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω] (y : (Σ k, ι k) → Ω) (D : ℕ) (a b : K → ℤ), 1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → NefOnGenericDeg (mCoordIdeal y) a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ((genDeg (mCoordIdeal y) D a : ℝ) - ε) * (n : ℝ) ^ D / (D.factorial : ℝ) ≤ (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a + b) 1) : ℝ) := by
  intro K _ ι _ Ω _ _ y D a b hD hV hB hN ε hε
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  by_cases hG : (genDeg (mCoordIdeal y) (d + 1) a : ℝ) ≤ ε
  · refine Eventually.of_forall fun n => ?_
    have h1 : ((genDeg (mCoordIdeal y) (d + 1) a : ℝ) - ε) * (n : ℝ) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
    exact h1.trans (Nat.cast_nonneg _)
  · obtain ⟨-, hK, hS⟩ := PositivityTheory.HtPt.Ktw.k_twins PositivityTheory.HtPt.Kra.kleiman_input_universe_zero
    exact lower_of_pos hK hS (PositivityTheory.HtPt.Siua.siu_kodaira hK hS) K ι Ω y d a b hV hB hN ε hε
      (not_le.mp hG)
end GlobalTheory.CompanionTheory.NefLower
end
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
theorem solution : GlobalTheory.CompanionTheory.Ar.Pub.NefRR := by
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
