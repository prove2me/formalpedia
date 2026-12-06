-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH.zetaV_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:28:39.506487+00:00
-- url     : https://prove2.me/submissions/77cebac8-070f-499f-9810-66e33a87186c

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_d7.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_ZeroBlockCoefficientInductionLeftStatement
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_3e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContentZetaSeriesStatement
import Definitions.hex_f4.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveVectorsContentDecompositionStatement
import Definitions.hex_3a.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIsotropicOrbitOfE0Statement
import Definitions.hex_26.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingLatticeMeasureStatement
import Definitions.hex_2f.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalRankOneZeroFibreVolumeStatement
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSiegelWeilUnramifiedMeasureStatement
import Definitions.hex_12.hex_7a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficientStatement
import Definitions.hex_16.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_PlaceIntegrals_InvOneSubBounds
import Theorems.hex_75.hex_ba.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_HH_qv_ge_two
import Theorems.hex_7d.hex_71.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_HH_inv_one_sub_bounds
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
theorem _root_.solution {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
    (v : HeightOneSpectrum (𝓞 F)) (s : ℕ) (hs : 2 ≤ s) :
    1 ≤ zetaV E v s ∧ zetaV E v s ≤ 1 + 4 * (1 / (qv v : ℝ) ^ 2) := by
  have hq := qv_ge_two v
  have hq1 : (1 : ℝ) ≤ (qv v : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (qv v : ℝ) := by linarith
  have hsq : (4 : ℝ) ≤ (qv v : ℝ) ^ 2 := by nlinarith
  have hu : ∀ t : ℕ, 2 ≤ t → ((qv v : ℝ) ^ t)⁻¹ ≤ 1 / (qv v : ℝ) ^ 2 := fun t ht => by
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hq1 ht)
  have hq4 : 1 / (qv v : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  unfold zetaV
  split_ifs with hf
  · have h1 := hu (2 * s) (by omega)
    obtain ⟨a, b', -, -⟩ := inv_one_sub_bounds (u := ((qv v : ℝ) ^ (2 * s))⁻¹) (by positivity) (h1.trans hq4)
    exact ⟨a, b'.trans (by linarith)⟩
  · have h1 := hu s hs
    obtain ⟨-, -, a, b'⟩ := inv_one_sub_bounds (u := ((qv v : ℝ) ^ s)⁻¹) (by positivity) (h1.trans hq4)
    exact ⟨a, b'.trans (by linarith)⟩
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
