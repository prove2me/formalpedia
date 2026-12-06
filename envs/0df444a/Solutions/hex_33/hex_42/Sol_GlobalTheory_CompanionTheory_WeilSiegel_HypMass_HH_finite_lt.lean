-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH.finite_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:49.397006+00:00
-- url     : https://prove2.me/submissions/7ad627ce-c4b1-47ef-8fa7-5d7f9f1bb81d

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
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b9.hex_84.Thm_GlobalTheory_T_contDiffOn_chart_globalWhittakerCoefficient
import Theorems.hex_65.hex_d8.Thm_GlobalTheory_T_local_siegel_weil_unramified_measure
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ p : ℕ, 1 ≤ p → 2 * p < M → ∀ (h₀ : ∀ a b : Fin p, σ ((0 : Matrix (Fin p) (Fin p) E) b a) = (0 : Matrix (Fin p) (Fin p) E) a b) (d : ℕ) (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)), IsStdV v lam → ∀ (m : HermR (Fv F v) σ p → Measure (Fin p → Fin M → Fv F v ⊗[F] E)), IsGramFibFree (Fv F v) σ J p (coordW (Fv F v) b lam p M) (coordHerm (Fv F v) σ b lam p) m → m (hermOf (Fv F v) σ (0 : Matrix (Fin p) (Fin p) E) h₀) (latV b v) < ⊤ := by
  intro F E _ _ _ _ _ σ hσ M J hJ p hp hM h₀ d b v lam hlam m hm
  have hL := GlobalTheory.T.contDiffOn_chart_globalWhittakerCoefficient F E σ hσ d b p M v
  exact lt_top_iff_ne_top.2 (GlobalTheory.T.local_siegel_weil_unramified_measure F E σ hσ M J hJ p hp hM d b v lam hlam m hm _ (latV b v) hL.1 hL.2).2.1
end GlobalTheory.CompanionTheory.WeilSiegel.HypMass.HH
