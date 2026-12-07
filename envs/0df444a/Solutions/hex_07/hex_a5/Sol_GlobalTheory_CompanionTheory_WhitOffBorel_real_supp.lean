-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitOffBorel.real_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:55:05.653097+00:00
-- url     : https://prove2.me/submissions/4f1a334d-5374-4276-b0b4-bc96b0c23d4b

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtensionStatement
import Definitions.hex_25.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtensionStatement
import Definitions.hex_2f.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGaloisStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisConjugateStatement
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Definitions.hex_fc.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBoundedStatement
import Definitions.hex_19.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenNormImageUnitsStatement
import Definitions.hex_66.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventuallyStatement
import Definitions.hex_7a.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtensionStatement
import Definitions.hex_be.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependenceStatement
import Definitions.hex_17.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNonvanishingCharacterStatement
import Definitions.hex_ad.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasurabilityStatement
import Definitions.hex_34.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisInvarianceStatement
import Definitions.hex_66.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerIntegrableQuadraticStatement
import Definitions.hex_87.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuousQuadraticStatement
import Definitions.hex_63.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportBoundQuadraticStatement
import Definitions.hex_7d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerCentralTwistStatement
import Definitions.hex_3f.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialCharacterExtension
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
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
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitOffBorel
namespace GlobalTheory.CompanionTheory.WhitOffBorel
theorem _root_.solution {X Y δ p q M R : ℝ} (hX : 0 < X) (hY : 0 < Y) (hδ : 0 < δ) (hp : 0 < p)
    (hq : 0 ≤ q) (hpM : p ≤ M) (hqM : q ≤ M)
    (h : (X * Y * δ / (Y * p)) ^ 2 * (X * Y * δ)⁻¹ ≤ R * max 1 ((q / p) ^ 2)) :
    X / Y ≤ max 1 (|R| * M ^ 2 / δ) := by
  have e : (X * Y * δ / (Y * p)) ^ 2 * (X * Y * δ)⁻¹ = (X / Y) * δ / p ^ 2 := by
    field_simp
  rw [e] at h
  have hM : 0 < M := hp.trans_le hpM
  have hm : max 1 ((q / p) ^ 2) ≤ M ^ 2 / p ^ 2 := by
    refine max_le ?_ ?_
    · rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hp.le hpM 2
    · rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hq hqM 2) (by positivity)
  have h3 : (X / Y) * δ / p ^ 2 ≤ |R| * (M ^ 2 / p ^ 2) :=
    h.trans ((mul_le_mul_of_nonneg_right (le_abs_self R) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hm (abs_nonneg R)))
  have h4 : (X / Y) * δ ≤ |R| * M ^ 2 := by
    have hp2 : 0 < p ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right h3 hp2.le
    have e1 : (X / Y) * δ / p ^ 2 * p ^ 2 = (X / Y) * δ := by field_simp
    have e2 : |R| * (M ^ 2 / p ^ 2) * p ^ 2 = |R| * M ^ 2 := by field_simp
    rwa [e1, e2] at this
  exact le_max_of_le_right ((le_div_iff₀ hδ).2 h4)
end GlobalTheory.CompanionTheory.WhitOffBorel
