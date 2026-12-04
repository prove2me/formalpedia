-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.SplitIdeals.br_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:57:49.394313+00:00
-- url     : https://prove2.me/submissions/74b6daa5-a185-4a73-994e-32f5f97f6033

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Theorems.hex_a4.hex_97.Thm_GlobalTheory_CompanionTheory_SW_SplitIdeals_br_repr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.SplitIdeals
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
namespace GlobalTheory.CompanionTheory.SW.SplitIdeals
theorem _root_.solution (B : Module.Basis (Fin 2) K A) (hB0 : B 0 = 1) (e : K) (h2 : (2 : K) ≠ 0)
    (he : e ≠ 0) {a b a' b' : K} (h : br (B 1) e a b = br (B 1) e a' b') : a = a' ∧ b = b' := by
  have h0 := (br_repr B hB0 e a b).1
  have h1 := (br_repr B hB0 e a b).2
  rw [h, (br_repr B hB0 e a' b').1] at h0
  rw [h, (br_repr B hB0 e a' b').2] at h1
  field_simp at h0 h1
  exact ⟨mul_left_cancel₀ h2 (by linear_combination -h0 - h1),
    mul_left_cancel₀ h2 (by linear_combination -h0 + h1)⟩
end GlobalTheory.CompanionTheory.SW.SplitIdeals
