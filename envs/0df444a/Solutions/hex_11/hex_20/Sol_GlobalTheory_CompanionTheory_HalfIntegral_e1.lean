-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegral.e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:09.874197+00:00
-- url     : https://prove2.me/submissions/20b5d8c3-1321-428d-92be-ac02417bfa49

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_79.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdUniformizerEqOne
import Theorems.hex_39.hex_74.Thm_GlobalTheory_CompanionTheory_HalfIntegral_pOf_eq_prime
import Theorems.hex_8e.hex_5b.Thm_GlobalTheory_CompanionTheory_HalfIntegral_coe_localChar_unifUnit
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open Ad3 Ad3.S
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar)
open GroundTheory.Global.RationalSymbol (prime)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral
namespace GlobalTheory.CompanionTheory.HalfIntegral
theorem _root_.solution : E1 := by
  unfold E1
  intro c hc M₀ hM₀
  obtain ⟨N, hN, χ, -, hχ⟩ := DirichletHecke.exists_heckeCharacter_eq hc
  haveI : NeZero (N * M₀) := ⟨Nat.mul_ne_zero (NeZero.ne N) (Nat.pos_iff_ne_zero.mp hM₀)⟩
  refine ⟨N * M₀, inferInstance, DirichletCharacter.changeLevel (dvd_mul_right N M₀) χ,
    dvd_mul_left M₀ N, ?_⟩
  intro v hv
  rw [pOf_eq_prime] at hv ⊢
  rw [coe_localChar_unifUnit _ v hv, DirichletHecke.heckeCharacter_changeLevel, hχ]
end GlobalTheory.CompanionTheory.HalfIntegral
