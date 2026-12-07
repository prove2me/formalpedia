-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckePartial.half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:19:52.620149+00:00
-- url     : https://prove2.me/submissions/62c17a2a-12f2-4d05-8799-86dc24b5f1c8

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_5d.hex_19.Def_GroundTheory_GlobalFields_TateThesis_FiniteOrderParams
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalFunctionalEquationH1
import Theorems.hex_73.hex_8e.Thm_GlobalTheory_CompanionTheory_HeckePartial_lf_ne_zero
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_CompanionTheory_HeckePartial_euler
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar partialLFunction coe_localChar continuous_localChar)
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckePartial
namespace GlobalTheory.CompanionTheory.HeckePartial
theorem _root_.solution (hE : E2) (hU : ∀ (c : HeckeCharacter ℚ) (v : Pl), IsUnit1 (localChar c v)) (c : HeckeCharacter ℚ) (S : Finset Pl)
    (hS : ∀ v ∉ S, IsUnramifiedChar (localChar c v)) {s : ℂ} (hs : 1 < s.re) :
    c.LFunction s * ∏ v ∈ S, (localLFactor (localChar c v) s)⁻¹ = Lp c S s := by
  rw [euler hE c S hS hs, mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun v _ => mul_inv_cancel₀ (lf_ne_zero (hU c v) (by linarith)), mul_one]
end GlobalTheory.CompanionTheory.HeckePartial
