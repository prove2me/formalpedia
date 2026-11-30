-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.gramHead_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:29:04.88451+00:00
-- url     : https://prove2.me/submissions/bb3f7967-2807-4be1-b4cf-34c14549d985

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_cb.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvariance
import Theorems.hex_b2.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramOf_mul_of_preserves
import Theorems.hex_8e.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_PB_sigForm_apply_ne_zero
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_gramHead_det_ne_zero_of_triangular
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_T_flag_domain_unitary_triangular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open Matrix Topology
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution (N j : ℕ) (hj : j ≤ N) (g : Matrix (Fin N) (Fin N) ℂ)
    (hg : InFlagDomain N j g) (k : ℕ) : (gramHead (sigForm N j) k g).det ≠ 0 := by
  obtain ⟨u, b, hu, hb, hbu, hug⟩ := GlobalTheory.T.flag_domain_unitary_triangular N j hj g hg
  have e : gramHead (sigForm N j) k g = gramHead (sigForm N j) k b := by
    unfold gramHead
    rw [← hug, gramOf_mul_of_preserves _ _ _ hu]
  rw [e]
  exact gramHead_det_ne_zero_of_triangular _ (sigForm_apply_ne_zero N j) k b hb hbu
end GlobalTheory.CompanionTheory.Ar.PB
