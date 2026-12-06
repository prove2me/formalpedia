-- Prove2me | solution 2 for GlobalTheory.IntTerm.exists_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:47:41.488978+00:00
-- url     : https://prove2.me/submissions/163e3b2a-84d4-4175-857c-0447d31f6452

import Mathlib
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Theorems.hex_54.hex_88.Thm_Formalism_BasicNotions_bridge_star_holds
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D} {u u' : D.what₂.Word}
namespace GlobalTheory.IntTerm
theorem _root_.solution (u u' : D.what₂.Word) : ∃ ζ : D.host.E, ζ ≠ 0 ∧
    ζ * starRingEnd D.host.E ζ = ((D.mem u).A.T : D.host.E) * ((D.mem u').A.T : D.host.E) := by
  have k (u : D.what₂.Word) : ∃ π : D.host.E, π ≠ 0 ∧ π * star π = ((D.mem u).A.T : D.host.E) := by
    obtain ⟨π, -, h, -⟩ := D.T_norm u
    refine ⟨π, fun e => ?_, by rw [bridge_star_holds D.R D.host]; exact h⟩
    have h2 := D.cOf_eq u
    rw [← h, e, zero_mul, mul_zero, ← D.sp_T] at h2
    exact D.sp.T_prime.ne_zero (Nat.cast_eq_zero.1 h2.symm)
  obtain ⟨a, ha, e⟩ := k u
  obtain ⟨b, hb, f⟩ := k u'
  exact ⟨a * b, mul_ne_zero ha hb, by rw [← e, ← f, starRingEnd_apply, star_mul]; ring⟩
end GlobalTheory.IntTerm
