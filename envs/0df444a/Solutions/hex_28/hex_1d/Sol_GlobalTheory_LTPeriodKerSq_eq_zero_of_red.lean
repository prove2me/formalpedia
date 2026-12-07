-- Prove2me | solution 1 for GlobalTheory.LTPeriodKerSq.eq_zero_of_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:48:37.777323+00:00
-- url     : https://prove2.me/submissions/6cfff187-1379-499d-9ac4-3a6e67799204

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernel
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_d7.hex_59.Thm_GlobalTheory_AinfK_frobq_bijective
import Theorems.hex_4a.hex_a2.Thm_GlobalTheory_AinfK_frobq_inO
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_9b.hex_fa.Thm_GlobalTheory_Per_AinfComplete_eq_zero_of_haus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.Prism IsLocalRing
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LTPeriodKerSq
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.LTPeriodKerSq
theorem _root_.solution {π : ↥(OL K)} (hπ : Irreducible π) (r : ℕ) {ω : AK K}
    (hF : frobq K ω = inO K π * ω + ω ^ (r + 2)) (h0 : red K ω = 0) : ω = 0 := by
  have := complete_pi hπ
  have hπ0 : inO K π ≠ 0 := fun h => one_ne_zero (eq_zero_of_mul_pi hπ 1 (by rw [h, mul_zero]))
  have key : ∀ n : ℕ, inO K π ^ (n + 1) ∣ ω := fun n => by
    induction n with
    | zero =>
      rw [zero_add, pow_one, ← Ideal.mem_span_singleton, ← ker_red hπ]
      exact h0
    | succ n ih =>
      obtain ⟨y, rfl⟩ := ih
      obtain ⟨x, hx⟩ := (frobq_bijective K).2 (y + inO K π ^ (n * r + n + r) * y ^ (r + 2))
      rw [map_mul, map_pow, frobq_inO] at hF
      have h1 : frobq K y = frobq K (inO K π * x) := by
        refine mul_left_cancel₀ (pow_ne_zero (n + 1) hπ0) ?_
        rw [hF, map_mul, frobq_inO, hx]
        ring
      exact ⟨x, by rw [(frobq_bijective K).1 h1]; ring⟩
  exact GlobalTheory.Per.AinfComplete.eq_zero_of_haus (inO K π) ω fun n =>
    Ideal.mem_span_singleton.2 ((pow_dvd_pow _ n.le_succ).trans (key n))
end GlobalTheory.LTPeriodKerSq
