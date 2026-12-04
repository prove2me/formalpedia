-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.isIrr_absIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:21:27.8905+00:00
-- url     : https://prove2.me/submissions/2afb1f1e-1516-447b-bb83-1da9295a4287

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Theorems.hex_4c.hex_ab.Thm_PI_XgCTieBrWork_Chars_char_eq_trace
import Theorems.hex_b0.hex_90.Thm_PI_XgCTieBrWork_Chars_char_ofGL
import Theorems.hex_3c.hex_73.Thm_PI_XgCTieBrWork_Chars_trace_map
import Theorems.hex_b4.hex_d3.Thm_PI_XgCTieBrWork_Chars_star_trace_inv
import Theorems.hex_7f.hex_85.Thm_PI_XgCTieBrWork_Chars_irr_of_finrank_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
namespace PI.XgCTieBrWork.Chars
theorem _root_.solution [Fintype G] {K : Type} [Field K] (σ : K →+* ℂ) (hB : PI.XgNamed.BrauerSplit) (z : K)
    (hz : IsPrimitiveRoot z (Fintype.card G)) {χc : G → ℂ} (hc : Formalism.L2.NT.IsIrrChar χc) :
    ∃ χ : G → K, Formalism.L2.DIV.IsAbsIrrChar χ ∧ (fun x => σ (χ x)) = χc := by
  classical
  obtain ⟨⟨n, ρc, htr⟩, hip⟩ := hc
  have hchar : ∀ x, (ofGL ρc).character x = χc x := fun x => by rw [char_ofGL, htr]
  haveI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have hfr := Representation.card_inv_mul_sum_char_mul_char_eq_finrank (ofGL ρc) (ofGL ρc)
  have hsum : ∑ g : G, (ofGL ρc).character g * (ofGL ρc).character g⁻¹ = (Nat.card G : ℂ) := by
    simp_rw [hchar]
    rw [Nat.card_eq_fintype_card, ← hip]
    unfold Formalism.L2.NT.ipG
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [htr x, htr x⁻¹, star_trace_inv]
  rw [hsum, inv_mul_cancel₀ (NeZero.ne _)] at hfr
  have h1 : Module.finrank ℂ (Representation.IntertwiningMap (ofGL ρc) (ofGL ρc)) = 1 := by
    exact_mod_cast hfr.symm
  have hirr := irr_of_finrank_one (ofGL ρc) h1
  obtain ⟨m, τ, τb, hτb, hmat, hσ⟩ := hB G K σ z hz n (ofGL ρc) hirr
  refine ⟨fun t => τ.character t, ⟨m, τb, hτb, fun t => ?_⟩, funext fun t => ?_⟩
  · show _ = algebraMap K _ (τ.character t)
    rw [char_eq_trace, hmat t, trace_map, char_eq_trace]
  · show σ (τ.character t) = χc t
    rw [hσ t, hchar]
end PI.XgCTieBrWork.Chars
