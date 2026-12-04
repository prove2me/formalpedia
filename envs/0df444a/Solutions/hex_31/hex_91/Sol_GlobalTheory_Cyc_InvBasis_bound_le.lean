-- Prove2me | solution 1 for GlobalTheory.Cyc.InvBasis.bound_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:36:40.578677+00:00
-- url     : https://prove2.me/submissions/3258a1d6-db36-4c9c-b397-2c93e2d923bf

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis
namespace GlobalTheory.Cyc.InvBasis
theorem _root_.solution (l : ℕ) [hl : Fact l.Prime] (s n : ℕ) :
    (l : ℝ) ^ (n * s) * ‖(n.factorial : ℤ_[l])‖⁻¹ ≤ ((l : ℝ) ^ ((s : ℝ) + 1 / ((l : ℝ) - 1))) ^ n := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  have h0 : (n.factorial : ℚ_[l]) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ‖(n.factorial : ℤ_[l])‖ = (l : ℝ) ^ (-(padicValNat l n.factorial : ℤ)) := by
    rw [PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation h0,
      Padic.valuation_natCast]
  have hv : ((l : ℝ) - 1) * (padicValNat l n.factorial : ℝ) ≤ n := by
    have h := sub_one_mul_padicValNat_factorial (p := l) n
    have h' : (l - 1) * padicValNat l n.factorial ≤ n := h ▸ Nat.sub_le _ _
    have h'' : (((l - 1) * padicValNat l n.factorial : ℕ) : ℝ) ≤ n := by exact_mod_cast h'
    rwa [Nat.cast_mul, Nat.cast_sub hl.out.one_lt.le, Nat.cast_one] at h''
  rw [hn, zpow_neg, inv_inv, zpow_natCast, ← pow_add, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  refine Real.rpow_le_rpow_of_exponent_le h1.le ?_
  have : (padicValNat l n.factorial : ℝ) ≤ 1 / ((l : ℝ) - 1) * n := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
  push_cast
  nlinarith
end GlobalTheory.Cyc.InvBasis
