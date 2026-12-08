-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.exists_signed_seed_schedule
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T20:40:03.405191+00:00
-- url     : https://prove2.me/submissions/459399e8-658e-44db-9ef4-796e643f5ef5

import Mathlib
import Definitions.hex_1e.hex_55.Def_BorderChosen433D01
import Definitions.hex_c2.hex_b1.Def_BorderChosen433D02
import Definitions.hex_0c.hex_29.Def_BorderChosen433D03
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_0a.hex_62.Def_BorderMachine433D02
import Definitions.hex_c6.hex_46.Def_BorderMachine433D04
import Definitions.hex_29.hex_51.Def_BorderPhysical433D01
import Definitions.hex_e5.hex_f7.Def_BorderPhysical433D02
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Theorems.hex_3c.hex_a8.Thm_OAI_Computability_BorderVNP_CellPrivate_translateClock_physical
import Theorems.hex_fd.hex_60.Thm_OAI_Computability_BorderVNP_Diagonal_JointSchedule_eventually_fixed_signed_sites
import Theorems.hex_d3.hex_b3.Thm_OAI_Computability_BorderVNP_Diagonal_exists_selected_physical_schedule
import Theorems.hex_f8.hex_ac.Thm_OAI_Computability_BorderVNP_PackedHistoryCircuit_Normalized_SelectedSchedule_eventually_native_seed
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.CoverLorentzIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The group cardinal equals the number of congruence tile addresses. -/
theorem deck_card (d : ℕ) : Nat.card (Deck d) = tileCount d := rfl

end Cover

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

open Filter

/-- A fixed polynomial in the logarithm fits within the input length,
with a threshold independent of every private computation or message. -/
theorem eventually_polylog_le (A k : ℕ) : ∀ᶠ n : ℕ in atTop, A * (n.log2 + 1)^k ≤ n := by
  have hk := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (r := 2) (by norm_num)).def (c := ((A+1 : ℕ) : ℝ)⁻¹ / 2^k) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hk
  filter_upwards [eventually_ge_atTop (2^(max L 1))] with n hn
  have hn0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have hlarge : max L 1 ≤ n.log2 := (Nat.le_log2 hn0.ne').mpr hn
  have hpos : 1 ≤ n.log2 := (le_max_right _ _).trans hlarge
  have hh := hL n.log2 ((le_max_left ..).trans hlarge)
  simp only [Real.norm_eq_abs, abs_pow, abs_of_nonneg (show 0 ≤ (n.log2 : ℝ) by positivity), abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))] at hh
  have hreal : ((A+1 : ℕ) : ℝ) * 2^k * (n.log2 : ℝ)^k ≤ (2:ℝ)^n.log2 := by
    have hp : 0 < ((A+1 : ℕ) : ℝ) := by positivity
    have htwo : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ ((A+1 : ℕ) : ℝ) * 2^k * (((A+1 : ℕ) : ℝ)⁻¹ / 2^k * (2:ℝ)^n.log2) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (2:ℝ)^n.log2 := by field_simp
  have hnat : (A+1) * 2^k * n.log2^k ≤ 2^n.log2 := by exact_mod_cast hreal
  calc
    A * (n.log2 + 1)^k ≤ (A+1) * (2*n.log2)^k := by gcongr <;> omega
    _ = (A+1) * 2^k * n.log2^k := by rw [mul_pow, Nat.mul_assoc]
    _ ≤ 2^n.log2 := hnat
    _ ≤ n := (Nat.le_log2 hn0.ne').mp le_rfl

end BurstRAM

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.RationalHitting.Tabulation
section

namespace OAI

namespace RationalHitting.StackLanguage
open Function

lemma listCode_length_le {A : Type} (ca : A → List Bool) (l : List A) (B : ℕ)
    (h : ∀ a∈l,(ca a).length≤B) : (listCode ca l).length≤l.length*(2*B+1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht := ih (by intro b hb; exact h b (by simp [hb]))
    simp
    nlinarith only [ht,ha]

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage
open Function

namespace Feasible

end Feasible

namespace Feasible
variable {A B : Type} {ca : A → List Bool} {cb : B → List Bool} {f : A × ℕ → B}

end Feasible
end RationalHitting.StackLanguage

namespace RationalHitting.StackLanguage

export Coding (code)

namespace Poly
open Function
variable {A B C D : Type} [Coding A] [Coding B] [Coding C] [Coding D]




end Poly
end RationalHitting.StackLanguage

end OAI

end

-- OAI.Computability.BorderVNP.TeamScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Each exterior link retains the indicated power of the input length. -/
theorem link_lower {ξ e : ℝ} {R n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hRe : (R : ℝ) ≤ (n : ℝ) ^ e) :
    width n (1 - ξ - e) ≤ link ξ R n := by
  rw [link, Nat.le_div_iff_mul_le hR, width, width]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (1 - ξ - e) * (n : ℝ) ^ e := mul_le_mul
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) hRe (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- For any fixed number of literal fields, all their deliveries are eventually
smaller than the exterior budget, uniformly in the team size. -/
theorem eventually_literals_le {α ξ : ℝ} (h : ξ < α / 3) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, c * r * literal α n ≤ exterior ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1 - α / 3 < 1 - ξ by linarith) c] with n hn
  have hc : c * literal α n ≤ width n (1 - ξ) := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left
      (Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - α / 3)))
      (by positivity : 0 ≤ (c : ℝ))).trans hn
  intro r
  simpa [exterior, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left r hc

/-- With a positive pack exponent the team graph eventually contains arbitrarily
many vertices. This ensures there are intermediate teams for physical relay routing. -/
theorem eventually_many_teams {α : ℝ} (hα : 0 < α) (τ : ℝ) {K : ℕ} (hK : 0 < K) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ teams α τ K n := by
  have h := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (m : ℝ)] with n hn
  exact (Nat.le_floor hn).trans (Nat.le_mul_of_pos_right _ (pow_pos hK _))

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

end TeamScales

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Filter

/-- Any fixed power of the product-label count fits the prescribed exponent
with a small allowance for the alphabet rounding. -/
theorem eventually_labelCount_power {α : ℝ} (hα : 0 < α) (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (labelCount α a n : ℝ)^k ≤ (n : ℝ)^(4*α*a*k) := by
  filter_upwards [TeamScales.eventually_rpow_gap (show 3*α < 4*α by linarith) 2,
    eventually_ge_atTop 1] with n hg hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ)^(3*α) := Real.one_le_rpow hn' (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(3*α) by positivity)
  have h : (alphabet α n : ℝ) ≤ (n:ℝ)^(4*α) := by unfold alphabet; linarith
  calc
    _ ≤ (((n:ℝ)^(4*α))^a)^k := by unfold labelCount; push_cast; gcongr
    _ = _ := by
      rw [← Real.rpow_natCast _ a, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdvice
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

private theorem eventually_rpow_le_stretch {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n : ℝ) ^ a ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by
  have hs := (tendsto_rpow_atTop hσ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ho := ((isLittleO_rpow_exp_pos_mul_atTop (a / σ)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).comp_tendsto hs).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ho] with n hn
  change ‖((n : ℝ) ^ σ) ^ (a / σ)‖ ≤ 1 / 2 * ‖Real.exp (Real.log 2 * (n : ℝ) ^ σ)‖ at hn
  rw [← Real.rpow_mul (Nat.cast_nonneg _), show σ * (a / σ) = a by field_simp,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    at hn
  linarith

private theorem clog_stretch_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 ≤ ρ) :
    ∀ᶠ n : ℕ in atTop, Nat.clog 2 (stretch ρ n + 1) ≤ stretch σ n := by
  filter_upwards [eventually_rpow_le_stretch hσ ρ, eventually_ge_atTop 1] with n hn hnpos
  have hone := Real.one_le_rpow (show 1 ≤ (n : ℝ) by exact_mod_cast hnpos) hρ
  have hf := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) ^ σ))
  change _ < (stretch σ n : ℝ) + 1 at hf
  have hexp : (n : ℝ) ^ ρ ≤ (stretch σ n : ℝ) := by
    linarith
  have hlt : (n : ℝ) ^ ρ < (stretch σ n : ℝ) := by
    by_cases heq : (n : ℝ) ^ ρ = 1
    · have h : 2 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ) := by linarith
      have hh : 2 ≤ stretch σ n := Nat.le_floor h
      rw [heq]
      exact_mod_cast (by omega : 1 < stretch σ n)
    · linarith
  have hb := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt
  rw [Real.rpow_natCast] at hb
  have hlo := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ρ))
  change (stretch ρ n : ℝ) ≤ _ at hlo
  have hlt' : stretch ρ n < 2 ^ stretch σ n := by exact_mod_cast hlo.trans_lt hb
  exact Nat.clog_le_of_le_pow hlt'

/-- A single threshold in `n` suffices for all sufficiently small quantities
with a *fixed* polynomial bound in `M`, including their constant factors.
The coefficients and exponents of the polynomial may depend on the chosen
shortening, field characteristic, and fixed algorithm. -/
theorem advice_polynomial_lt_batch {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) (A d : ℕ) :
    ∀ᶠ n : ℕ in atTop, A * adviceScale σ ρ n ^ d < stretch ρ n := by
  have hgap := (tendsto_rpow_atTop (sub_pos.mpr hσρ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  let K : ℕ := A * 3 ^ d + 2
  filter_upwards [clog_stretch_le hσ (hσ.trans hσρ).le, eventually_rpow_le_stretch hσ 1,
    hgap.eventually_ge_atTop (d + (K : ℝ) + 1), eventually_ge_atTop 1] with n hlog hn hgap hnpos
  rw [Real.rpow_one] at hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
  have hpos := zero_lt_one.trans_le hn'
  let x : ℝ := (n : ℝ) ^ σ
  have hx : 1 ≤ x := Real.one_le_rpow hn' hσ.le
  have hm : (adviceScale σ ρ n : ℝ) ≤ 3 * 2 ^ x := by
    have hb := Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) ^ σ))
    have hb' : (stretch σ n : ℝ) ≤ 2 ^ x := hb
    have hl' : (Nat.clog 2 (stretch ρ n + 1) : ℝ) ≤ stretch σ n := by exact_mod_cast hlog
    simp only [adviceScale, Nat.cast_add]
    change 2 * (n : ℝ) ≤ 2 ^ x at hn
    linarith
  have hKnat : K ≤ 2 ^ K := (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hK : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKnat
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hdom : x * d + K ≤ (n : ℝ) ^ ρ := by
    have hg := mul_le_mul_of_nonneg_right hgap hxpos.le
    change (_ : ℝ) * x ≤ (n : ℝ) ^ (ρ - σ) * (n : ℝ)^σ at hg
    rw [← Real.rpow_add hpos, sub_add_cancel] at hg
    have hKx := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg K)
    nlinarith
  have hbig : (A : ℝ) * (adviceScale σ ρ n : ℝ) ^ d + 1 < (2 : ℝ) ^ ((n : ℝ) ^ ρ) := by
    let y : ℝ := 2 ^ (x * d)
    have hy : 1 ≤ y := Real.one_le_rpow (by norm_num) (by positivity)
    have hpd := pow_le_pow_left₀ (Nat.cast_nonneg _) hm d
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ)^x) d, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at hpd
    have hp := mul_le_mul_of_nonneg_left hpd (Nat.cast_nonneg A)
    calc
      _ < (K : ℝ) * y := by
        change (A : ℝ) * _ ≤ (A : ℝ) * (3 ^ d * y) at hp
        simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith
      _ ≤ (2 : ℝ) ^ (K : ℝ) * y := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (2 : ℝ) ^ (x * d + K) := by rw [Real.rpow_add (by norm_num)]; dsimp [y]; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hdom
  exact Nat.succ_le_iff.mp (Nat.le_floor (by push_cast; linarith : ((A * adviceScale σ ρ n ^ d + 1 : ℕ) : ℝ) ≤ _))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAdmissibleRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter

/-- Shrinking the batch exponent preserves all the uniform estimates. -/
theorem AdmissibleRange.shrink {p : ℕ → ℕ → Prop} {u v : ℝ}
    (h : AdmissibleRange v p) (huv : u ≤ v) : AdmissibleRange u p := by
  filter_upwards [h,eventually_ge_atTop 1] with n hn one
  intro r hr room
  exact hn r hr (room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one : (1:ℝ) ≤ n) huv)))

theorem stretch_one (ρ : ℝ) (n : ℕ) : 1 ≤ stretch ρ n :=
  Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2:ℝ)^((n:ℝ)^ρ) from
    by simpa using Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Evaluate a previously chosen length window at the actual rounded team size. -/
theorem AdmissibleRange.stretched {p : ℕ → ℕ → Prop} {ω ρ : ℝ}
    (h : AdmissibleRange ω p) (inside : ρ ≤ ω) :
    ∀ᶠ n : ℕ in atTop, p n (stretch ρ n) := by
  filter_upwards [h.shrink inside] with n hn
  exact hn _ (stretch_one ..) (Nat.floor_le (by positivity))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedCoverScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CoverScale

open Cover Filter TeamScales
open scoped Classical

variable (I : Type*) [Fintype I]

/-- Exact volume at offset `k` from the first stable depth. -/
theorem sites_stable (k : ℕ) : sites I (k + 1) = factor I ^ k * sites I 1 := by
  simp only [sites, Fintype.card_fun, ← Nat.card_eq_fintype_card (α := Deck _), deck_card]
  rw [tileCount_eq k, mul_pow, factor, ← pow_mul (7 ^ 3) k,
    ← pow_mul (7 ^ 3) (Fintype.card I), Nat.mul_comm k (Fintype.card I)]

/-- Every additional stable level contributes exactly one growth factor. -/
theorem sites_add {h : ℕ} (hh : 1 ≤ h) (loss : ℕ) :
    sites I (h + loss) = factor I ^ loss * sites I h := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
  calc
    _ = factor I ^ (k + loss) * sites I 1 := by
      rw [show h + loss = (k + loss) + 1 by omega, sites_stable]
    _ = factor I ^ loss * (factor I ^ k * sites I 1) := by rw [pow_add]; ring
    _ = _ := by rw [← sites_stable, show k + 1 = h by omega]

private theorem sites_pos (h : ℕ) : 0 < sites I h := Fintype.card_pos

/-- The rounded cover count lies between the target and the target divided
by one tower step. -/
theorem initial_sites [Nonempty I] {r n : ℕ}
    (h : (sites I 1 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ)) :
    (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I (initialDepth I r n) ∧
    (sites I (initialDepth I r n) : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
  let x := (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hx : 1 ≤ x := (le_div_iff₀ hb).mpr (by simpa using h)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  let k := Nat.log (factor I) ⌊x⌋₊
  have hlo : (factor I : ℝ) ^ k ≤ x := by
    have hz := Nat.pow_log_le_self (factor I) (by omega : ⌊x⌋₊ ≠ 0)
    exact (show (factor I : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hz).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hhi : x < (factor I : ℝ) ^ (k + 1) := by
    have hz := Nat.lt_pow_succ_log_self (one_lt_factor I) ⌊x⌋₊
    simpa using (Nat.floor_lt (zero_le_one.trans hx)).mp hz
  change _ < (sites I (k + 1) : ℝ) ∧ (sites I (k + 1) : ℝ) ≤ _
  rw [sites_stable, Nat.cast_mul, Nat.cast_pow]
  refine ⟨(div_lt_iff₀ (by exact_mod_cast (zero_lt_one.trans (one_lt_factor I)))).mpr ?_,
    (le_div_iff₀ hb).mp hlo⟩
  have hhi' := (div_lt_iff₀ hb).mp hhi
  simpa only [pow_succ, mul_right_comm] using hhi'

/-- For any prescribed terminal depth, all sufficiently large processor
lengths admit the same depth formula for every positive team size. The last
inequality controls the final volume after the full epoch loss. -/
theorem eventually_depths [Nonempty I] (loss m : ℕ) {τ α : ℝ} (hτ : 0 ≤ τ)
    (he : τ * Real.logb 2 ((factor I : ℝ) ^ loss) ≤ α / 10)
    (hα : α / 10 < 9 / 10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := initialDepth I r n
      let terminal := start - loss * epochs τ n
      m + 1 ≤ terminal ∧ terminal + loss * epochs τ n = start ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start ∧
      (sites I start : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) ∧
      (r : ℝ) * (n : ℝ) ^ (9 / 10 - α / 10 : ℝ) / factor I < sites I terminal := by
  have hbase : 1 ≤ (factor I : ℝ) := by exact_mod_cast (one_lt_factor I).le
  have hb : 0 < (sites I 1 : ℝ) := by exact_mod_cast sites_pos I 1
  have hg := eventually_rpow_gap hα ((factor I : ℝ) ^ m * sites I 1)
  filter_upwards [hg, eventually_ge_atTop 1] with n hn hn1
  intro r hr start terminal
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn1)
  let L := loss * epochs τ n
  have hL : (factor I : ℝ) ^ L ≤ (n : ℝ) ^ (α / 10) := by
    rw [show L = loss * epochs τ n by rfl, pow_mul]
    exact epoch_growth_le (one_le_pow₀ hbase) hn1 hτ he
  have htarget : (factor I : ℝ) ^ (m + L) * sites I 1 ≤ (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
    calc
      _ = ((factor I : ℝ) ^ m * sites I 1) * (factor I : ℝ) ^ L := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) := hn
      _ ≤ _ := le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _) hr1
  have hoff : m + L ≤ Nat.log (factor I) ⌊(r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / sites I 1⌋₊ := by
    apply Nat.le_log_of_pow_le (one_lt_factor I)
    apply Nat.le_floor
    simpa only [Nat.cast_pow] using (le_div_iff₀ hb).mpr htarget
  have hstart : m + L + 1 ≤ start := Nat.succ_le_succ hoff
  have ht : m + 1 ≤ terminal := by dsimp only [terminal]; change m + 1 ≤ start - L; omega
  have hsum : terminal + L = start := by dsimp only [terminal]; change start - L + L = start; omega
  have hbottom := (le_mul_of_one_le_left hb.le (one_le_pow₀ hbase (n := m + L))).trans htarget
  obtain ⟨hlo, hhi⟩ := initial_sites I hbottom
  refine ⟨ht, hsum, hlo, hhi, ?_⟩
  have heq : (sites I start : ℝ) = (factor I : ℝ) ^ L * sites I terminal := by
    rw [← hsum, sites_add I (show 1 ≤ terminal by omega), Nat.cast_mul, Nat.cast_pow]
  have hfactor : 0 < (factor I : ℝ) := zero_lt_one.trans_le hbase
  change (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) / factor I < sites I start at hlo
  rw [heq] at hlo
  apply (div_lt_iff₀ hfactor).mpr
  apply lt_of_mul_lt_mul_right (a := (n : ℝ) ^ (α / 10)) _ (Real.rpow_nonneg hnpos.le _)
  calc
    _ = (r : ℝ) * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hnpos, sub_add_cancel]
    _ < ((factor I : ℝ) ^ L * sites I terminal) * factor I := (div_lt_iff₀ hfactor).mp hlo
    _ ≤ ((n : ℝ) ^ (α / 10) * sites I terminal) * factor I := by gcongr
    _ = _ := by ring

end Packing.CoverScale

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.CompressionBudget
section

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open Filter Asymptotics

/-- Every fixed power of the binary logarithm is eventually absorbed by any
positive gap between two real power exponents, with any prescribed coefficient. -/
theorem eventually_absorb_polylog (A : ℝ) (k : ℕ) {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k ≤ ε * (n : ℝ) ^ b := by
  let D := ⌈(b - a)⁻¹⌉₊ + 1
  let M := ⌈A / ε⌉₊
  have hD : 0 < (D : ℝ) := by dsimp [D]; positivity
  have hgap : (D : ℝ)⁻¹ ≤ b - a := by
    have hceil := Nat.le_ceil ((b - a)⁻¹)
    have hle : (b - a)⁻¹ ≤ (D : ℝ) := by dsimp [D]; push_cast; linarith
    simpa only [inv_inv] using (inv_le_inv₀ hD (inv_pos.mpr (sub_pos.mpr hab))).mpr hle
  filter_upwards [BurstRAM.eventually_polylog_le (M ^ D) (k * D), eventually_ge_atTop 1] with n hn hn1
  have hbase : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : 0 < (n : ℝ) := by linarith
  have hpoly : ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) ^ D ≤ n := by
    rw [mul_pow, ← pow_mul]
    exact_mod_cast hn
  have hsmall : (M : ℝ) * (n.log2 + 1 : ℝ) ^ k ≤ (n : ℝ) ^ (b - a) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hbase hgap)
    apply (Real.le_rpow_inv_iff_of_pos (by positivity) hnpos.le hD).mpr
    simpa only [Real.rpow_natCast] using hpoly
  have hA : A ≤ ε * M := by
    have hm := Nat.le_ceil (A / ε)
    rwa [div_le_iff₀ hε, mul_comm] at hm
  calc
    _ ≤ (ε * M) * (n : ℝ) ^ a * (n.log2 + 1 : ℝ) ^ k := by gcongr
    _ = ε * (n : ℝ) ^ a * ((M : ℝ) * (n.log2 + 1 : ℝ) ^ k) := by ring
    _ ≤ ε * (n : ℝ) ^ a * (n : ℝ) ^ (b - a) := by gcongr
    _ = ε * (n : ℝ) ^ b := by rw [mul_assoc, ← Real.rpow_add hnpos]; ring_nf

end Compression

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedPotential
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- A positive gap between exponents absorbs constants even when the target power is rounded
to an integral processor width. -/
theorem eventually_le_rounded_width {a b ε : ℝ} (hab : a < b) (hb : 0 < b) (hε : 0 < ε)
    (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a ≤ ε * width n b := by
  have hgap := VPVNP.Compression.eventually_absorb_polylog A 0 hab
    (show 0 < ε / 2 by positivity)
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hgap, hbig] with n hn hn'
  simp only [pow_zero, mul_one] at hn
  have hf := Nat.lt_floor_add_one ((n : ℝ) ^ b)
  change _ < (width n b : ℝ) + 1 at hf
  change 2 ≤ (n : ℝ) ^ b at hn'
  exact hn.trans (by nlinarith [mul_nonneg hε.le (show 0 ≤ 2 * (width n b : ℝ) - (n : ℝ)^b by linarith)])

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalTallies
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Param Team : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

private theorem sum_powers_two (b : ℕ) : (∑ j : Fin b, 2 ^ j.val) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

/-- Even unconstrained unary choices in one batch contribute at most the
number of parameters times the largest binary value. -/
theorem batchExponent_degree_le (bits : Param → Fin b → Bool) :
    (batchExponent bits).degree ≤ Fintype.card Param * (2 ^ b - 1) := by
  classical
  rw [batchExponent, map_sum]
  simp only [Finsupp.degree_single]
  calc
    _ ≤ ∑ _p : Param, ∑ j : Fin b, 2 ^ j.val := by
      gcongr with p hp j hj
      split <;> simp
    _ = Fintype.card Param * (2 ^ b - 1) := by
      have hs := sum_powers_two b
      have e : (∑ j : Fin b, 2 ^ j.val) = 2 ^ b - 1 := by omega
      simp [e]

/-- The total degree bound `R h (2^b − 1)` for a fully assigned term,
including any Boolean assignment admitted after shortening. -/
theorem exponent_degree_le (bits : Team → Param → Fin b → Bool) :
    (∑ t, batchExponent (bits t)).degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) := by
  rw [map_sum]
  calc
    _ ≤ ∑ _t : Team, Fintype.card Param * (2 ^ b - 1) :=
      Finset.sum_le_sum fun t _ => batchExponent_degree_le (bits t)
    _ = _ := by simp [mul_assoc]

variable {Gadget E : Type*} [Fintype Gadget] [CommSemiring E]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {V H R : Type*} {n m : ℕ}

variable [Fintype V] [Fintype H]

/-- Count all scalar labels, keeping the split index of each layer explicit. -/
theorem card_grammarLabel (n : ℕ) : Fintype.card (GrammarLabel V H n) =
    Fintype.card H * Fintype.card V + (∑ d : Fin n, d.val) * Fintype.card H ^ 3 := by
  simp only [GrammarLabel, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun d _ ↦ by ring

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarSize
section

namespace OAI
namespace Computability
namespace VPVNP

open ParseGrammar

variable (V H : Type*) [Fintype V] [Fintype H]

/-- The grammar has polynomially many scalar labels in the variable count, the
state count and the degree cutoff. -/
theorem card_grammarLabel_le (n : ℕ) : Fintype.card (GrammarLabel V H n) ≤
    Fintype.card H * Fintype.card V + n ^ 2 * Fintype.card H ^ 3 := by
  rw [card_grammarLabel]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  calc
    (∑ d : Fin n, d.val) ≤ ∑ _ : Fin n, n := Finset.sum_le_sum fun d _ => d.isLt.le
    _ = n ^ 2 := by simp [pow_two]

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- The table uses polynomially many parameters in the arity, size and output degree. -/
theorem parameter_count_le (V : Type*) [Fintype V] (k s : ℕ) :
    Fintype.card (GrammarLabel V (State V s) (k + 1)) ≤
      (Fintype.card V + s + 1) * Fintype.card V +
        (k + 1) ^ 2 * (Fintype.card V + s + 1) ^ 3 := by
  simpa only [State, Fintype.card_fin] using card_grammarLabel_le V (State V s) (k + 1)

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedTailCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- The volume and index overhead per processor, before dividing by the initial batch size,
are little-o of the batch size times the number of reserved bits in one processor's literal. -/
theorem eventually_private_tail_room {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D ≤
          ε * ((width n α * (literal α n / 2) : ℕ) : ℝ) := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A ε hA hε ↦ ?_⟩
  have hlit : 0 < 1 - α / 3 := by linarith
  have batch := eventually_le_rounded_width (show α / 2 < α by linarith) hα
    (show (0 : ℝ) < 1 by norm_num) 1
  have data := eventually_le_rounded_width
    (show 1 + τ / 20 + τ / 2000 - α / 2 < 1 - α / 3 by linarith) hlit
    (show 0 < ε / 4 by positivity) A
  have two := eventually_le_rounded_width hlit hlit (show (0 : ℝ) < 1 by norm_num) 2
  filter_upwards [hlog, batch, data, two, eventually_ge_atTop 1] with n hl hb hd ht hn
  simp only [one_mul] at hb
  simp only [Real.rpow_zero, mul_one, one_mul] at ht
  have ht' : 2 ≤ literal α n := by exact_mod_cast ht
  have half : (literal α n : ℝ) ≤ 4 * ((literal α n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show literal α n ≤ 4 * (literal α n / 2) by omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  intro r hr hrmax
  calc
    _ ≤ A * (n : ℝ) ^ (1 + τ / 20) * (n : ℝ) ^ (τ / 2000) :=
      mul_le_mul_of_nonneg_left (hl r hr hrmax) (by positivity)
    _ = (n : ℝ) ^ (α / 2) * (A * (n : ℝ) ^ (1 + τ / 20 + τ / 2000 - α / 2)) := by
      rw [mul_assoc, mul_left_comm _ A, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ (width n α : ℝ) * (ε / 4 * literal α n) :=
      mul_le_mul hb hd (by positivity) (by positivity)
    _ ≤ (width n α : ℝ) * (ε / 4 * (4 * ((literal α n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half (by positivity)) (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring

/-- All bottom bundles' site strings fit into the reserved tails of the actual number of
teams in (7.1), using the site-data bound from the volume in (7.2). -/
theorem eventually_private_directory_fits {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r K V dB : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        ((V * dB : ℕ) : ℝ) ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
        K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2) := by
  obtain ⟨ω, hω, room⟩ := eventually_private_tail_room hα hsmall hτ hτsmall D
  refine ⟨ω, hω, fun A hA ↦ ?_⟩
  filter_upwards [room A 1 hA (by norm_num)] with n hn
  intro r K V dB hr hrmax hsite
  have hcap := hn r hr hrmax
  simp only [one_mul] at hcap
  have hper : V * dB ≤ r * (width n α * (literal α n / 2)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D) := by
        simpa only [volume, mul_assoc, mul_left_comm] using hsite
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hcap (by positivity)
  simpa only [teams, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (K ^ epochs τ n) hper

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedResources
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open TeamScales Filter

/-- Cost per tile and reconstruction time in Proposition 7.2 (i)–(ii). The factor `n^(1/10+Δ)`
is the scale `s/V`. All fixed constants implicit in local routing, the site count, and the growth
of retained histories can be absorbed in `A`. The same choice of `ω` works for every `A`. -/
theorem eventually_sparse_resources_below {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ γ := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget (D + 1) (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A hA => ?_⟩
  have hw := eventually_le_rounded_width
    (show α / 10 + α + (1 / 10 + τ / 20) + τ / 2000 < 1 / 5 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have hd := eventually_le_rounded_width (show α / 10 + α < 1 / 100 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have ht := VPVNP.Compression.eventually_absorb_polylog A 0
    hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hw, hd, ht, hpoly, eventually_ge_atTop 2] with n hnw hnd hnt hp hn
  intro r hr hrmax
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  let L := (logWidth r n : ℝ)
  have hL : 1 ≤ L := by
    have harg : 2 ≤ (2 * (n : ℝ) * r) := by
      have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := ((Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) (by norm_num) (by positivity)).mpr harg)
      _ ≤ _ := Nat.le_ceil _
  have hD : L ^ D ≤ (n : ℝ) ^ (τ / 2000) :=
    (pow_le_pow_right₀ hL (Nat.le_succ D)).trans (hp r hr hrmax)
  have he := epoch_growth_le hC hn1 hτ.le hgrowth
  have hb : (width n α : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hpre : A * C ^ epochs τ n * width n α ≤ A * (n : ℝ) ^ (α / 10 + α) := by
    rw [Real.rpow_add hn0]
    calc
      _ ≤ A * (n : ℝ) ^ (α / 10) * (n : ℝ) ^ α := by gcongr
      _ = _ := by ring
  refine ⟨?_, hpre.trans (by simpa using hnd), ?_⟩
  · calc
      _ ≤ A * (n : ℝ) ^ (α / 10 + α) * (n : ℝ) ^ (1 / 10 + τ / 20) * (n : ℝ) ^ (τ / 2000) := by
        gcongr
      _ = A * (n : ℝ) ^ (α / 10 + α + (1 / 10 + τ / 20) + τ / 2000) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 (α / 10 + α) _]; ring
      _ ≤ _ := by simpa using hnw
  · have hR := teams_le hK hn1 hτ.le hteams
    have hT := epoch_le_logWidth hτ.le (by linarith) hn1 hr
    have hTL : (epochs τ n : ℝ) * L ^ D ≤ (n : ℝ) ^ (τ / 2000) := by
      calc
        _ ≤ L * L ^ D := mul_le_mul_of_nonneg_right hT (by dsimp [L]; positivity)
        _ = L ^ (D + 1) := (pow_succ' L D).symm
        _ ≤ _ := hp r hr hrmax
    simp only [pow_zero, mul_one] at hnt
    calc
      _ = (r : ℝ) * (A * teams α τ K n * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          ((epochs τ n : ℝ) * L ^ D)) := by dsimp [L]; ring
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          (n : ℝ) ^ (τ / 2000)) := by gcongr
      _ = (r : ℝ) * (A * (n : ℝ) ^ (2 * α + 9 / 10 + 1 / 100 + τ / 2000)) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 _ (1 / 100), Real.rpow_add hn0 _ (9 / 10)]; ring
      _ ≤ (r : ℝ) * (1 / 2 * (n : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hnt hr0.le
      _ < _ := by nlinarith [mul_pos hr0 (Real.rpow_pos_of_pos hn0 γ)]

/-- The paper's public traversal exponent for the same expanded and sparse bounds. -/
theorem eventually_sparse_resources {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ (93 / 100 : ℝ) :=
  eventually_sparse_resources_below hα' hτ hτ' hK hteams hC hgrowth D (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingTicks
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

private theorem labels_plus_teams {a R n : ℕ} {α : ℝ} (ha : 1 ≤ a) (hα : 0 ≤ α)
    (hn : 1 ≤ n) (hR : (R : ℝ) ≤ (n : ℝ) ^ (2 * α)) :
    (labelCount a α n : ℝ) + R ≤ ((2 : ℝ)^a + 1) * (n : ℝ) ^ (3 * α * a) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hbase := Real.one_le_rpow hn' (by positivity : 0 ≤ 3*α)
  have ceilbound := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (3*α) by positivity)
  have hc : (⌈(n : ℝ) ^ (3*α)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (3*α) := by linarith
  have hl : (labelCount a α n : ℝ) ≤ (2 : ℝ)^a * (n : ℝ) ^ (3*α*a) := by
    simpa only [labelCount, Nat.cast_pow, mul_pow, Real.rpow_mul (zero_le_one.trans hn'), Real.rpow_natCast]
      using (pow_le_pow_left₀ (by positivity) hc a)
  have hr := hR.trans (Real.rpow_le_rpow_of_exponent_le hn'
    (show 2 * α ≤ 3 * α * (a : ℝ) by nlinarith [mul_nonneg hα (sub_nonneg.mpr ha')]))
  linarith

/-- The full upper expression in (8.3) is strictly below the processor clock.
`D` is the fixed polylogarithm degree and `A` the fixed implicit constant.
The bound allows all `1 ≤ r ≤ 2^(n^ω)` with a common threshold. -/
theorem eventually_team_ticks (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (hsmall : α * (a : ℝ) < 1 / 10 ^ 6) (hξ : 0 < ξ) (hξ' : ξ < 1 / 25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) → (R : ℝ) ≤ (n : ℝ) ^ (2 * α) →
      A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (exterior ξ r n + ((labelCount a α n : ℝ) + R)^10) * (logWidth r n : ℝ)^D) <
        r * (n : ℝ) ^ (1 - ξ / 2) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 4 by positivity)
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have hbudget : 0 < 1 - ξ/2 := by linarith
  have pub := Packing.eventually_le_rounded_width
    (show (19/20 : ℝ) < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have wire := Packing.eventually_le_rounded_width
    (show 1 - ξ + ξ/4 < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have sparse := Packing.eventually_le_rounded_width
    (show (3 * α * (a : ℝ)) * 10 + ξ/4 < 1 - ξ/2 by linarith)
    hbudget (by norm_num : 0 < (1/4:ℝ)) (A * ((2 : ℝ)^a + 1)^10)
  filter_upwards [hpoly, pub, wire, sparse, eventually_ge_atTop 1] with n hp hpub hwire hsparse hn
  intro r R hr hrω hR
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have exterior_le : (exterior ξ r n : ℝ) ≤ r * (n : ℝ) ^ (1 - ξ) := by
    rw [exterior, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.floor_le (Real.rpow_nonneg hn'.le _)
  have lab := labels_plus_teams ha hα hn hR
  have hlabels : ((labelCount a α n : ℝ) + R)^10 ≤ ((2 : ℝ)^a + 1)^10 *
      (n : ℝ) ^ (3 * α * a * 10) := by
    simpa only [mul_pow, Real.rpow_mul hn'.le (3 * α * a) (10 : ℝ), Real.rpow_ofNat] using
      (pow_le_pow_left₀ (by positivity) lab 10)
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (1 - ξ/2))
  change (width n (1 - ξ/2) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (r * (n : ℝ) ^ (1 - ξ) + ((2 : ℝ)^a + 1)^10 * (n : ℝ) ^ (3*α*a*10)) *
        (n : ℝ) ^ (ξ / 4)) := by gcongr
    _ = r * (A * (n : ℝ) ^ (19 / 20 : ℝ)) + r * (A * (n : ℝ) ^ (1 - ξ + ξ/4)) +
        (A * ((2 : ℝ)^a + 1)^10) * (n : ℝ) ^ (3*α*a*10 + ξ/4) := by
      rw [Real.rpow_add hn' (1 - ξ) (ξ/4), Real.rpow_add hn' (3*α*a*10) (ξ/4)]
      ring
    _ ≤ r * (1/4 * (width n (1 - ξ/2) : ℝ)) + r * (1/4 * (width n (1 - ξ/2) : ℝ)) +
        1/4 * (width n (1 - ξ/2) : ℝ) := by gcongr
    _ ≤ (3/4 : ℝ) * r * (n : ℝ) ^ (1 - ξ/2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (1-ξ/2))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (1-ξ/2))]

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchAdviceBitsTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

/-- The table has polynomially many labels in the length and gate budget. -/
theorem pairedTableParameters_le (n s : ℕ) :
    pairedTableParameters n s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
  cases n with
  | zero => simp [pairedTableParameters, ParseTable.State]
  | succ n =>
    simpa [pairedTableParameters] using ParseTable.parameter_count_le (Fin (2*(n+1))) n s

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBytecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

open VPVNP.RAMTape

/-- The physical cost of decoding the bytecode is linear in the length of its private
working stream. The read offset is paid for on each use. -/
theorem budget_le (ops : List Op) : budget ops ≤ 5*(stream ops).length+2 := by
  induction ops with
  | nil => simp [budget, stream]
  | cons o ops ih =>
    have h : o.ticks ≤ 5*o.bits.length := by
      cases o <;> simp [Op.ticks, Op.bits]
      omega
    change (o.ticks + (ops.map Op.ticks).sum) + 2 ≤ 5*(o.bits ++ stream ops).length+2
    rw [List.length_append, Nat.mul_add]
    unfold budget at ih
    omega

end CellMacro

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseGenerator
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)

/-- Concatenation emits each component's working bytecode consecutively. -/
theorem expand_sequence (fs : List Stmt) (env : List ℕ) :
    (sequence fs).expand env = fs.flatMap (fun s => s.expand env) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [sequence, Stmt.expand] at ih ⊢; exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellTermCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem stream_flatMap {α : Type*} (l : List α) (f : α → List Op) :
    (stream (l.flatMap f)).length = (l.map fun i => (stream (f i)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream] at ih ⊢; omega

/-- Public sequence concatenation adds the lengths of the emitted binary programs. -/
theorem work_sequence (l : List Stmt) (e : List ℕ) :
    work (sequence l) e = (l.map fun s => work s e).sum := by
  simp [work,expand_sequence,stream_flatMap]

/-- The cost of a private lexical loop is the sum over its concrete iterations. -/
theorem work_loop (bound : NatExpr) (s : Stmt) (e : List ℕ) :
    work (.loop bound s) e = ((List.range (bound.eval e)).map (fun i => work s (i::e))).sum := by
  simp [work,Stmt.expand,stream_flatMap]

/-- Uniform per-element cost implies a linear bound on the summed loop work. -/
theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ i ∈ l, f i ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun a ha => h _ (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bound a compiled loop by its number of iterations times a uniform body bound. -/
theorem work_loop_le (bound : NatExpr) (s : Stmt) (e : List ℕ) (B : ℕ)
    (h : ∀ i < bound.eval e, work s (i::e) ≤ B) : work (.loop bound s) e ≤ bound.eval e * B := by
  rw [work_loop]
  simpa using sum_map_le (List.range (bound.eval e)) _ B (fun i hi => h _ (List.mem_range.mp hi))

/-- Every emitted wire read is at the true offset including all pushed scratch
values. The private binary program has the following uniform length bound. -/
theorem Term.work_emit_le (t : Term) (e : List ℕ) (A d : ℕ) (h : t.Bounded e A) :
    work (t.emit d) e ≤ t.nodes * (A+d+t.nodes+20) := by
  induction t generalizing d with
  | lit b => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | paramBit a i => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | wire a =>
    change a.eval e ≤ A at h
    simp [emit,work,Stmt.expand,stream,Op.bits,NatExpr.eval,nodes]; omega
  | not a ih =>
    rw [emit,work_seq,work_flip]
    have ha := ih d h
    simp only [nodes]; nlinarith
  | and a b ha hb | or a b ha hb =>
    have h₁ := ha d h.1
    have h₂ := hb (d+1) h.2
    simp only [emit,work_sequence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      work_fixed,work_flip,nodes]
    change _ ≤ (a.nodes+b.nodes+1)*(A+d+(a.nodes+b.nodes+1)+20)
    simp [Op.bits]
    nlinarith

/-- In a guard, all expression operands are private instructions; the final test adds
five binary symbols and does not move an external cable. -/
theorem Term.work_guard_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.guard e ≤ N*(A+N+20)+5 := by
  rw [guard,work_seq,work_fixed]
  have h := t.work_emit_le e A 0 hA
  have hh := Nat.mul_le_mul hN (show A+0+t.nodes+20 ≤ A+N+20 by omega)
  change _ + 5 ≤ _
  omega

/-- A conjunction or disjunction of independently bounded tests has the same
address bound as its constituent tests. -/
theorem Term.bounded_any (ts : List Term) (e : List ℕ) (A : ℕ)
    (h : ∀ t ∈ ts, t.Bounded e A) : (Term.any ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun j hj => h _ (.tail _ hj))⟩

/-- Node count for a disjunction with its terminal false leaf. -/
theorem Term.nodes_any (ts : List Term) : (Term.any ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.nodes] at ih ⊢; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCompactSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Static size of a list of compiled fragments counts only their single copies. -/
theorem mass_sequence (xs : List Stmt) : (sequence xs).mass = xs.length + (xs.map Stmt.mass).sum + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence,Stmt.mass] at ih ⊢; omega

/-- The compiled syntax contains only a constant number of nodes per source node,
even inside an expression with dynamic addresses. -/
theorem Term.emit_mass_le (t : Term) (d : ℕ) : (t.emit d).mass ≤ 14*t.mass := by
  induction t generalizing d with
  | lit b => simp [emit,Stmt.mass,Term.mass]
  | wire a => simp [emit,Stmt.mass,Term.mass,NatExpr.mass]; omega
  | paramBit a b => simp [emit,Stmt.mass,Term.mass]
  | not a ha =>
    have h := ha d
    simp [emit,Term.mass,Stmt.mass,flip]; omega
  | and a b ha hb | or a b ha hb =>
    have he := ha d
    have hf := hb (d+1)
    simp [emit,Term.mass,Stmt.mass,mass_sequence,flip]; omega

/-- Compiling a guard adds its test and sequence nodes to the local expression. -/
theorem Term.guard_mass_le (t : Term) : t.guard.mass ≤ 14*t.mass+2 := by
  have h := t.emit_mass_le 0
  simp [guard,Stmt.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLiteralLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Scanning a finite sequence preserves literal bounds. -/
theorem sequence_literalLoops (ss : List Stmt) (h : ∀ s ∈ ss, s.LiteralLoops) :
    (sequence ss).LiteralLoops := by
  induction ss with
  | nil => trivial
  | cons s ss ih => exact ⟨h _ List.mem_cons_self, ih (fun x hx => h x (.tail _ hx))⟩

/-- Emitting a Boolean expression introduces no computed repeat count. -/
theorem Term.emit_literalLoops (t : Term) (d : ℕ) : (t.emit d).LiteralLoops := by
  induction t generalizing d with
  | lit | wire | paramBit => trivial
  | not a ha => simp [emit,Stmt.LiteralLoops,ha,flip]
  | and a b ha hb | or a b ha hb =>
    simp [emit,sequence,Stmt.LiteralLoops,ha,hb,flip]

/-- The final guard instruction introduces no loop. -/
theorem Term.guard_literalLoops (t : Term) : t.guard.LiteralLoops := ⟨t.emit_literalLoops 0,trivial⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupLoad
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

end Cube

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing
open scoped Classical

/-- Congruence reduction gives enough distinct initial tiles for every
intermediate stage, uniformly in the varying cover level. -/
theorem tiles_mono (I : Type*) [Fintype I] {l z : ℕ} (h : l ≤ z) :
    Fintype.card (I → Deck l) ≤ Fintype.card (I → Deck z) :=
  Fintype.card_le_of_surjective (fun x i => deckReduction h (x i))
    (Function.Surjective.piMap fun _ : I => deckReduction_surjective h)

/-- Subdivision and pack replication multiply the linear volume only by
their fixed arities. -/
theorem Shape.subdivide_volume (s : Shape) (extra V : ℕ) :
    (s.subdivide extra).volume V ≤ (2*extra+1)*s.volume V := by
  simp only [Shape.volume,Shape.subdivide]
  nlinarith

theorem Shape.parallel_volume (s : Shape) {fan : ℕ} (hf : 1 ≤ fan) (V : ℕ) :
    (s.parallel fan).volume V ≤ fan*s.volume V := by
  simp only [Shape.volume,Shape.parallel]
  nlinarith [Nat.mul_le_mul_right (V+1) hf]

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

theorem sewFactor_pos (bins : ℕ) : 1 ≤ sewFactor e bins := by unfold sewFactor; omega

/-- Concrete stable row capacity of a combine: K complete old arrays plus the
fixed cut and bank rectangles. Unused cable names are all charged in this bound. -/
theorem Shape.sew_volume (s : Shape) (bins V seeds : ℕ) (hs : seeds ≤ V*bins) :
    (s.sew e seeds).volume V ≤ sewFactor e bins*s.volume V := by
  let N := s.volume V
  let bank := Fintype.card (StaticRows.TemplateSite e)+Fintype.card (StaticRows.TemplateEdge e)
  let bands := 3*(2*D+1)
  have hsites : s.sites+V+1 ≤ N := by dsimp [N,Shape.volume]; omega
  have hedges : bands*s.edges ≤ bands*N := Nat.mul_le_mul_left _ (by dsimp [N,Shape.volume]; omega)
  have htiles : V ≤ N := by dsimp [N,Shape.volume]; omega
  have hb : seeds*bank ≤ bins*bank*N := (Nat.mul_le_mul_right _ hs).trans (by
    rw [show V*bins*bank = bins*bank*V by ring]
    exact Nat.mul_le_mul_left _ htiles)
  calc
    _ = s.sites+V+1 + bands*s.edges + seeds*bank := by
      simp only [Shape.volume,Shape.sew,StaticRows.edgeCapacity_eq,StaticRows.siteCapacity,bank,bands]; ring
    _ ≤ N + bands*N + bins*bank*N := Nat.add_le_add (Nat.add_le_add hsites hedges) hb
    _ = _ := by change _ = (bands+bins*bank+1)*N; ring

/-- Capacity growth throughout the subrounds, even if every possible band
and bank is reserved at every stage. -/
theorem combineRows_le {fan : ℕ} (hf : 1 ≤ fan) (V bins : ℕ) (seeds : ℕ → ℕ)
    (hs : ∀ j, seeds j ≤ V*bins) (base : Shape) (j : ℕ) :
    (combineRows e fan seeds base j).volume V ≤ (sewFactor e bins*fan)^j * base.volume V := by
  induction j with
  | zero => simp [combineRows]
  | succ j ih =>
    calc
      _ ≤ sewFactor e bins*((combineRows e fan seeds base j).parallel fan).volume V :=
        Shape.sew_volume e _ _ _ _ (hs j)
      _ ≤ sewFactor e bins*(fan*((sewFactor e bins*fan)^j*base.volume V)) :=
        Nat.mul_le_mul_left _ ((Shape.parallel_volume _ hf _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; ring

theorem epochFactor_pos {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ) :
    1 ≤ epochFactor e fan rounds extra bins := by
  exact Nat.mul_pos (Nat.one_le_pow _ _ (Nat.mul_pos (sewFactor_pos e bins) hf)) (by omega)

/-- Actual stable rectangle capacity at every epoch boundary. -/
theorem epochRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) (t : ℕ) :
    (epochRows e fan rounds extra seeds initial t).volume V ≤
      (epochFactor e fan rounds extra bins)^t * initial.volume V := by
  induction t with
  | zero => simp [epochRows]
  | succ t ih =>
    let old := epochRows e fan rounds extra seeds initial t
    calc
      _ ≤ (sewFactor e bins*fan)^rounds * (old.subdivide extra).volume V :=
        combineRows_le e hf V bins (seeds t) (hs t) _ rounds
      _ ≤ (sewFactor e bins*fan)^rounds *
          ((2*extra+1)*((epochFactor e fan rounds extra bins)^t*initial.volume V)) :=
        Nat.mul_le_mul_left _ ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ ih))
      _ = _ := by rw [pow_succ]; unfold epochFactor; ring

/-- Raw histogram inputs include the K children of the currently processed
node. One remaining combining step already pays for this replication. Thus
there is a single geometric-growth power per epoch, including padded holes. -/
theorem joinedRows_le {fan : ℕ} (hf : 1 ≤ fan) (rounds extra V bins : ℕ) (seeds : ℕ → ℕ → ℕ)
    (hs : ∀ t j, seeds t j ≤ V*bins) (initial : Shape) {t T j : ℕ} (ht : t<T) (hj : j<rounds) :
    let old := epochRows e fan rounds extra seeds initial t
    let sub := combineRows e fan (seeds t) (old.subdivide extra) j
    (sub.parallel fan).volume V ≤ (epochFactor e fan rounds extra bins)^T * initial.volume V := by
  intro old sub
  let C := sewFactor e bins*fan
  let G := epochFactor e fan rounds extra bins
  have hp : 1 ≤ C := Nat.mul_pos (sewFactor_pos e bins) hf
  have hfan : fan ≤ C := Nat.le_mul_of_pos_left fan (sewFactor_pos e bins)
  have pow : fan*C^j ≤ C^rounds := (Nat.mul_le_mul_right _ hfan).trans
    ((by rw [←pow_succ']; exact Nat.pow_le_pow_right hp hj : C*C^j ≤ C^rounds))
  have oldcap := epochRows_le e hf rounds extra V bins seeds hs initial t
  have subcap := combineRows_le e hf V bins (seeds t) (hs t) (old.subdivide extra) j
  calc
    _ ≤ fan*(C^j*((2*extra+1)*(G^t*initial.volume V))) :=
      (sub.parallel_volume hf _).trans (Nat.mul_le_mul_left _ (subcap.trans (Nat.mul_le_mul_left _
        ((old.subdivide_volume _ _).trans (Nat.mul_le_mul_left _ oldcap)))))
    _ = (fan*C^j)*((2*extra+1)*(G^t*initial.volume V)) := by ring
    _ ≤ C^rounds*((2*extra+1)*(G^t*initial.volume V)) := Nat.mul_le_mul_right _ pow
    _ = G^(t+1)*initial.volume V := by rw [pow_succ']; dsimp [G,epochFactor,C]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (epochFactor_pos e hf _ _ _) ht)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSweep
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A block contributes exactly one occurrence per factor and copy. -/
theorem BoxBlock.length_visits (b : BoxBlock) : b.visits.length = b.copies * b.factors.length := by
  simp [visits, List.length_flatMap, List.map_const']

/-- The sparse directory visits exactly the local factors in the specified cell semantics. -/
theorem Directory.blocks_visits (D : Directory) : D.blocks.flatMap BoxBlock.visits = D.occurrences := by
  rcases D with ⟨boxes, rs, counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [blocks, occurrences, BoxBlock.visits] at ih ⊢ <;> exact ih

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

namespace Prefix

/-- Initialize a complete row in one guard per candidate. -/
theorem initGen_work_le (base cap A N : ℕ) (e : List ℕ) (hN : 2 ≤ N)
    (hA : ∀ k ≤ cap, address base cap 0 k ≤ A) :
    work (initGen base cap) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if k=0 then _ else _)).length ≤ _
  split
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp; omega
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp [Term.nodes]; omega

/-- Each count candidate of a single symbolic row costs one local expression
guard. The bound charges the true address of every selected flag. -/
theorem stepGen_work_le (base cap A N : ℕ) (i : NatExpr) (m : Term) (e : List ℕ)
    (hm : m.Bounded e A) (hn : 4*m.nodes+19 ≤ N)
    (ha : ∀ k ≤ cap, address base cap (i.eval e) k ≤ A ∧ address base cap (i.eval e+1) k ≤ A) :
    work (stepGen base cap i m) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  have h₁ := (ha k (by omega)).1
  have h₂ := (ha k (by omega)).2
  have h₃ := (ha (k-1) (by omega)).1
  change (stream (if k=0 then _ else _)).length ≤ _
  split <;> apply Term.work_guard_le
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,h₃,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega

/-- A complete prefix table requires exactly one guard per rectangular candidate
slot, with the same upper bound for initialization and each transition. -/
theorem generator_work_le (base copies cap A N : ℕ) (m : NatExpr → Term) (e : List ℕ)
    (hm : ∀ i < copies, (m (.index 0)).Bounded (i::e) A) (hn : 4*(m (.index 0)).nodes+19 ≤ N)
    (ha : ∀ i ≤ copies, ∀ k ≤ cap, address base cap i k ≤ A) :
    work (generator base copies cap m) e ≤ (copies+1)*(cap+1)*guardCost A N := by
  rw [generator, work_seq]
  have h₀ := initGen_work_le base cap A N e (by omega) (ha 0 (Nat.zero_le _))
  have hs := work_loop_le (.lit copies) (stepGen base cap (.index 0) (m (.index 0))) e
    ((cap+1)*guardCost A N) (fun i hi => stepGen_work_le base cap A N _ _ _ (hm i hi) hn
      (fun k hk => ⟨ha i hi.le k hk, ha (i+1) hi k hk⟩))
  change _ ≤ copies*((cap+1)*guardCost A N) at hs
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- The match term reads only the declared selector lanes. -/
theorem selectTerm_bounded (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) (e : List ℕ)
    (A : ℕ) (h : ∀ k < w, off+s.atBit (i.eval e) k ≤ A) : (selectTerm off s w t i).Bounded e A := by
  apply wordIs_bounded
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact h k (List.mem_range.mp hk)

/-- The selector-range guard for each copy reads a disjunction of the allowed codes. -/
theorem rangeGen_work_le (off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A) :
    work (rangeGen off copies s w terms) e ≤ copies*guardCost A (maxNodes w terms) := by
  apply work_loop_le
  intro i hi
  apply Term.work_guard_le
  · apply Term.bounded_any
    intro v hv
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    apply selectTerm_bounded
    exact h i hi
  · rw [Term.nodes_any, List.length_map, List.length_range]
    have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
      (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
    simp only [List.length_map,List.length_range] at hh
    unfold maxNodes
    nlinarith

/-- One term's rectangular prefix table and its final histogram comparison. -/
theorem termGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms t adv : ℕ) (e : List ℕ)
    (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A) :
    work (termGen base off copies s w t adv) e ≤ ((copies+1)*(copies+1)+1)*guardCost A (maxNodes w terms) := by
  rw [termGen,work_seq]
  have h := generator_work_le (termBase base copies t) copies copies A (maxNodes w terms)
    (selectTerm off s w t) e (fun i hi => selectTerm_bounded _ _ _ _ _ _ _ (hs i hi))
    (by rw [selectTerm_nodes]; unfold maxNodes; nlinarith) hf
  have hz : work ((if adv ≤ copies then flagTerm (termBase base copies t) copies (.lit copies) (.lit adv)
      else .lit false).guard) e ≤ guardCost A (maxNodes w terms) := by
    split <;> rename_i ha <;> apply Term.work_guard_le
    · exact hf copies le_rfl adv ha
    · simp [maxNodes]; nlinarith
    · trivial
    · simp [Term.nodes,maxNodes]; nlinarith
  rw [Nat.succ_mul]
  omega

/-- Rank-mediated lane comparisons use one guard per copy, count candidate and lane. -/
theorem routeGen_work_le (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (r : Route)
    (e : List ℕ) (A : ℕ) (hs : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A)
    (hf : ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes, off+r.original.atBit i j ≤ A ∧
      off+r.compact.atBit k j ≤ A ∧ address (termBase base copies r.term) copies i k ≤ A) :
    work (routeGen base off copies s w terms r) e ≤
      (1+copies*(copies+1)*r.lanes)*guardCost A (maxNodes w terms) := by
  let C := guardCost A (maxNodes w terms)
  rw [routeGen, work_seq]
  have hg : work (Term.lit (decide (r.term < terms))).guard e ≤ C :=
    Term.work_guard_le _ _ trivial (by simp [Term.nodes,maxNodes]; nlinarith)
  have hloop := work_loop_le (.lit copies) _ e ((copies+1)*(r.lanes*C)) (fun i hi =>
    work_loop_le (.lit (copies+1)) _ (i::e) (r.lanes*C) (fun k hk =>
      work_loop_le (.lit r.lanes) _ (k::i::e) C (fun j hj =>
        show work (laneTest base off copies s w r).guard (j::k::i::e) ≤ C from by
          change k < copies+1 at hk
          obtain ⟨ha,hb,hc⟩ := hf i hi k (by omega) j hj
          apply Term.work_guard_le
          · simp only [laneTest,Term.implies,Term.Bounded,Term.bounded_equal,bounded_flagTerm,
              portExpr,NatExpr.eval,Port.eval_expr,List.getD_cons_zero,List.getD_cons_succ]
            exact ⟨⟨selectTerm_bounded off s w r.term (.index 2) (j::k::i::e) A (hs i hi),hc⟩,ha,hb⟩
          · simp only [laneTest,Term.implies,Term.nodes,Term.nodes_equal,selectTerm_nodes,nodes_flagTerm]
            unfold maxNodes; nlinarith)))
  change work _ e ≤ copies*((copies+1)*(r.lanes*C)) at hloop
  change _ + _ ≤ (1+copies*(copies+1)*r.lanes)*C
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Uniform private clock bound for one whole profile. The read span `A` includes
the named ports and the guessed count tables. -/
theorem profileGen_budget_le (base off copies : ℕ) (s : CellSparse.Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) (A L : ℕ) (hA : ReadBound base off copies s w hist.length routes A)
    (hL : ∀ r ∈ routes, r.lanes ≤ L) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤
      5*(copies + hist.length*((copies+1)*(copies+1)+1) + routes.length*(1+copies*(copies+1)*L))*
        guardCost A (maxNodes w hist.length)+2 := by
  let C := guardCost A (maxNodes w hist.length)
  have hx := rangeGen_work_le off copies s w hist.length e A hA.selector
  have ht := sum_map_le hist.zipIdx (fun p => work (termGen base off copies s w p.2 p.1) e)
    (((copies+1)*(copies+1)+1)*C) (fun p hp => by
      have hh := List.mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hh
      exact termGen_work_le base off copies s w hist.length p.2 p.1 e A hA.selector (hA.flags p.2 hi))
  have hr := sum_map_le routes (fun r => work (routeGen base off copies s w hist.length r) e)
    ((1+copies*(copies+1)*L)*C) (fun r h => (routeGen_work_le base off copies s w hist.length r e A
      hA.selector (hA.lanes r h)).trans (Nat.mul_le_mul_right C (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (hL r h)) 1)))
  have hb := budget_le ((profileGen base off copies s w hist routes).expand e)
  change _ ≤ 5*work (profileGen base off copies s w hist routes) e+2 at hb
  simp only [profileGen,work_seq,work_sequence,List.map_map,Function.comp_def] at hb
  simp only [List.length_zipIdx] at ht
  change _ ≤ copies*C at hx
  change _ ≤ 5*(copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*L))*C+2
  apply hb.trans
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc hist.length, Nat.mul_assoc routes.length]
  omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CubeGroupChargeRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Filter TeamScales

/-- One processor on one team already supplies half the real exterior scale. -/
theorem eventually_exterior_volume_lower {ξ : ℝ} (hξ : 0 < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (k : ℝ) ^ (1 - ξ) / 2 ≤ (exterior ξ r k * R : ℕ) := by
  filter_upwards [eventually_rpow_gap hξ 2] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  have hfloor := Nat.lt_floor_add_one ((k : ℝ) ^ (1 - ξ))
  change _ < (width k (1 - ξ) : ℝ) + 1 at hfloor
  intro r R hr hR
  have hwidth : width k (1 - ξ) ≤ exterior ξ r k * R :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hR)
  exact le_trans (by linarith only [hk, hfloor] : (k : ℝ) ^ (1 - ξ) / 2 ≤ width k (1 - ξ))
    (by exact_mod_cast hwidth)

/-- The sum of the rounded physical capacities is at most five volume budgets. -/
theorem eventually_padded_charge {α ξ : ℝ} (hα : 0 < α) (a bc : ℕ) (hbc : 0 < bc)
    (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : ℝ, (k : ℝ) ^ (1 - ξ) / 2 ≤ W →
      let Z := (alphabet α k) ^ a
      ((blocksFor W bc Z * bc * Z ^ 2 : ℕ) : ℝ) ≤ 5 * W := by
  filter_upwards [eventually_labelCount_power hα a 2,
    eventually_rpow_gap hgap (2 * bc), eventually_ge_atTop 1] with k hZ hgapk hk
  intro W hW Z
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < alphabet α k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hZpos : 0 < Z := pow_pos hd a
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ (k : ℝ) ^ (1 - ξ) / 2).trans hW
  have hZ' : (Z : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * α * a) := by
    have he : 4 * α * a * (2 : ℕ) = 8 * α * a := by push_cast; ring
    rw [he] at hZ
    exact hZ
  have hround : (bc : ℝ) * Z ^ 2 ≤ W := by
    have h := (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2 * (bc : ℝ))).trans hgapk
    linarith only [h, hW]
  have hp := (pairWidth_bounds hWpos hbc hZpos).2
  rw [pairWidth, Nat.mul_comm bc] at hp
  change ((blocksFor W bc Z * bc : ℕ) : ℝ) * Z ^ 2 < _ at hp
  rw [Nat.cast_mul, Nat.cast_pow]
  linarith only [hp, hround]

/-- Uniform thresholds for the coordinate fraction, single-group load, padded
volume and incoming data of a physical team schedule. -/
theorem eventually_group_charge_room {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α / 3)
    (a bc M : ℕ) (hbc : 0 < bc) (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R → (R : ℝ) ≤ (k : ℝ) ^ (2 * α) →
      let d := alphabet α k
      let W := exterior ξ r k * R
      (a : ℝ) / d ≤ 1 / 10 ^ 6 ∧ 1024 * (10 * (M + 1) + 4) * R ≤ d ∧
        blocksFor W bc (d ^ a) * bc * (d ^ a) ^ 2 ≤ 5 * W ∧
        ∀ width : ℕ, width ≤ 3 * R * r * literal α k → 4096 * width ≤ W := by
  have hext : 0 < 1 - ξ := lt_of_le_of_lt (by positivity) hgap
  let C : ℕ := 1024 * (10 * (M + 1) + 4)
  filter_upwards [eventually_rpow_gap (show 0 < 3 * α by positivity) (10 ^ 6 * (a : ℝ)),
    eventually_rpow_gap (show 2 * α < 3 * α by linarith) C,
    eventually_padded_charge hα a bc hbc hgap, eventually_exterior_volume_lower hext,
    eventually_literals_le hξ 12288, eventually_ge_atTop 1] with k ha hC hpad hW hdata hk
  intro r R hr hR hRmax d W
  have hceil : (k : ℝ) ^ (3 * α) ≤ d := Nat.le_ceil _
  have hd : 0 < (d : ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).trans_le hceil
  rw [Real.rpow_zero, mul_one] at ha
  refine ⟨(div_le_iff₀ hd).mpr (by linarith only [ha, hceil]), ?_, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hRmax (Nat.cast_nonneg C)).trans (hC.trans hceil)
    exact_mod_cast h
  · exact_mod_cast hpad W (hW r R hr hR)
  · intro width hwidth
    calc
      4096 * width ≤ 4096 * (3 * R * r * literal α k) := Nat.mul_le_mul_left _ hwidth
      _ = (12288 * r * literal α k) * R := by ring
      _ ≤ W := Nat.mul_le_mul_right R (hdata r)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Prefix

/-- All rows reuse the same initialization program. -/
theorem initGen_mass_le (base cap : ℕ) : (initGen base cap).mass ≤ 300 := by
  let f := flagTerm base cap (.lit 0) (.index 0)
  have h := f.guard_mass_le
  have h' := f.not.guard_mass_le
  change 2+(3+f.guard.mass+f.not.guard.mass) ≤ 300
  simp [f,Term.mass,NatExpr.mass] at h h' ⊢
  omega

/-- A symbolic single-row check has fixed syntax outside the two copies of the
compiled match test. The size bound includes all gate expansion and temporary reads. -/
theorem stepGen_mass_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).mass ≤ 2000+160*i.mass+120*m.mass := by
  let k := NatExpr.index 0
  let a := rowTest base cap i.weaken k m.weaken (.lit false)
  let b := rowTest base cap i.weaken k m.weaken (flagTerm base cap i.weaken (.sub k (.lit 1)))
  have ha := a.guard_mass_le
  have hb := b.guard_mass_le
  change 2+(3+a.guard.mass+b.guard.mass) ≤ _
  simp only [a,b,k,rowTest,Term.mass_equal,Term.mass,mass_flagTerm,NatExpr.mass,
    Term.mass_weaken,NatExpr.mass_weaken] at ha hb ⊢
  omega

/-- Prefix initialization and all transitions occupy a single compact program even
when the number of prefix flags grows quadratically. -/
theorem generator_mass_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).mass ≤ 2500+120*(m (.index 0)).mass := by
  have h := initGen_mass_le base cap
  have h' := stepGen_mass_le base cap (.index 0) (m (.index 0))
  simp only [NatExpr.mass] at h'
  simp only [generator,Stmt.mass,NatExpr.mass]; omega

end Prefix

namespace Profile

open Prefix

private theorem mass_selector (off : ℕ) (p : Port) (w t depth : ℕ) :
    (selectTerm off p w t (.index depth)).mass ≤ 40*w+1 := by
  apply (mass_wordIs _ t 15 ?_).trans
  · simp
  · intro a ha; obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
    simp [portExpr,Port.expr,NatExpr.mass]

private theorem mass_range (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).mass ≤ 600*(w+1)*(terms+1) := by
  let ts := (List.range terms).map fun t => selectTerm off s w t (.index 0)
  have h := (Term.any ts).guard_mass_le
  have ht := sum_map_le ts Term.mass (40*w+1) (fun x hx => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx; exact mass_selector ..)
  have hl : ts.length = terms := by simp [ts]
  rw [Term.mass_any,hl] at h
  rw [hl] at ht
  change 2+(Term.any ts).guard.mass ≤ _
  nlinarith

private theorem mass_term (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).mass ≤ 6000*(w+1) := by
  let origin := termBase base copies t
  have h := generator_mass_le origin copies copies (selectTerm off s w t)
  have hs := mass_selector off s w t 0
  have hfin : ((if adv ≤ copies then flagTerm origin copies (.lit copies) (.lit adv)
      else .lit false).guard).mass ≤ 114 := by
    split <;> apply (Term.guard_mass_le _).trans <;> simp [Term.mass,NatExpr.mass]
  change 1+_+_ ≤ _
  dsimp only [origin] at h hfin
  omega

private theorem mass_route (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).mass ≤ 2000*(w+1) := by
  have h := (laneTest base off copies s w r).guard_mass_le
  have hs := mass_selector off s w r.term 2
  simp only [laneTest,Term.implies,Term.mass,Term.mass_equal,mass_flagTerm,NatExpr.mass,
    portExpr,Port.expr] at h
  have ht := (Term.lit (decide (r.term < terms))).guard_mass_le
  simp only [Term.mass] at ht
  simp only [routeGen,Stmt.mass,NatExpr.mass,laneTest,Term.implies,portExpr,Port.expr]; omega

/-- Static syntax is linear in the selector bit width and in the number of term
and route records, independently of copies, histogram counts and route lane counts. -/
theorem profileGen_mass_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).mass ≤ 10000*(w+1)*(hist.length+routes.length+1) := by
  have h₀ := mass_range off copies s w hist.length
  have h₁ := sum_map_le hist.zipIdx (fun p => (termGen base off copies s w p.2 p.1).mass)
    (6000*(w+1)) (fun p _ => mass_term ..)
  have h₂ := sum_map_le routes (fun r => (routeGen base off copies s w hist.length r).mass)
    (2000*(w+1)) (fun r _ => mass_route ..)
  simp only [List.length_zipIdx] at h₁
  simp only [profileGen,Stmt.mass,mass_sequence,List.map_map,Function.comp_def,List.length_map,List.length_zipIdx]
  nlinarith

end Profile
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCompactFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

theorem field_sequence_le (l : List Stmt) {M : ℕ} (hl : ∀ s ∈ l, s.field ≤ M) : (sequence l).field ≤ M := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons s l ih => exact max_le (hl s List.mem_cons_self) (ih fun t ht => hl _ (.tail _ ht))

theorem Term.fields_any (ts : List Term) (M : ℕ) (h : ∀ a ∈ ts, a.Fields M) : (Term.any ts).Fields M := by
  induction ts with
  | nil => trivial
  | cons a ts ih => exact ⟨h a List.mem_cons_self,ih (fun t ht => h _ (.tail _ ht))⟩

theorem NatExpr.field_weaken_le (a : NatExpr) : a.weaken.field ≤ a.field + 1 := by
  induction a <;> simp [weaken,field] <;> omega

/-- Shift to the candidate-count scope, reserving one extra unit for its lexical
counter depth. -/
theorem Term.fields_weaken (a : Term) {M : ℕ} (ha : a.Fields M) : a.weaken.Fields (M+1) := by
  induction a with
  | lit _ => trivial
  | wire v => exact v.field_weaken_le.trans (Nat.succ_le_succ ha)
  | paramBit v i => exact ⟨v.field_weaken_le.trans (Nat.succ_le_succ ha.1),i.field_weaken_le.trans (Nat.succ_le_succ ha.2)⟩
  | not a ih => exact ih ha
  | and a b ih ih' | or a b ih ih' => exact ⟨ih ha.1,ih' ha.2⟩

/-- Compiler-generated temporary depths do not exceed the starting depth plus
the Boolean node count. All other numeric fields come from the test itself. -/
theorem Term.emit_field_le (t : Term) {d M : ℕ} (hm : t.Fields M) (hd : d+t.nodes ≤ M) :
    (t.emit d).field ≤ M := by
  induction t generalizing d with
  | lit _ => exact Nat.zero_le _
  | wire a => exact max_le (show d ≤ M by omega) hm
  | paramBit a b => exact max_le hm.1 hm.2
  | not a ih =>
    simp only [nodes] at hd
    exact max_le (ih hm (by omega)) (Nat.zero_le _)
  | and a b ha hb | or a b ha hb =>
    simp only [nodes] at hd
    have he := ha hm.1 (show d+a.nodes ≤ M by omega)
    have hf := hb hm.2 (show d+1+b.nodes ≤ M by omega)
    simp [emit,sequence,Stmt.field,flip,he,hf]

theorem Term.guard_field_le (t : Term) {M : ℕ} (hm : t.Fields M) (hn : t.nodes ≤ M) : t.guard.field ≤ M :=
  max_le (t.emit_field_le hm (by simpa using hn)) (Nat.zero_le _)

namespace Prefix

/-- Numeric fields in the prefix generator are bounded by its explicit origin,
dimension, selector fields and the selector's bounded temporary depth. -/
theorem generator_field_le (base copies cap : ℕ) (m : NatExpr → Term) (M : ℕ)
    (hb : base ≤ M+1) (hc : cap+1 ≤ M+1) (hj : copies ≤ M+1)
    (hm : (m (.index 0)).Fields M) (hn : 4*(m (.index 0)).nodes+19 ≤ M+1) :
    (generator base copies cap m).field ≤ M+1 := by
  have hz : (flagTerm base cap (.lit 0) (.index 0)).Fields (M+1) := flag_fields _ _ _ _ hb hc (Nat.zero_le _) (Nat.zero_le _)
  have hinit : (initGen base cap).field ≤ M+1 := by
    simp only [initGen,Stmt.field,NatExpr.field,max_le_iff]
    exact ⟨hc,⟨Nat.zero_le _,Nat.zero_le _⟩,
      (Term.guard_field_le _ hz (by simp)),
      (Term.guard_field_le _ hz (by simp [Term.nodes]; omega))⟩
  have test (prior : Term) (hp : prior.Fields (M+1)) (hs : prior.nodes = 1) :
      (rowTest base cap (.index 1) (.index 0) (m (.index 0)).weaken prior).guard.field ≤ M+1 := by
    apply Term.guard_field_le
    · simp only [rowTest, Term.fields_equal, Term.Fields]
      refine ⟨flag_fields _ _ _ _ hb hc ?_ (Nat.zero_le _),
        ⟨Term.fields_weaken _ hm,flag_fields _ _ _ _ hb hc (by change 1 ≤ M+1; omega) (Nat.zero_le _)⟩,
        Term.fields_weaken _ hm,hp⟩
      simp [NatExpr.field]
    · simp [rowTest,Term.nodes,hs]; omega
  have h₀ := test (.lit false) trivial rfl
  have h₁ := test (flagTerm base cap (.index 1) (NatExpr.sub (.index 0) (.lit 1))) (flag_fields _ _ _ _ hb hc
    (by change 1 ≤ M+1; omega) (by simp [NatExpr.field])) rfl
  simp only [generator,Stmt.field,max_le_iff,NatExpr.field,stepGen,NatExpr.weaken]
  exact ⟨hinit,hj,hc,⟨Nat.zero_le _,Nat.zero_le _⟩,h₀,h₁⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetFinishCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Address leaves may add nodes to the syntax mass, beyond the Boolean gate count. -/
theorem Term.nodes_le_mass (t : Term) : t.nodes ≤ t.mass := by
  induction t <;> simp_all [nodes,mass] <;> omega

private theorem mass_all (l : List Term) :
    (Term.all l).mass = (l.map Term.mass).sum + l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Term.all,Term.mass] at ih ⊢; omega

/-- One constant-size comparison per reported bit, including its Boolean equality gates. -/
theorem digitChecks_mass (off : ℕ) (bits : List ℕ) :
    (digitChecks off bits (.index 0)).mass = 16*bits.length+1 := by
  simp [digitChecks,mass_all,List.map_map,Function.comp_def,Term.mass,NatExpr.mass,List.map_const']
  omega

/-- The final candidate loop contributes a constant number of syntax nodes plus a
linear scan of the binary reported digits, independently of its numerical trip count. -/
theorem finishCount_mass_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).mass ≤ 500*(bits.length+1) := by
  let flag := Prefix.flagTerm base cap (.lit cap) (.index 0)
  have hm : flag.mass = 8 := rfl
  have ha := (flag.implies (digitChecks off bits (.index 0))).guard_mass_le
  have hb := flag.not.guard_mass_le
  change 2 + (5 + (flag.implies _).guard.mass + flag.not.guard.mass) ≤ _
  simp only [Term.implies,Term.mass,digitChecks_mass,hm] at ha hb ⊢
  omega

private theorem fields_all (ts : List Term) {B : ℕ} (h : ∀ t ∈ ts, t.Fields B) : (Term.all ts).Fields B := by
  induction ts with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self, ih (fun t ht => h t (.tail _ ht))⟩

private theorem digits_fields (off : ℕ) (bits : List ℕ) {B : ℕ}
    (h : ∀ b ∈ bits, off+b ≤ B) (hl : bits.length ≤ B) :
    (digitChecks off bits (.index 0)).Fields B := by
  apply fields_all
  intro t ht
  obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hit,hai⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hi)
  rw [Term.fields_equal]
  exact ⟨h _ (hai ▸ List.getElem_mem _),Nat.zero_le _,hit.le.trans hl⟩

/-- The candidate cutoff is at most the actual occurrence cap. It contributes no
exponential literal even for a long reported field. -/
theorem finishCount_field_le (base off cap : ℕ) (bits : List ℕ) {B : ℕ}
    (hb : base ≤ B) (hc : cap+1 ≤ B) (ha : ∀ b ∈ bits, off+b ≤ B)
    (hd : 16*bits.length+20 ≤ B) : (finishCount base off cap bits).field ≤ B := by
  let flag := Prefix.flagTerm base cap (.lit cap) (.index 0)
  have hf : flag.Fields B := by
    simp [flag,Prefix.flagTerm,Term.Fields,NatExpr.field,hb,hc]
  have hu := digits_fields off bits ha (by omega)
  have ht := Nat.min_le_left cap (2^bits.length-1)
  apply max_le hc (max_le (max_le (max_le (Nat.zero_le _) (ht.trans (by omega))) (Nat.zero_le _)) ?_)
  refine max_le (Term.guard_field_le _ (show (flag.implies _).Fields B from ⟨hf,hu⟩) ?_)
    (Term.guard_field_le _ (show flag.not.Fields B from hf) ?_)
  · apply (Term.nodes_le_mass _).trans
    simp only [Term.implies,Term.mass,Prefix.mass_flagTerm,NatExpr.mass,digitChecks_mass]; omega
  · apply (Term.nodes_le_mass _).trans
    simp only [Term.mass,Prefix.mass_flagTerm,NatExpr.mass]; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileAuxRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- Allocating and discharging `len` flags adds exactly thirteen binary
instruction symbols per slot to the private stream. -/
theorem work_localFlags (len : ℕ) (checker : Stmt) (env : List ℕ) :
    work (localFlags len checker) env = work checker env + 13 * len := by
  simp [localFlags, work_loop, NatExpr.eval, CellMacro.Op.bits, List.map_const']
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

private theorem port_le {M off i k : ℕ} {p : CellSparse.Port} (hp : PortBound M p)
    (ho : off ≤ (M+1)^3) (hi : i ≤ M) (hk : k ≤ M) :
    off+p.atBit i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+(M+M*M+M*M) := by obtain ⟨_,_,_⟩ := hp; unfold Port.atBit; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

private theorem flags_le {M base copies t i k : ℕ} (hb : base ≤ (M+1)^3) (hc : copies ≤ M) (ht : t ≤ M)
    (hi : i ≤ M) (hk : k ≤ M) : address (termBase base copies t) copies i k ≤ 4*(M+1)^3 := by
  calc
    _ ≤ (M+1)^3+M*((M+1)*(M+1))+M*(M+1)+M := by unfold termBase address; gcongr
    _ ≤ _ := by nlinarith [Nat.zero_le (M^3)]

/-- At scale `M` the complete profile check, including all decoded unary offsets, has
a fixed degree-nine private clock. No cost assumption about compiled tests is needed. -/
theorem budget_polynomial {base off copies w M : ℕ} {s : CellSparse.Port} {hist : List ℕ}
    {routes : List Route} (e : List ℕ) (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3)
    (hc : copies ≤ M) (hw : w ≤ M) (hh : hist.length ≤ M) (hr : routes.length ≤ M)
    (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    budget ((profileGen base off copies s w hist routes).expand e) ≤ 15000*(M+2)^9 := by
  let A := 4*(M+1)^3
  have ha : ReadBound base off copies s w hist.length routes A := by
    constructor
    · intro i hi k hk; exact port_le hs hoff (hi.le.trans hc) (hk.le.trans hw)
    · intro t ht i hi k hk
      exact flags_le hbase hc (ht.le.trans hh) (hi.trans hc) (hk.trans hc)
    · intro r hm i hi k hk j hj
      obtain ⟨ht,hl,hp,hp'⟩ := hroute r hm
      exact ⟨port_le hp hoff (hi.le.trans hc) (hj.le.trans hl), port_le hp' hoff (hk.trans hc) (hj.le.trans hl),
        flags_le hbase hc ht (hi.le.trans hc) (hk.trans hc)⟩
  apply (profileGen_budget_le _ _ _ _ _ _ _ e A M ha (fun r hm => (hroute _ hm).2.1)).trans
  let N := 40*(M+1)^2
  have hn : maxNodes w hist.length ≤ N := by
    change (40*w+40)*(hist.length+1) ≤ 40*(M+1)^2
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ = _ := by ring
  have htests : copies+hist.length*((copies+1)*(copies+1)+1)+routes.length*(1+copies*(copies+1)*M) ≤
      M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M) := by gcongr
  have hguard : guardCost A (maxNodes w hist.length) ≤ N*(A+N+20)+5 := by unfold guardCost; gcongr
  calc
    _ ≤ 5*(M+M*((M+1)*(M+1)+1)+M*(1+M*(M+1)*M))*(N*(A+N+20)+5)+2 := by gcongr
    _ ≤ _ := by
      dsimp [N,A]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem port_read_le {M i k : ℕ} {p : CellSparse.Port} (hp : Profile.PortBound M p)
    (hi : i ≤ M) (hk : k ≤ M) : p.atBit i k ≤ M + M*M + M*M := by
  obtain ⟨_,_,_⟩ := hp
  unfold Port.atBit
  gcongr

/-- The length of the working binary stream is bounded by the physical
instruction clock, including every unary offset. -/
theorem work_le_budget (s : Stmt) (env : List ℕ) : work s env ≤ budget (s.expand env) := by
  have h (ops : List Op) : (stream ops).length ≤ (ops.map Op.ticks).sum := by
    induction ops with
    | nil => rfl
    | cons o ops ih =>
      have ho : o.bits.length ≤ o.ticks := by
        cases o <;> simp [Op.bits, Op.ticks]
        omega
      change (o.bits ++ stream ops).length ≤ o.ticks + (ops.map Op.ticks).sum
      rw [List.length_append]
      exact Nat.add_le_add ho ih
  exact (h _).trans (Nat.le_add_right _ _)

private theorem range_cost {M c l : ℕ} (hc : c ≤ M) (hl : l ≤ M) (t : Term) (env : List ℕ)
    (ht : t.nodes ≤ 9) (hread : ∀ i < c, ∀ k < l, t.Bounded (k::i::env) (M+M*M+M*M)) :
    work (.loop (.lit c) (.loop (.lit l) t.guard)) env ≤ 16000*(M+2)^9 := by
  let cost := 9*(M+M*M+M*M+9+20)+5
  have h := work_loop_le (.lit c) _ env (l*cost) (fun i hi =>
    work_loop_le (.lit l) _ (i::env) cost (fun k hk => Term.work_guard_le _ _ (hread i hi k hk) ht))
  change work _ env ≤ c*(l*cost) at h
  apply h.trans
  calc
    _ ≤ M*(M*cost) := by gcongr
    _ ≤ _ := by
      dsimp [cost]
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8), Nat.zero_le (M^9)]

/-- A single bounded record uses at most degree-nine expanded bytecode length. -/
theorem recordGuard_work_le {M : ℕ} (boxes : List (List Factor)) (r : Record) (env : List ℕ)
    (hr : r.GuardBound M) : work (recordGuard boxes r) env ≤ 16000*(M+2)^9 := by
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    exact port_read_le hp (hi.le.trans hc) (hk.le.trans hl)
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply range_cost hc hl _ env (by simp [Term.nodes])
    intro i hi k hk
    apply (Term.bounded_equal ..).mpr
    exact ⟨port_read_le hp (hi.le.trans hc) (hk.le.trans hl),
      port_read_le hq (hi.le.trans hc) (hk.le.trans hl)⟩
  | box id base c stride =>
    have h : work (recordGuard boxes (.box id base c stride)) env = 7 := rfl
    rw [h]
    have := Nat.one_le_pow 9 (M+2) (by omega)
    omega
  | profile c s w hist routes =>
    obtain ⟨hc, hw, hh, hr, hs, hroutes⟩ := hr
    let len := Profile.auxSize c hist.length
    have hlen : len ≤ (M+1)^3 := by
      change hist.length * ((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    have hb := Profile.budget_polynomial (base := 0) (off := len) env (Nat.zero_le _) hlen
      hc hw hh hr hs hroutes
    have hc' := (work_le_budget _ _).trans hb
    have hpow : (M+1)^3 ≤ (M+2)^9 :=
      (Nat.pow_le_pow_left (by omega : M+1 ≤ M+2) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
    change work (localFlags len _) env ≤ _
    rw [work_localFlags]
    change work (Profile.profileGen 0 len c s w hist routes) env + 13*len ≤ _
    omega

/-- The sum of the expanded binary lengths of all public record guards. -/
theorem Directory.recordGuards_work_le (D : Directory) (env : List ℕ) (M : ℕ)
    (h : ∀ r ∈ D.records, r.GuardBound M) :
    work D.recordGuards env ≤ D.records.length * (16000*(M+2)^9) := by
  rw [Directory.recordGuards, work_sequence, List.map_map]
  exact sum_map_le D.records _ _ (fun r hr => recordGuard_work_le D.boxes r env (h r hr))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileBinarySize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

private theorem port_fields (off : ℕ) (p : Port) (i k : NatExpr) {B : ℕ} (ho : off ≤ B)
    (hp : PortBound B p) (hi : i.field ≤ B) (hk : k.field ≤ B) : (portExpr off p i k).field ≤ B := by
  simp [portExpr,Port.expr,NatExpr.field,ho,hp.1,hp.2.1,hp.2.2,hi,hk]

private theorem selectTerm_fields (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {B : ℕ}
    (ho : off ≤ B) (hp : PortBound B p) (hw : w ≤ B) (hi : i.field ≤ B) :
    (selectTerm off p w t i).Fields B := by
  apply wordIs_fields
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
  exact port_fields _ _ _ _ ho hp hi ((List.mem_range.mp hk).le.trans hw)

private theorem flag_fields' (base cap : ℕ) (i k : NatExpr) {B : ℕ} (hb : base ≤ B) (hc : cap+1 ≤ B)
    (hi : i.field ≤ B) (hk : k.field ≤ B) : (flagTerm base cap i k).Fields B := by
  simp [flagTerm,Term.Fields,NatExpr.field,hb,hc,hi,hk]

private theorem portBound_mono {M B : ℕ} {p : Port} (h : PortBound M p) (hle : M ≤ B) : PortBound B p :=
  ⟨h.1.trans hle,h.2.1.trans hle,h.2.2.trans hle⟩

private theorem nodes_range (off : ℕ) (s : Port) (w terms : ℕ) :
    (Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).nodes ≤ maxNodes w terms := by
  rw [Term.nodes_any, List.length_map, List.length_range]
  have hh := sum_map_le ((List.range terms).map fun t => selectTerm off s w t (.index 0)) Term.nodes
    (10*w+1) (fun v hv => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv; simp)
  simp only [List.length_map,List.length_range] at hh
  unfold maxNodes
  nlinarith

/-- The largest literal in the descriptor is bounded cubically by the numeric
cell scale. Scratch offsets are charged alongside original wire and flag offsets. -/
theorem profileGen_field_le {base off copies w M : ℕ} {s : Port} {hist : List ℕ} {routes : List Route}
    (hbase : base ≤ (M+1)^3) (hoff : off ≤ (M+1)^3) (hc : copies ≤ M) (hw : w ≤ M)
    (hh : hist.length ≤ M) (hs : PortBound M s)
    (hroute : ∀ r ∈ routes, r.term ≤ M ∧ r.lanes ≤ M ∧ PortBound M r.original ∧ PortBound M r.compact) :
    (profileGen base off copies s w hist routes).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3
  have hMB : M+3 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have ho : off ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hs' : PortBound B s := portBound_mono hs (by omega)
  have horig (t : ℕ) (ht : t ≤ M) : termBase base copies t ≤ B := by
    unfold termBase
    calc
      _ ≤ (M+1)^3+M*((M+1)*(M+1)) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hmax : maxNodes w hist.length ≤ B := by
    unfold maxNodes
    calc
      _ ≤ (40*M+40)*(M+1) := by gcongr
      _ ≤ _ := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hrow : 4*(10*w+1)+19 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  change _ ≤ B+1
  refine max_le ?_ (max_le (field_sequence_le _ ?_) (field_sequence_le _ ?_))
  · apply Nat.le_succ_of_le
    apply max_le (hc.trans (by omega))
    apply Term.guard_field_le
    · apply Term.fields_any
      intro a ha
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
      exact selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _)
    · exact (nodes_range off s w hist.length).trans hmax
  · intro st hst
    obtain ⟨⟨adv,t⟩,hp,rfl⟩ := List.mem_map.mp hst
    have ht : t < hist.length := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
    have hb := horig t (ht.le.trans hh)
    apply max_le
    · exact generator_field_le _ _ _ _ B hb.step (by omega) (by omega)
        (selectTerm_fields _ _ _ _ _ ho hs' (by omega) (Nat.zero_le _))
        (by simp [selectTerm_nodes]; omega)
    · apply Nat.le_succ_of_le
      split <;> rename_i h <;> apply Term.guard_field_le
      · exact flag_fields' _ _ _ _ hb (by omega) (by change copies ≤ B; omega) (by change adv ≤ B; omega)
      · simp; omega
      · trivial
      · change 1 ≤ B; omega
  · intro st hst
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hst
    obtain ⟨ht,hl,hpo,hpc⟩ := hroute r hr
    have hb := horig r.term ht
    apply Nat.le_succ_of_le
    apply max_le (Term.guard_field_le (.lit _) trivial (by change 1 ≤ B; omega))
    refine max_le (show copies ≤ B by omega) (max_le (show copies+1 ≤ B by omega)
      (max_le (show r.lanes ≤ B by omega) (Term.guard_field_le _ ?_ ?_)))
    · simp only [laneTest,Term.implies,Term.Fields,Term.fields_equal]
      refine ⟨⟨selectTerm_fields _ _ _ _ _ ho hs' (by omega) (by change 2 ≤ B; omega),
        flag_fields' _ _ _ _ hb (by omega) (by change 2 ≤ B; omega) (by change 1 ≤ B; omega)⟩,?_,?_⟩
      · exact port_fields _ _ _ _ ho (portBound_mono hpo (by omega)) (by change 2 ≤ B; omega) (Nat.zero_le _)
      · exact port_fields _ _ _ _ ho (portBound_mono hpc (by omega)) (by change 1 ≤ B; omega) (Nat.zero_le _)
    · simp [laneTest,Term.implies,Term.nodes]; omega

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- The compact count agrees with the number of rows visited by the private scan. -/
theorem Directory.visitCount_eq (D : Directory) : D.visitCount = D.occurrences.length := by
  rw [visitCount, ← D.blocks_visits, List.length_flatMap]
  simp only [BoxBlock.length_visits]

namespace Gadget

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSweepCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem sum_map_mono {α : Type} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem fragment_mass (w : Factor → ℕ) (b : BoxBlock) (body : FactorBody) (start : ℕ)
    (h : ∀ f ∈ b.factors, ∀ j off copy, j.mass ≤ 7 → off.mass ≤ 5 → copy.mass ≤ 1 →
      (body f j off copy).mass ≤ w f) :
    (b.fragment start body).mass ≤ 3 + b.factors.length + (b.factors.map w).sum := by
  let emit (z : Factor × ℕ) := body z.1
    (.add (.add (.lit start) (.mul (.index 0) (.lit b.factors.length))) (.lit z.2))
    (.add (.lit b.base) (.mul (.index 0) (.lit b.stride))) (.index 0)
  have hh := sum_map_mono b.factors.zipIdx (Stmt.mass ∘ emit) (w ∘ Prod.fst)
    (fun z hz => h z.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hz)) _ _ _ le_rfl le_rfl le_rfl)
  have eq : b.factors.zipIdx.map (w ∘ Prod.fst) = b.factors.map w := by
    rw [← List.map_map, List.zipIdx_map_fst]
  rw [eq] at hh
  change 2+(sequence (b.factors.zipIdx.map emit)).mass ≤ _
  rw [mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  omega

/-- A static copy of each factor body, its row delimiter, and one loop header per block. -/
theorem sweep_mass_le (w : Factor → ℕ) (bs : List BoxBlock) (body : FactorBody) (start : ℕ)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ j off copy,
      j.mass ≤ 7 → off.mass ≤ 5 → copy.mass ≤ 1 → (body f j off copy).mass ≤ w f) :
    (sweep body bs start).mass ≤ sweepMass w bs := by
  induction bs generalizing start with
  | nil => rfl
  | cons b bs ih =>
    have hb := fragment_mass w b body start (h b List.mem_cons_self)
    have ht := ih (start + b.copies*b.factors.length) (fun y hy => h y (.tail _ hy))
    simp only [sweep,Stmt.mass,sweepMass,List.map_cons,List.sum_cons] at ht ⊢
    omega

private theorem fragment_field (b : BoxBlock) (body : FactorBody) (start : ℕ) {M B : ℕ}
    (hb : b.HeaderBound M) (hs : start ≤ M) (hM : M ≤ B)
    (h : ∀ f ∈ b.factors, ∀ j off copy, j.field ≤ M → off.field ≤ M → copy.field ≤ M →
      (body f j off copy).field ≤ B) : (b.fragment start body).field ≤ B := by
  obtain ⟨hbase,hstride,hcopies,hlen⟩ := hb
  apply max_le (hcopies.trans hM) (field_sequence_le _ ?_)
  intro t ht
  obtain ⟨⟨f,i⟩,hi,rfl⟩ := List.mem_map.mp ht
  have hget := List.mem_zipIdx_iff_getElem?.mp hi
  have hix := (List.getElem?_eq_some_iff.mp hget).1
  apply h f (List.mem_of_getElem? hget) _ _ _ <;> simp only [NatExpr.field,max_le_iff] <;> omega

/-- All derived start indices are bounded by the last global occurrence number, while
the lexical index and per-block offsets use only the public header fields. -/
theorem sweep_field_le (bs : List BoxBlock) (body : FactorBody) (start : ℕ) {M B : ℕ}
    (hM : M ≤ B) (hs : start + (bs.map fun b => b.copies*b.factors.length).sum ≤ M)
    (hb : ∀ b ∈ bs, b.HeaderBound M)
    (h : ∀ b ∈ bs, ∀ f ∈ b.factors, ∀ j off copy,
      j.field ≤ M → off.field ≤ M → copy.field ≤ M → (body f j off copy).field ≤ B) :
    (sweep body bs start).field ≤ B := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons] at hs
    apply max_le (fragment_field _ _ _ (hb _ List.mem_cons_self) (by omega) hM (h _ List.mem_cons_self))
    exact ih _ (by omega) (fun x hx => hb x (.tail _ hx)) (fun x hx => h x (.tail _ hx))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- A bank prefix shifts the address bound of every original wire by its length. -/
theorem Factor.readBound_shift (f : Factor) (aux off copy A : ℕ) (h : f.ReadBound off copy A) :
    (f.shift aux).ReadBound (aux + off) copy (aux + A) := by
  cases f <;> simp only [Factor.shift, Factor.ReadBound, Port.atBit_shift, Nat.add_assoc,
    Nat.add_le_add_iff_left] at h ⊢ <;> exact h

/-- Each selected row contributes at most one word equality and one disjunction node. -/
theorem rowTest_nodes_le {α : Type} («as» : List NatExpr) (p : α → Bool) (rs : List α) :
    (rowTest «as» p rs).nodes ≤ rs.length*(10*«as».length+2)+1 := by
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs «as» z.2) else none
  have hlen : ts.length ≤ rs.length := by
    exact (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hs := sum_map_le ts Term.nodes (10*«as».length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := rowTest_member «as» p rs t ht
    rw [OAI.Computability.BorderVNP.CellSparse.Profile.wordIs_nodes])
  change (Term.any ts).nodes ≤ _
  rw [Term.nodes_any]
  calc
    _ ≤ ts.length*(10*«as».length+2)+1 := by rw [show 10*«as».length+2 = 10*«as».length+1+1 by omega, Nat.mul_succ]; omega
    _ ≤ _ := by gcongr

private theorem row_nodes {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {M : ℕ} (h : ws.length ≤ M ∧ rs.length ≤ M) :
    (rowTest (tableWires off ws) p rs).nodes + 1 ≤ factorNodeBound M := by
  have hr := rowTest_nodes_le (tableWires off ws) p rs
  rw [show (tableWires off ws).length = ws.length by simp [tableWires]] at hr
  have hb := Nat.mul_le_mul h.2 (show 10*ws.length+2 ≤ 10*M+2 by omega)
  unfold factorNodeBound
  nlinarith

private theorem row_bounded {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (e : List ℕ) {A : ℕ} (h : ∀ w ∈ ws, off.eval e + w ≤ A) :
    (rowTest (tableWires off ws) p rs).Bounded e A := by
  apply Term.bounded_any
  intro t ht
  obtain ⟨j,rfl⟩ := rowTest_member _ _ _ t ht
  apply OAI.Computability.BorderVNP.CellSparse.Profile.wordIs_bounded
  intro a ha
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
  exact h _ hw

/-- Size of the positive-or-present factor test, including the unary-use equality. -/
theorem factorPass_nodes_le (off copy : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorPass off copy f).nodes ≤ factorNodeBound M := by
  cases f with
  | truth w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | sign w r | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun _ => true) r h)
  | unary w p => simp [factorPass, Term.nodes, factorNodeBound]; nlinarith

/-- Size of the sign parity test. -/
theorem factorSign_nodes_le (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSign off f).nodes ≤ factorNodeBound M := by
  cases f with
  | sign w r => exact (Nat.le_succ _).trans (row_nodes off w id r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of one gadget selector, used in every generated count candidate. -/
theorem factorSelect_nodes_le (off : NatExpr) (id : ℕ) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (factorSelect off id f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact (Nat.le_succ _).trans (row_nodes off w (fun x => decide (x = id)) r h)
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- Size of the test for an out-of-range identifier. -/
theorem rangeTerm_nodes_le (limit : ℕ) (off : NatExpr) (f : Factor) {M : ℕ} (h : f.TableBound M) :
    (rangeTerm limit off f).nodes ≤ factorNodeBound M := by
  cases f with
  | gadget w r => exact row_nodes off w (fun x => decide (limit ≤ x)) r h
  | _ => change 1 ≤ (10*M+10)*(M+1); nlinarith

/-- All reads of the factor-presence test are covered by its physical address bound. -/
theorem factorPass_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorPass off copy f).Bounded e A := by
  cases f with
  | truth w r => exact row_bounded off w id r e h
  | sign w r | gadget w r => exact row_bounded off w (fun _ => true) r e h
  | unary w p => exact (Term.bounded_equal ..).mpr h

/-- All reads of a sign table occur at its original wires. -/
theorem factorSign_bounded (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSign off f).Bounded e A := by
  cases f with
  | sign w r => exact row_bounded off w id r e h
  | _ => trivial

/-- The gadget-ID test is bounded even for a missing or out-of-range table row. -/
theorem factorSelect_bounded (off copy : NatExpr) (id : ℕ) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (factorSelect off id f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (x = id)) r e h
  | _ => trivial

/-- The range test inspects only its actual private table wires. -/
theorem rangeTerm_bounded (limit : ℕ) (off copy : NatExpr) (f : Factor) (e : List ℕ) {A : ℕ}
    (h : f.ReadBound (off.eval e) (copy.eval e) A) : (rangeTerm limit off f).Bounded e A := by
  cases f with
  | gadget w r => exact row_bounded off w (fun x => decide (limit ≤ x)) r e h
  | _ => trivial

/-- One sign update costs the same five-symbol opcode as a guard. -/
theorem Term.work_sign_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.sign e ≤ guardCost A N := by
  have hw := t.work_guard_le e hA hN
  simpa only [sign, guard, work_seq, work_fixed, guardCost, Op.bits, List.length_cons, List.length_nil] using hw

/-- One box contributes its copy multiplicity times its one-copy row count. The
per-row hypothesis can use both the occurring factor and its absolute row number. -/
theorem BoxBlock.fragment_work_le (b : BoxBlock) (start : ℕ) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ b.visits →
      j.eval env < start + b.visits.length → work (body f j off i) env ≤ C) :
    work (b.fragment start body) e ≤ b.visits.length*C := by
  rw [BoxBlock.length_visits, Nat.mul_assoc]
  apply work_loop_le
  intro i hi
  change i < b.copies at hi
  rw [work_sequence]
  simp only [List.map_map]
  apply (sum_map_le b.factors.zipIdx _ C ?_).trans_eq (by simp)
  intro z hz
  have hi' := List.mem_zipIdx_iff_getElem?.mp hz
  have hzlt : z.2 < b.factors.length := by
    by_contra! hh
    simp [List.getElem?_eq_none_iff.mpr hh] at hi'
  have hzmem : z.1 ∈ b.factors := List.mem_of_getElem? hi'
  apply h
  · exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨z.1,hzmem,rfl⟩⟩
  · simp only [NatExpr.eval, List.getD_cons_zero, BoxBlock.length_visits]
    have hu : (i+1)*b.factors.length ≤ b.copies*b.factors.length := by gcongr; omega
    rw [Nat.succ_mul] at hu
    omega

/-- Aggregate any uniform per-occurrence work bound over the compact repeated-box sweep. -/
theorem sweep_work_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ bs.flatMap BoxBlock.visits →
      j.eval env < start + (bs.flatMap BoxBlock.visits).length → work (body f j off i) env ≤ C) :
    work (sweep body bs start) e ≤ (bs.flatMap BoxBlock.visits).length*C := by
  induction bs generalizing start with
  | nil => simp [sweep, work, Stmt.expand, stream]
  | cons b bs ih =>
    rw [sweep, work_seq, List.flatMap_cons, List.length_append, Nat.add_mul]
    apply Nat.add_le_add
    · apply b.fragment_work_le
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_left _ hz)
      simp only [List.flatMap_cons, List.length_append]; omega
    · apply ih
      intro f j off i env hz hj
      apply h _ _ _ _ _ (List.mem_append_right _ hz)
      simp only [List.flatMap_cons, List.length_append, BoxBlock.length_visits]
      omega

/-- Bound a directory sweep by the privately expanded number of visited factors. -/
theorem Directory.sweep_work_le (D : Directory) (body : FactorBody) (e : List ℕ) (C : ℕ)
    (h : ∀ f j off i env, (⟨f, off.eval env, i.eval env⟩ : Occurrence) ∈ D.occurrences →
      j.eval env < D.visitCount → work (body f j off i) env ≤ C) :
    work (sweep body D.blocks 0) e ≤ D.visitCount*C := by
  rw [D.visitCount_eq, ← D.blocks_visits]
  apply BorderVNP.CellSparse.sweep_work_le
  simpa only [D.blocks_visits, Nat.zero_add, D.visitCount_eq] using h

/-- Expanded work of the sign/presence scan, charging both tests on each row. -/
theorem factorSweep_work_le (D : Directory) (aux : ℕ) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work (sweep (factorBody aux) D.blocks 0) e ≤ D.visitCount*(2*guardCost (aux+A) (factorNodeBound M)) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  have hA := f.readBound_shift aux _ _ _ hr
  have hM := (f.tableBound_shift aux M).mpr ht
  let physical := NatExpr.add (.lit aux) off
  have h₁ := Term.work_guard_le _ env (factorPass_bounded physical i (f.shift aux) env hA)
    (factorPass_nodes_le physical i (f.shift aux) hM)
  have h₂ := Term.work_sign_le _ env (factorSign_bounded physical i (f.shift aux) env hA)
    (factorSign_nodes_le physical (f.shift aux) hM)
  rw [factorBody, work_seq]
  change _ ≤ 2*guardCost (aux+A) (factorNodeBound M)
  exact (Nat.add_le_add h₁ h₂).trans_eq (by simp [two_mul, guardCost])

/-- Expanded work of all gadget range checks. -/
theorem Directory.rangeGuard_work_le (D : Directory) (e : List ℕ) {M A : ℕ} (h : D.BoxBounds M A) :
    work D.rangeGuard e ≤ D.visitCount*guardCost A (factorNodeBound M) := by
  apply D.sweep_work_le
  intro f j off i env hz _
  obtain ⟨ht,hr⟩ := h _ hz
  exact Term.work_guard_le _ _ (rangeTerm_bounded _ off i f env hr) (rangeTerm_nodes_le _ off f ht)

/-- All candidate prefix flags and gadget selectors are charged for every original row. -/
theorem Gadget.steps_work_le (D : Directory) (cap aux id : ℕ) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A)
    (ha : ∀ i ≤ D.visitCount, ∀ k ≤ cap, Prefix.address 0 cap i k ≤ aux + A) :
    work (sweep (stepBody cap aux id) D.blocks 0) e ≤
      D.visitCount*((cap+1)*guardCost (aux+A) (4*factorNodeBound M+19)) := by
  apply D.sweep_work_le
  intro f j off i env hz hj
  obtain ⟨ht,hr⟩ := h _ hz
  let physical := NatExpr.add (.lit aux) off
  have hn := factorSelect_nodes_le physical id (f.shift aux) ((f.tableBound_shift aux M).mpr ht)
  apply Prefix.stepGen_work_le _ _ _ _ _ _ _
  · exact factorSelect_bounded physical i id (f.shift aux) env (f.readBound_shift aux _ _ _ hr)
  · dsimp only [physical] at hn
    omega
  · exact fun k hk => ⟨ha _ hj.le k hk, ha _ hj k hk⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxFactorCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every one-copy factor consumes at least one syntax node. -/
theorem Factor.one_le_staticMass (f : Factor) : 1 ≤ f.staticMass := by
  cases f <;> simp [staticMass] <;> nlinarith

private theorem row_mass {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    (ho : off.mass ≤ 7) : (rowTest (tableWires off ws) p rs).mass ≤ 30*((ws.length+1)*(rs.length+1)) := by
  let «as» := tableWires off ws
  let ts := rs.zipIdx.filterMap fun z => if p z.1 then some (wordIs «as» z.2) else none
  have hl : ts.length ≤ rs.length := (List.length_filterMap_le ..).trans_eq (List.length_zipIdx ..)
  have hsum := sum_map_le ts Term.mass (28*ws.length+1) (fun t ht => by
    obtain ⟨j,rfl⟩ := OAI.Computability.BorderVNP.CellSparse.rowTest_member _ _ _ _ ht
    apply (OAI.Computability.BorderVNP.CellSparse.Profile.mass_wordIs _ j 9 ?_).trans_eq
    · simp [«as»,tableWires]
    · intro a ha
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
      change 1+off.mass+1 ≤ 9
      omega)
  have hm := Nat.mul_le_mul_right (28*ws.length+1) hl
  change (Term.any ts).mass ≤ _
  rw [Term.mass_any]
  nlinarith

private theorem pass_mass (f : Factor) (off copy : NatExpr) (ho : off.mass ≤ 7) (hc : copy.mass ≤ 1) :
    (factorPass off copy f).mass ≤ 50*f.staticMass := by
  cases f with
  | truth w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | sign w r | gadget w r => exact (row_mass off w (fun _ => true) r ho).trans (by simp only [Factor.staticMass]; omega)
  | unary w p => simp [factorPass, Term.mass, Port.expr, NatExpr.mass, Factor.staticMass]; omega

private theorem sign_mass (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (factorSign off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | sign w r => exact (row_mass off w id r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

/-- Syntax mass of a gadget selector with the shifted copy-offset expression. -/
theorem factorSelect_mass_le (off : NatExpr) (id : ℕ) (f : Factor) (ho : off.mass ≤ 7) :
    (factorSelect off id f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r => exact (row_mass off w (fun x => decide (x = id)) r ho).trans (by simp only [Factor.staticMass]; omega)
  | _ => change 1 ≤ _; omega

private theorem range_mass (limit : ℕ) (f : Factor) (off : NatExpr) (ho : off.mass ≤ 7) :
    (rangeTerm limit off f).mass ≤ 50*f.staticMass := by
  have hf := f.one_le_staticMass
  cases f with
  | gadget w r =>
    have ht := row_mass off w (fun x => decide (limit ≤ x)) r ho
    have hp := Factor.one_le_staticMass (.gadget w r)
    change 1 + (rowTest ..).mass ≤ _
    change 1 ≤ (w.length+1)*(r.length+1) at hp
    simp only [Factor.staticMass]
    omega
  | _ => change 1 ≤ _; omega

/-- Public syntax of a presence/sign update, independent of all numerical offsets. -/
theorem factorBody_mass_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hOff : off.mass ≤ 5) (hCopy : copy.mass ≤ 1) :
    (factorBody aux f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  let g := f.shift aux
  let pass := factorPass a copy g
  let sign := factorSign a g
  have hp : pass.mass ≤ 50*f.staticMass := by simpa [pass,g] using pass_mass g a copy ha hCopy
  have hs : sign.mass ≤ 50*f.staticMass := by simpa [sign,g] using sign_mass g a ha
  have hg := pass.guard_mass_le
  have ht := sign.emit_mass_le 0
  have hf := f.one_le_staticMass
  change 1 + pass.guard.mass + (1 + (sign.emit 0).mass + 1) ≤ _
  omega

/-- Public syntax of an out-of-range guard. -/
theorem rangeBody_mass_le (limit : ℕ) (f : Factor) (off : NatExpr) (hOff : off.mass ≤ 5) :
    (rangeTerm limit off f).guard.mass ≤ 10000*f.staticMass := by
  have h := range_mass limit f off (by omega)
  have hg := (rangeTerm limit off f).guard_mass_le
  have hf := f.one_le_staticMass
  omega

/-- The candidate loop stores a fixed template and two copies of the same gadget test. -/
theorem Gadget.stepBody_mass_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr)
    (hIdx : idx.mass ≤ 7) (hOff : off.mass ≤ 5) :
    (stepBody cap aux id f idx off copy).mass ≤ 10000*f.staticMass := by
  let a := NatExpr.add (.lit aux) off
  have ha : a.mass ≤ 7 := by change 1+1+off.mass ≤ 7; omega
  have hm := factorSelect_mass_le a id (f.shift aux) ha
  rw [Factor.staticMass_shift] at hm
  have h := Prefix.stepGen_mass_le 0 cap idx (factorSelect a id (f.shift aux))
  have hf := f.one_le_staticMass
  change (Prefix.stepGen 0 cap idx (factorSelect a id (f.shift aux))).mass ≤ _
  omega

private theorem row_fields {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool) (rs : List α)
    {B : ℕ} (ho : off.field ≤ B) (hw : ∀ w ∈ ws, w ≤ B) :
    (rowTest (tableWires off ws) p rs).Fields B := by
  apply Term.fields_any
  intro t ht
  obtain ⟨j,rfl⟩ := OAI.Computability.BorderVNP.CellSparse.rowTest_member _ _ _ _ ht
  apply OAI.Computability.BorderVNP.CellSparse.Profile.wordIs_fields
  intro a ha
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp ha
  exact max_le ho (hw _ h)

/-- Field bounds for a gadget-ID selector depend only on the actual wire literals. -/
theorem factorSelect_fields (off : NatExpr) (id : ℕ) (f : Factor) {M B : ℕ}
    (hf : f.FieldBound M) (hM : M ≤ B) (ho : off.field ≤ B) : (factorSelect off id f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (x=id)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private theorem shifted_fields (aux : ℕ) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (h : aux+M ≤ B) : (f.shift aux).FieldBound B := by
  have hM : M ≤ B := by omega
  constructor
  · rw [Factor.tableBound_shift]
    have ht := hf.1
    cases f <;> simp_all [Factor.TableBound] <;> omega
  · have hg := hf.2
    cases f <;> simp only [Factor.shift, Port.shift] at hg ⊢
    all_goals first | exact fun w hw => (hg w hw).trans hM | exact ⟨hg.1.trans hM,by omega,hg.2.2.1.trans hM,hg.2.2.2.trans hM⟩

private theorem pass_fields (off copy : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) (hc : copy.field ≤ B) : (factorPass off copy f).Fields B := by
  cases f with
  | truth w r => exact row_fields off w id r ho hf.2
  | sign w r | gadget w r => exact row_fields off w (fun _ => true) r ho hf.2
  | unary w p =>
    have ⟨hw,hb,hcs,hls⟩ := hf.2
    simp [factorPass,Term.Fields,Port.expr,NatExpr.field,ho,hc,hw,hb,hcs,hls]

private theorem sign_fields (off : NatExpr) (f : Factor) {B : ℕ} (hf : f.FieldBound B)
    (ho : off.field ≤ B) : (factorSign off f).Fields B := by
  cases f with
  | sign w r => exact row_fields off w id r ho hf.2
  | _ => trivial

private theorem range_fields (limit : ℕ) (off : NatExpr) (f : Factor) {M B : ℕ} (hf : f.FieldBound M)
    (hM : M ≤ B) (ho : off.field ≤ B) : (rangeTerm limit off f).Fields B := by
  cases f with
  | gadget w r => exact row_fields off w (fun x => decide (limit ≤ x)) r ho (fun x hx => (hf.2 x hx).trans hM)
  | _ => trivial

private theorem capacity_bounds (M : ℕ) : M ≤ capacity M ∧ (M+1)^2 + M ≤ capacity M ∧
    4*factorNodeBound M+19 ≤ capacity M ∧ capacity M+1 ≤ 10000*(M+2)^3 := by
  simp only [capacity, factorNodeBound]
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- Numeric fields in the ordinary sign/presence template, including temporary stack addresses. -/
theorem factorBody_field_le (aux : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ} (hf : f.FieldBound M)
    (hAux : aux ≤ (M+1)^2) (hOff : off.field ≤ M) (hCopy : copy.field ≤ M) :
    (factorBody aux f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := (f.tableBound_shift aux M).mpr hf.1
  have hp := factorPass_nodes_le a copy g ht
  have hs := factorSign_nodes_le a g ht
  apply (le_trans · (show capacity M ≤ 10000*(M+2)^3 by omega))
  change max (factorPass a copy g).guard.field (factorSign a g).sign.field ≤ _
  exact max_le (Term.guard_field_le _ (pass_fields a copy g hg hfield (hCopy.trans hM)) (by omega))
    (max_le (Term.emit_field_le _ (sign_fields a g hg hfield) (by omega)) (Nat.zero_le _))

/-- Numeric fields in the range guard contain no gadget-value numeral. -/
theorem rangeBody_field_le (limit : ℕ) (f : Factor) (off : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hOff : off.field ≤ M) :
    (rangeTerm limit off f).guard.field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,_,hn,hB⟩ := capacity_bounds M
  have h := rangeTerm_nodes_le limit off f hf.1
  exact (Term.guard_field_le _ (range_fields limit off f hf hM (hOff.trans hM)) (by omega)).trans (by omega)

private theorem step_fields (cap : ℕ) (i : NatExpr) (m : Term) {B : ℕ}
    (hc : cap ≤ B) (hi : i.field ≤ B) (hm : m.Fields B) (hn : 4*m.nodes+19 ≤ B) :
    (Prefix.stepGen 0 cap i m).field ≤ B+1 := by
  let k := NatExpr.index 0
  let j := i.weaken
  let t := m.weaken
  have hj : j.field ≤ B+1 := i.field_weaken_le.trans (by omega)
  have ht : t.Fields (B+1) := m.fields_weaken hm
  have htn : t.nodes = m.nodes := m.nodes_weaken
  have hf (x y : NatExpr) (hx : x.field ≤ B+1) (hy : y.field ≤ B+1) :
      (Prefix.flagTerm 0 cap x y).Fields (B+1) := OAI.Computability.BorderVNP.CellSparse.Prefix.flag_fields _ _ _ _ (Nat.zero_le _) (by omega) hx hy
  have hk : k.field ≤ B+1 := Nat.zero_le _
  have hnext : (.add j (.lit 1) : NatExpr).field ≤ B+1 := max_le hj (by change 1 ≤ B+1; omega)
  have hrow (prior : Term) (hp : prior.Fields (B+1)) (hpn : prior.nodes = 1) :
      (Prefix.rowTest 0 cap j k t prior).guard.field ≤ B+1 := by
    apply Term.guard_field_le
    · apply (Term.fields_equal ..).mpr
      exact ⟨hf _ _ hnext hk,⟨ht,hf _ _ hj hk⟩,ht,hp⟩
    · simp [Prefix.rowTest,Term.nodes,hpn,htn]; omega
  have h₁ := hrow (.lit false) trivial rfl
  have h₂ := hrow (Prefix.flagTerm 0 cap j (.sub k (.lit 1))) (hf _ _ hj (max_le hk (by change 1 ≤ B+1; omega))) rfl
  exact max_le (show cap+1 ≤ B+1 by omega) (max_le (Nat.zero_le _) (max_le h₁ h₂))

/-- Numeric fields in the gadget count-step template, including a fresh lexical scope. -/
theorem Gadget.stepBody_field_le (cap aux id : ℕ) (f : Factor) (idx off copy : NatExpr) {M : ℕ}
    (hf : f.FieldBound M) (hCap : cap ≤ M) (hAux : aux ≤ (M+1)^2)
    (hIdx : idx.field ≤ M) (hOff : off.field ≤ M) :
    (stepBody cap aux id f idx off copy).field ≤ 10000*(M+2)^3 := by
  obtain ⟨hM,ha,hn,hB⟩ := capacity_bounds M
  let a := NatExpr.add (.lit aux) off
  let g := f.shift aux
  have hfield : a.field ≤ capacity M := max_le (show aux ≤ capacity M by omega) (hOff.trans hM)
  have hg := shifted_fields aux f hf (show aux + M ≤ capacity M by omega)
  have ht := factorSelect_nodes_le a id g ((f.tableBound_shift aux M).mpr hf.1)
  exact (step_fields cap idx (factorSelect a id g) (hCap.trans hM) (hIdx.trans hM)
    (factorSelect_fields a id g hg le_rfl hfield) (by omega)).trans hB

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

private theorem all_nodes (ts : List Term) : (Term.all ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.all,Term.nodes] at ih ⊢; omega

private theorem all_bounded (ts : List Term) (e : List ℕ) (A : ℕ) (h : ∀ t ∈ ts, t.Bounded e A) :
    (Term.all ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun t ht => h _ (.tail _ ht))⟩

/-- Each binary digit requires nine nodes in an equality and one conjunction. -/
theorem digitChecks_nodes (off : ℕ) (bits : List ℕ) (k : NatExpr) :
    (digitChecks off bits k).nodes = 10*bits.length+1 := by
  simp [digitChecks,all_nodes,List.map_map,Function.comp_def,Term.nodes,List.map_const']
  omega

/-- The digit comparisons read exactly the reported bit addresses behind the scratch bank. -/
theorem digitChecks_bounded (off : ℕ) (bits : List ℕ) (k : NatExpr) (e : List ℕ) {A : ℕ}
    (hb : ∀ b ∈ bits, off+b ≤ A) : (digitChecks off bits k).Bounded e A := by
  apply all_bounded
  intro t ht
  obtain ⟨bi,hbi,rfl⟩ := List.mem_map.mp ht
  exact (Term.bounded_equal ..).mpr ⟨hb _ (List.fst_mem_of_mem_zipIdx hbi),trivial⟩

/-- Charge the final announced-word comparison once per possible subtotal. -/
theorem finishCount_work_le (base off cap : ℕ) (bits : List ℕ) (e : List ℕ) {A N : ℕ}
    (hN : 10*bits.length+4 ≤ N) (hb : ∀ b ∈ bits, off+b ≤ A)
    (hf : ∀ k ≤ cap, Prefix.address base cap cap k ≤ A) :
    work (finishCount base off cap bits) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if _ = _ then _ else _)).length ≤ _
  have hflag := hf k (by omega)
  split <;> apply Term.work_guard_le
  · exact ⟨hflag,digitChecks_bounded off bits _ (k::e) hb⟩
  · simp only [Term.implies,Term.nodes,Prefix.nodes_flagTerm,digitChecks_nodes]; omega
  · exact hflag
  · simp [Term.nodes]; omega

private theorem cost_mono {A N N' : ℕ} (h : N ≤ N') : guardCost A N ≤ guardCost A N' := by
  unfold guardCost; gcongr

namespace Gadget

/-- The scratch square contains every row/candidate address from zero to the final prefix. -/
theorem address_le_square {cap i k : ℕ} (hi : i ≤ cap) (hk : k ≤ cap) :
    Prefix.address 0 cap i k ≤ (cap+1)*(cap+1) := by
  calc
    _ ≤ cap*(cap+1)+cap := by unfold Prefix.address; rw [Nat.zero_add]; gcongr
    _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- All initialization, occurrence transition and final-report guards for one ID. -/
theorem checker_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    let c := D.visitCount
    let s := (c+1)*(c+1)
    work (checker D id bits) e ≤ (c+2)*((c+1)*guardCost (s+A) (nodeCap M B)) := by
  let c := D.visitCount
  let s := (c+1)*(c+1)
  let n := nodeCap M B
  have hf (i k : ℕ) (hi : i ≤ c) (hk : k ≤ c) : Prefix.address 0 c i k ≤ s+A :=
    (address_le_square hi hk).trans (Nat.le_add_right _ _)
  have h₀ := Prefix.initGen_work_le 0 c (s+A) n e (by dsimp [n,nodeCap]; omega) (fun k hk => hf 0 k (by omega) hk)
  have hs := steps_work_le D c s id e h (fun i hi k hk => hf i k hi hk)
  have hn : 4*factorNodeBound M+19 ≤ n := Nat.le_add_right _ _
  have h₁ := hs.trans (Nat.mul_le_mul_left c (Nat.mul_le_mul_left (c+1) (cost_mono hn)))
  have h₂ := finishCount_work_le 0 s c bits e (N := n) (A := s+A)
    (by dsimp [n,nodeCap]; omega) (fun b hb => Nat.add_le_add_left (hbits _ hb) _) (fun k hk => hf c k le_rfl hk)
  simp only [checker,work_seq]
  apply (Nat.add_le_add h₀ (Nat.add_le_add h₁ h₂)).trans
  change _ ≤ (c+2)*((c+1)*guardCost (s+A) n)
  rw [Nat.add_mul c 2, Nat.two_mul]
  omega

theorem row_work_le (D : Directory) (id : ℕ) (bits : List ℕ) (e : List ℕ) {M A B : ℕ}
    (h : D.BoxBounds M A) (hlen : bits.length ≤ B) (hbits : ∀ b ∈ bits, b ≤ A) :
    work (row D id bits) e ≤ rowWork D.visitCount M A B := by
  rw [row,work_localFlags]
  exact Nat.add_le_add_right (checker_work_le D id bits e h hlen hbits) _

end Gadget

/-- Sum every reported gadget ID, charging the actual static list and the maximal digit width. -/
theorem Directory.subtotalGuards_work_le (D : Directory) (e : List ℕ) {M A B : ℕ} (h : D.BoxBounds M A)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ B ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ D.reportedCounts.length*Gadget.rowWork D.visitCount M A B := by
  rw [subtotalGuards,work_sequence,List.map_map]
  apply (sum_map_le D.reportedCounts.zipIdx _ _ ?_).trans_eq (by rw [List.length_zipIdx])
  intro z hz
  obtain ⟨hl,ha⟩ := hbits z.1 (List.fst_mem_of_mem_zipIdx hz)
  exact Gadget.row_work_le D z.2 z.1 e h hl ha

/-- A fixed degree-eight work bound allowing cubic physical bank addresses. -/
theorem Directory.subtotalGuards_work_polynomial (D : Directory) (e : List ℕ) {M A : ℕ}
    (h : D.BoxBounds M A) (hc : D.visitCount ≤ M) (hr : D.reportedCounts.length ≤ M) (ha : A ≤ 4*(M+1)^3)
    (hbits : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ b ∈ bits, b ≤ A) :
    work D.subtotalGuards e ≤ 5000*(M+2)^8 := by
  apply (D.subtotalGuards_work_le e h hbits).trans
  calc
    _ ≤ M*Gadget.rowWork M M (4*(M+1)^3) M := by dsimp [Gadget.rowWork,guardCost]; gcongr
    _ ≤ _ := by
      unfold Gadget.rowWork Gadget.nodeCap guardCost factorNodeBound
      nlinarith only [Nat.zero_le M, Nat.zero_le (M^2), Nat.zero_le (M^3), Nat.zero_le (M^4),
        Nat.zero_le (M^5), Nat.zero_le (M^6), Nat.zero_le (M^7), Nat.zero_le (M^8)]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseBatchStretchScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open Filter Diagonal

/-- Every sufficiently large stretched-exponential batch meets the polynomial
replication requirement in Lemma 2.3, even at the full candidate gate size. -/
theorem eventually_replication {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ) :
    ∀ᶠ n : ℕ in atTop, (n + stretch σ n + 2)^24 ≤ stretch ρ n := by
  filter_upwards [advice_polynomial_lt_batch hσ hσρ (3^24) 24, eventually_ge_atTop 1] with n h hn
  have hnM : n + stretch σ n ≤ adviceScale σ ρ n := by unfold adviceScale; omega
  have hM : 1 ≤ adviceScale σ ρ n := by omega
  calc
    _ ≤ (3 * adviceScale σ ρ n)^24 := Nat.pow_le_pow_left (by omega) 24
    _ ≤ _ := by rw [mul_pow]; exact h.le

/-- The exact degree-three query network fits the initial `r*n^(1+Δ)` volume
budget at the chosen stretched-exponential batch size. -/
theorem eventually_parse_volume {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 3*ρ < Δ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch ρ n
      (180000000 * (n*r) * (Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤
        (r : ℝ)*(n : ℝ)^(1+Δ) := by
  have hlog := ((isLittleO_log_rpow_atTop hρ).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  filter_upwards [hlog, TeamScales.eventually_rpow_gap hΔ (180000000*343), eventually_ge_atTop 1]
    with n hlog hgap hn
  let r := stretch ρ n
  let x := (n : ℝ)^ρ
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := zero_lt_one.trans_le hn'
  have hx : 1 ≤ x := Real.one_le_rpow hn' hρ.le
  have hnr : 1 ≤ r := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ x from by simpa only [Nat.cast_one] using Real.one_le_rpow (by norm_num : 1 ≤ (2 : ℝ)) (zero_le_one.trans hx))
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hnr
  have hrp := zero_lt_one.trans_le hr'
  have hl : Real.logb 2 n ≤ x := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [x, Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnp.le ρ), mul_comm] using hlog
  have hrl : Real.logb 2 r ≤ x := (Real.logb_le_iff_le_rpow (by norm_num) hrp).mpr (Nat.floor_le (by positivity))
  have hN : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hN)
  have hcast : (2*(n : ℝ)*r) = ((2*n*r : ℕ) : ℝ) := by push_cast; rfl
  have hceil := Real.natCeil_logb_natCast 2 (2*n*r)
  simp only [Nat.cast_ofNat] at hceil
  rw [hcast, hceil, ← hcast, Real.logb_mul (by positivity) hrp.ne',
    Real.logb_mul (by norm_num) hnp.ne', Real.logb_self_eq_one (by norm_num)] at hlr
  have hb : (Nat.clog 2 (2*n*r) : ℝ)+3 ≤ 7*x := by linarith
  have hcube := pow_le_pow_left₀ (by positivity) hb 3
  have hx3 : x^3 = (n : ℝ)^(3*ρ) := by
    rw [← Real.rpow_mul_natCast hnp.le]; congr 1; ring
  have hbudget : 180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3 ≤ (n : ℝ)^Δ := calc
    _ ≤ 180000000 * (7*x)^3 := mul_le_mul_of_nonneg_left hcube (by norm_num)
    _ = (180000000*343) * (n : ℝ)^(3*ρ) := by rw [← hx3]; ring
    _ ≤ _ := hgap
  change ((180000000*(n*r)*(Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ _
  push_cast
  rw [Real.rpow_add hnp, Real.rpow_one]
  calc
    _ = ((r : ℝ)*n) * (180000000 * ((Nat.clog 2 (2*n*r) : ℝ)+3)^3) := by ring
    _ ≤ ((r : ℝ)*n) * (n : ℝ)^Δ := mul_le_mul_of_nonneg_left hbudget (by positivity)
    _ = _ := by ring

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeometryAdviceCharge
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdviceRate

open VPVNP VPVNP.BurstRAM GeometryFrameEncoding GeometryAdvice
open TeamScales TeamContraction

/-- Both compact indices used in the site prefix fit the rounded physical address width. -/
theorem indexWidths {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    1 ≤ logWidth r n ∧ Nat.clog 2 (n+1) ≤ logWidth r n ∧ Nat.clog 2 r ≤ logWidth r n := by
  have he : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  rw [he]
  have hn' := Nat.le_mul_of_pos_right (2*n) hr
  have hr' := Nat.le_mul_of_pos_left r (by omega : 0 < 2*n)
  exact ⟨Nat.clog_pos (by decide) (by omega),
    Nat.clog_mono_right _ (by omega), Nat.clog_mono_right _ hr'⟩

end GeometryAdviceRate

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

private theorem length_blocks (w n : ℕ) (bs : List Bool) : (blocks w n bs).length = n := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [blocks,ih]

/-- The physical read interval uses exactly the ceiling of the framed bit length divided by width. -/
theorem length_pack (w : ℕ) (payload : List Bool) :
    (pack w payload).length = (2*payload.length+1+w-1)/w := length_blocks ..

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalScheduledSizes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalAssignedPowerBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch ResidueBox ResidueIndex
open scoped BigOperators Classical

variable {Gadget : Type*} {teams h k r : ℕ}

/-- The real weighted use bits give the degree bound of the residue chart
for every assigned term, including unrestricted and repeated occurrences. -/
theorem Tally.assigned_degree (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) :
    t.exponents.degree ≤ batchDegree teams h r k := by
  simpa only [Tally.exponents,batchDegree,Fintype.card_fin] using exponent_degree_le t.powers

/-- The true parameter shift lies in the chart box on all coordinates. -/
theorem Tally.assigned_shift (t : Tally (Fin teams) (Fin h) Gadget (Nat.clog 2 (r*(2*k+1)+1))) (deg : ℕ) :
    Fits (radius (batchDegree teams h r k) deg) (parameterShift t.exponents) := by
  intro i
  have hl := t.assigned_degree
  cases i with
  | none =>
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ 0 ∧ 0 ≤ _
    omega
  | some i =>
    have hμ := (Finsupp.le_degree i t.exponents).trans hl
    change -(radius (batchDegree teams h r k) deg : ℤ) ≤ (t.exponents i : ℤ) ∧
      (t.exponents i : ℤ) ≤ radius (batchDegree teams h r k) deg
    unfold radius
    omega

/-- At the source schedule, the full degree, even when all grammar slots
are selected, is bounded by a fixed polynomial in the batch input length. -/
theorem assigned_degree_polynomial (teams r k s : ℕ) (hr : 1 ≤ r)
    (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1) :
    batchDegree teams (pairedTableParameters (k+1) s) r k ≤ 288*(r*(k+1)+1)^7 := by
  let M := r*(k+1)+1
  have hM : 0 < M := Nat.succ_pos _
  have hn : k+1 ≤ M := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have hsum : 2*(k+1)+s+1 ≤ 4*M := by change s ≤ M at hs; omega
  have h2 : M^2 ≤ M^5 := Nat.pow_le_pow_right hM (by decide)
  have hh : pairedTableParameters (k+1) s ≤ 72*M^5 := by
    calc
      _ ≤ (2*(k+1)+s+1)*(2*(k+1)) + (k+1)^2*(2*(k+1)+s+1)^3 :=
        pairedTableParameters_le _ _
      _ ≤ (4*M)*(2*M) + M^2*(4*M)^3 :=
        Nat.add_le_add (Nat.mul_le_mul hsum (Nat.mul_le_mul_left 2 hn))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hsum _))
      _ = 8*M^2+64*M^5 := by ring
      _ ≤ _ := by omega
  have hinput : r*(2*k+1)+1 ≤ 2*M := by
    dsimp [M]
    nlinarith
  have hw : 2^Nat.clog 2 (r*(2*k+1)+1)-1 ≤ 4*M := by
    have hp : 2^Nat.clog 2 (r*(2*k+1)+1) < 2*(r*(2*k+1)+1) :=
      TeamSorting.padding_lt_twice (Nat.succ_pos _)
    omega
  calc
    _ ≤ (M*(72*M^5))*(4*M) := Nat.mul_le_mul (Nat.mul_le_mul ht hh) hw
    _ = _ := by ring

/-- Each numbered parameter word in the live residue call therefore fits
the same physical word capacity used by the genuine RAM and tally header. -/
theorem Tally.assigned_power_lt {s tally : ℕ}
    (t : Tally (Fin teams) (Fin (pairedTableParameters (k+1) s)) Gadget (Nat.clog 2 (r*(2*k+1)+1)))
    (hr : 1 ≤ r) (ht : teams ≤ r*(k+1)+1) (hs : s ≤ r*(k+1)+1)
    (room : 288*(r*(k+1)+1)^7 < 2^tally) (i : Fin (pairedTableParameters (k+1) s)) :
    t.exponents i < 2^tally :=
  (Finsupp.le_degree i t.exponents).trans_lt
    (t.assigned_degree.trans_lt ((assigned_degree_polynomial teams r k s hr ht hs).trans_lt room))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Arbitrarily long sequences of individually fitting records require the same
lexical-control bound. -/
theorem sequence_fitsDepth (l : List Stmt) {d h : ℕ} (hl : ∀ x ∈ l, x.FitsDepth d h) :
    (sequence l).FitsDepth d h := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨hl _ List.mem_cons_self, ih (fun i hi => hl _ (.tail _ hi))⟩

/-- Compiling a local Boolean expression adds no loop or conditional nesting. -/
theorem Term.emit_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h temp : ℕ) :
    (a.emit temp).FitsDepth d h := by
  induction a generalizing temp with
  | lit _ => trivial
  | wire v => simpa only [emit,Stmt.FitsDepth,FitsAddr,depth,zero_max] using ha
  | paramBit _ _ => exact ha
  | not a ih => exact ⟨ih ha temp,trivial,trivial⟩
  | and a b iha ihb | or a b iha ihb =>
    obtain ⟨h₁,h₂⟩ := ha
    simp only [emit,sequence,List.foldr_cons,List.foldr_nil,Stmt.FitsDepth,flip]
    simp [iha h₁, ihb h₂]

/-- Emitting a Boolean guard preserves its address bound and uses no lexical branching. -/
theorem Term.guard_fitsDepth (a : Term) {d : ℕ} (ha : a.FitsAddr d) (h : ℕ) :
    a.guard.FitsDepth d h := ⟨a.emit_fitsDepth ha h 0,trivial⟩

/-- A static list of matches is compiled at the same bounded address depth. -/
theorem Term.any_fitsAddr (l : List Term) (d : ℕ) (h : ∀ a ∈ l, a.FitsAddr d) : (Term.any l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h _ List.mem_cons_self,ih (fun x hx => h _ (.tail _ hx))⟩

namespace Prefix

/-- Prefix initialization uses one loop and one index comparison. -/
theorem initGen_fitsDepth (base cap d h : ℕ) (hd : 5 ≤ d) (hh : 2 ≤ h) : (initGen base cap).FitsDepth d h := by
  dsimp only [initGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [flagTerm,Term.FitsAddr,depth] <;> omega

/-- The per-row generator adds only a constant to the caller's symbolic address
depth, even when the row index comes from an enclosing box-copy loop. -/
theorem stepGen_fitsDepth (base cap : ℕ) (i : NatExpr) (m : Term) {d h : ℕ}
    (hi : depth i + 5 ≤ d) (hm : m.FitsAddr d) (hh : 2 ≤ h) : (stepGen base cap i m).FitsDepth d h := by
  dsimp only [stepGen, Stmt.FitsDepth]
  refine ⟨by omega,by simp [depth],by omega,by simp [depth]; omega,?_,?_⟩ <;>
    apply Term.guard_fitsDepth <;> simp [rowTest,Term.FitsAddr,flagTerm,depth,hm] <;> omega

/-- Three levels of lexical control suffice for a complete prefix table. -/
theorem generator_fitsDepth (base copies cap : ℕ) (m : NatExpr → Term) {d h : ℕ}
    (hd : 5 ≤ d) (hm : (m (.index 0)).FitsAddr d) (hh : 3 ≤ h) :
    (generator base copies cap m).FitsDepth d h :=
  ⟨initGen_fitsDepth _ _ _ _ hd (by omega),by omega,by simp [depth],
    stepGen_fitsDepth _ _ _ _ (by simpa [depth] using hd) hm (by omega)⟩

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open CellMacro.Address (depth)

private theorem wordIs_fitsAddr («as» : List NatExpr) (j d : ℕ) (h : ∀ a ∈ «as», depth a+1 ≤ d) :
    (wordIs «as» j).FitsAddr d := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    refine ⟨(Term.equal_fitsAddr ..).mpr ⟨h _ List.mem_cons_self,trivial⟩,
      ih _ (fun a ha => h _ (.tail _ ha))⟩

/-- A match uses the fixed-depth port formula with one stack-offset adjustment. -/
theorem selectTerm_fitsAddr (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) {d : ℕ}
    (hd : depth i+5 ≤ d) : (selectTerm off p w t i).FitsAddr d := by
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,Port.expr,depth]; omega

private theorem rangeGen_fitsDepth (off copies : ℕ) (s : Port) (w t : ℕ) :
    (rangeGen off copies s w t).FitsDepth 8 3 := by
  refine ⟨by decide,by simp [depth],Term.guard_fitsDepth _ (Term.any_fitsAddr _ _ ?_) _⟩
  intro f hf
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
  exact selectTerm_fitsAddr _ _ _ _ _ (by decide)

private theorem termGen_fitsDepth (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).FitsDepth 8 3 := by
  constructor
  · exact generator_fitsDepth _ _ _ _ (by decide) (selectTerm_fitsAddr _ _ _ _ _ (by decide)) (by decide)
  · apply Term.guard_fitsDepth
    split <;> simp [Term.FitsAddr,flagTerm,depth]

private theorem routeGen_fitsDepth (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).FitsDepth 8 3 := by
  refine ⟨Term.guard_fitsDepth (.lit _) trivial _,by decide,by simp [depth],by decide,by simp [depth],by decide,by simp [depth],?_⟩
  apply Term.guard_fitsDepth
  simp only [laneTest,Term.implies,Term.FitsAddr,Term.equal_fitsAddr]
  refine ⟨⟨selectTerm_fitsAddr _ _ _ _ _ (by decide),?_⟩,?_,?_⟩ <;>
    simp [flagTerm,Term.FitsAddr,depth,portExpr,Port.expr]

/-- Three lexical branch/loop levels and eight arithmetic levels suffice for every
profile, regardless of the histogram, route count, repeated copies and wire offsets. -/
theorem profileGen_fitsDepth (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) : (profileGen base off copies s w hist routes).FitsDepth 8 3 := by
  refine ⟨rangeGen_fitsDepth .., sequence_fitsDepth _ ?_, sequence_fitsDepth _ ?_⟩
  · intro x hx; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact termGen_fitsDepth ..
  · intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact routeGen_fitsDepth ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- The two scratch-management loops require just one control level;
neither wraps the profile checker in another loop. -/
theorem localFlags_fitsDepth {d h : ℕ} (len : ℕ) (s : Stmt) (hs : s.FitsDepth d h) (hh : 0 < h) :
    (localFlags len s).FitsDepth d h := by
  simpa only [localFlags, Stmt.FitsDepth, depth, Nat.zero_le, true_and, and_true, hh] using hs

/-- A single record has uniform depth for the fixed cell decoder. -/
theorem recordGuard_fitsDepth (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).FitsDepth 8 3 := by
  cases r with
  | zero c l p =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.FitsAddr, Port.expr, depth]
  | equal c l p q =>
    refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _⟩
    simp [Term.equal_fitsAddr, Term.FitsAddr, Port.expr, depth]
  | profile c p w hist routes =>
    exact localFlags_fitsDepth _ _ (Profile.profileGen_fitsDepth ..) (by decide)
  | box id base copies stride => exact Term.guard_fitsDepth (.lit _) trivial _

/-- Sequential composition of arbitrarily many public records preserves the
fixed decoder depths, including each profile's flag initialization and disposal. -/
theorem Directory.recordGuards_fitsDepth (D : Directory) :
    D.recordGuards.FitsDepth 8 3 := by
  apply sequence_fitsDepth
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_fitsDepth D.boxes r

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)
open OAI.Computability.BorderVNP.CellSparse.Profile (wordIs_fitsAddr)

private theorem rowTest_fitsAddr {α : Type} (off : NatExpr) (w : List ℕ) (p : α → Bool)
    (rows : List α) {d : ℕ} (hd : depth off + 2 ≤ d) :
    (rowTest (tableWires off w) p rows).FitsAddr d := by
  apply Term.any_fitsAddr
  intro t ht
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_fitsAddr
  intro a ha
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  simp [depth]; omega

/-- All reads of a factor's presence test have bounded arithmetic depth. -/
theorem factorPass_fitsAddr (off copy : NatExpr) (f : Factor) {d : ℕ}
    (ho : depth off + 2 ≤ d) (hc : depth copy + 4 ≤ d) : (factorPass off copy f).FitsAddr d := by
  cases f with
  | truth w r => exact rowTest_fitsAddr off w id r ho
  | sign w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | gadget w r => exact rowTest_fitsAddr off w (fun _ => true) r ho
  | unary i p =>
    rw [factorPass, Term.equal_fitsAddr]
    simp [Term.FitsAddr, Port.expr, depth]; omega

/-- The sign test has the same wire addressing as the presence test. -/
theorem factorSign_fitsAddr (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSign off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

/-- Testing a gadget position requires only two additional address-expression levels. -/
theorem factorSelect_fitsAddr (off : NatExpr) (id : ℕ) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (factorSelect off id f).FitsAddr d := by
  cases f with
  | gadget w r => exact rowTest_fitsAddr off w (fun a => decide (a = id)) r ho
  | _ => trivial

/-- The range check uses the same address depth as the identifier test. -/
theorem rangeTerm_fitsAddr (limit : ℕ) (off : NatExpr) (f : Factor) {d : ℕ} (ho : depth off + 2 ≤ d) :
    (rangeTerm limit off f).FitsAddr d := by
  cases f <;> first | exact rowTest_fitsAddr _ _ _ _ ho | trivial

private theorem fragment_depth (b : BoxBlock) (start : ℕ) (body : FactorBody) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (b.fragment start body).FitsDepth d h := by
  refine ⟨hh, Nat.zero_le _, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨fj, _, rfl⟩ := List.mem_map.mp hs
  exact hb _ _ _ _ (by simp [depth]) (by simp [depth]) rfl

/-- A public box descriptor adds one loop, its generated offset has depth two, and its
global row index has depth three. Sequences of such blocks require no additional levels. -/
theorem sweep_fitsDepth (body : FactorBody) (blocks : List BoxBlock) (start : ℕ) {d h : ℕ}
    (hh : 0 < h)
    (hb : ∀ f j off i, depth j ≤ 3 → depth off ≤ 2 → depth i = 0 →
      (body f j off i).FitsDepth d (h-1)) : (sweep body blocks start).FitsDepth d h := by
  induction blocks generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨fragment_depth b start body hh hb, ih _⟩

/-- The full signed factor sweep fits the fixed generator. -/
theorem factorSweep_fitsDepth (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : depth a + 2 ≤ 8 := by simp [a, depth]; omega
  exact ⟨Term.guard_fitsDepth _ (factorPass_fitsAddr a i (f.shift aux) ha (by omega)) _,
    Term.emit_fitsDepth _ (factorSign_fitsAddr a (f.shift aux) ha) _ _, trivial⟩

/-- A private range guard consumes just the box loop, independently of table dimensions. -/
theorem Directory.rangeGuard_fitsDepth (D : Directory) : D.rangeGuard.FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f _ off _ _ hoff _
  exact Term.guard_fitsDepth _ (rangeTerm_fitsAddr _ off f (by omega)) _

/-- Box-copy traversal plus the count-row loop and comparison fit the decoder's three levels. -/
theorem Gadget.steps_fitsDepth (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).FitsDepth 8 3 := by
  apply sweep_fitsDepth _ _ _ (by decide)
  intro f j off i hj hoff _
  apply Prefix.stepGen_fitsDepth _ _ _ _ (by omega) _ (by decide)
  apply factorSelect_fitsAddr
  simp [depth]
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage CellSparse

/-- The equality expression adds two layers to the larger syntax depth. -/
theorem depth_difference (a b : NatExpr) :
    Address.depth (difference a b) = max (Address.depth a) (Address.depth b) + 2 := by
  simp [difference, Address.depth, max_comm]

namespace Branch

end Branch
end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAEvalClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Filter TeamScales

/-- Once the public record and local bit counts of an evaluator have been
bounded at their respective scales, its measured core and both kinds of work
fit the actual rounded tick limit, uniformly over the stretched-exponential
range of processors. -/
theorem eventually_eval_clock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*(a:ℝ)<1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ᶠ n : ℕ in atTop, ∀ r R N core publicSteps localSteps : ℕ, 1 ≤ r → 1 ≤ R →
        (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
        core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) →
        (N:ℝ) ≤ A*publicWork a α r n R →
        (publicSteps:ℝ) ≤ B*publicWork a α r n R →
        (localSteps:ℝ) ≤ B*localWork a D α ξ r n R →
        core+publicSteps+localSteps ≤ ticks ξ r n := by
  obtain ⟨ω,hω,rate⟩ := Routing.eventually_team_ticks a D ha hα small hξ hξ'
  refine ⟨ω,hω,?_⟩
  intro A B hA hB
  let C := 2048*(11+A)+2*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [rate C hC,eventually_ge_atTop 1] with n bound hn
  intro r R N core pubN locN hr hR batch teams hcore hrows hp hl
  let X : ℝ := exterior ξ r n
  let z : ℝ := Routing.labelCount a α n
  let g : ℝ := (z+R)^10
  let b : ℝ := r*(n:ℝ)^(19/20:ℝ)
  let p : ℝ := (logWidth r n:ℝ)^D
  let E : ℝ := b+(X+g)*p
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have zpos : 0 ≤ z := by dsimp [z]; positivity
  have Xpos : 0 ≤ X := by dsimp [X]; positivity
  have gpos : 0 ≤ g := by dsimp [g]; positivity
  have bR : (r:ℝ) ≤ b := by
    exact (mul_one (r:ℝ)) ▸ mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0 ≤ (19/20:ℝ))) (by positivity)
  have ppos : 1 ≤ p := by
    apply one_le_pow₀
    exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1
  have gX : X+g ≤ (X+g)*p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ppos (show 0 ≤ X+g by positivity)
  have bpos := rpos.trans bR
  have rb : (r:ℝ) ≤ E := by dsimp [E]; linarith
  have one : 1 ≤ E := rpos.trans rb
  have xb : X ≤ E := by dsimp [E]; linarith
  have gb : g ≤ E := by dsimp [E]; linarith
  have cubes : ((R:ℝ)+1)^3 ≤ 8*g := by
    have c : (R:ℝ)+1 ≤ 2*(z+R) := by linarith
    have a := pow_le_pow_left₀ (by positivity) c 3
    have hi := pow_le_pow_right₀ (show 1 ≤ z+(R:ℝ) by linarith) (show 3 ≤ 10 by decide)
    dsimp [g]
    nlinarith only [a,hi]
  have publicLe : publicWork a α r n R ≤ E := by change b+g ≤ b+(X+g)*p; linarith
  have localLe : localWork a D α ξ r n R ≤ E := by change (X+g)*p ≤ b+(X+g)*p; linarith
  have nr := hrows.trans (mul_le_mul_of_nonneg_left publicLe hA)
  have pp := hp.trans (mul_le_mul_of_nonneg_left publicLe hB)
  have ll := hl.trans (mul_le_mul_of_nonneg_left localLe hB)
  have hc : (core:ℝ) ≤ 2048*(X+((R:ℝ)+1)^3+N+r+1) := by dsimp [X]; exact_mod_cast hcore
  have finish := bound r R hr batch teams
  change C*E < (r:ℝ)*(n:ℝ)^(1-ξ/2) at finish
  apply Nat.le_floor
  push_cast
  apply le_trans _ finish.le
  dsimp only [C]
  linarith only [hc,xb,cubes,gb,nr,rb,one,pp,ll]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuardsSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes needed to add two scoped scratch-management loops. -/
theorem mass_localFlags (len : ℕ) (s : Stmt) : (localFlags len s).mass = 12 + s.mass := by
  simp [localFlags, Stmt.mass, NatExpr.mass]; omega

/-- A record's generator uses only the bounded static template above. -/
theorem recordGuard_mass_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).mass ≤ r.guardMassBound := by
  cases r with
  | zero c l p =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).not
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 11 := rfl
    omega
  | equal c l p q =>
    let t := (Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))
    have h := t.guard_mass_le
    change 2+(2+t.guard.mass) ≤ 1024
    have ht : t.mass = 45 := rfl
    omega
  | profile c p w hist routes =>
    rw [recordGuard, profileRow, mass_localFlags]
    exact Nat.add_le_add_left (Profile.profileGen_mass_le ..) _
  | box id base copies stride =>
    change 3 ≤ 1024
    decide

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryRecords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The numeric iteration counts do not multiply the syntax of a wiring row. -/
theorem Directory.recordGuards_mass_le (D : Directory) : D.recordGuards.mass ≤ D.recordMass := by
  rw [recordGuards, mass_sequence, List.length_map, List.map_map]
  have h (rs : List Record) :
      (rs.map (Stmt.mass ∘ recordGuard D.boxes)).sum ≤ (rs.map Record.guardMassBound).sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih => exact Nat.add_le_add (recordGuard_mass_le D.boxes r) ih
  exact Nat.add_le_add_right (Nat.add_le_add_left (h _) _) _

/-- Scoping temporary guesses adds only the count of allocated flags to the numeric fields. -/
theorem field_localFlags (len : ℕ) (s : Stmt) :
    (localFlags len s).field = max len s.field := by
  simp [localFlags, Stmt.field, NatExpr.field, max_comm]

private theorem portFields {M B : ℕ} {p : Port} (hp : Profile.PortBound M p)
    (hM : M ≤ B) (hB : 1 ≤ B) : (p.expr (.index 1) (.index 0)).field ≤ B := by
  rcases hp with ⟨hb,hc,hl⟩
  simp only [Port.expr, NatExpr.field, max_le_iff]
  omega

/-- The largest wiring literal comes either from a bounded public port or from the
locally allocated prefix rectangle for a histogram. -/
theorem recordGuard_field_le (boxes : List (List Factor)) (r : Record) {M : ℕ}
    (hr : r.GuardBound M) : (recordGuard boxes r).field ≤ 100*(M+2)^3+1 := by
  let B := 100*(M+2)^3+1
  have hB : M+10 ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  change _ ≤ B
  cases r with
  | zero c l p =>
    obtain ⟨hc,hl,hp⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · exact portFields hp (by omega) (by omega)
    · change 2 ≤ B; omega
  | equal c l p q =>
    obtain ⟨hc,hl,hp,hq⟩ := hr
    apply max_le (hc.trans (by omega)) (max_le (hl.trans (by omega)) (Term.guard_field_le _ ?_ ?_))
    · rw [Term.fields_equal]
      exact ⟨portFields hp (by omega) (by omega), portFields hq (by omega) (by omega)⟩
    · change 9 ≤ B; omega
  | box id base c stride => exact Nat.zero_le _
  | profile c p w hist routes =>
    obtain ⟨hc,hw,hh,_,hs,hr⟩ := hr
    have hn : Profile.auxSize c hist.length ≤ (M+1)^3 := by
      change hist.length*((c+1)*(c+1)) ≤ _
      calc
        _ ≤ (M+1)*((M+1)*(M+1)) := by gcongr; omega
        _ = _ := by ring
    rw [recordGuard,profileRow,field_localFlags]
    apply max_le (hn.trans ?_) (Profile.profileGen_field_le (Nat.zero_le _) hn hc hw hh hs hr)
    nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]

/-- All wiring rows obey a common cubic literal bound. -/
theorem Directory.recordGuards_field_le (D : Directory) {M : ℕ} (h : ∀ r ∈ D.records, r.GuardBound M) :
    D.recordGuards.field ≤ 100*(M+2)^3+1 := by
  apply field_sequence_le
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact recordGuard_field_le _ _ (h _ hr)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRowsCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

namespace Gadget

/-- The one-hot rectangle and its copy loops remain symbolic; a subtotal row has one
static box scan plus a linear number of nodes in the binary output width. -/
theorem row_mass_le (D : Directory) (id : ℕ) (bits : List ℕ) {S : ℕ}
    (h : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    (row D id bits).mass ≤ S + 999*(bits.length+1) := by
  rw [row,mass_localFlags]
  have hi := Prefix.initGen_mass_le 0 D.visitCount
  have hf := finishCount_mass_le 0 ((D.visitCount+1)^2) D.visitCount bits
  simp only [checker,Stmt.mass,← pow_two]
  omega

private theorem init_field {cap B : ℕ} (hc : cap+1 ≤ B) (hB : 2 ≤ B) :
    (Prefix.initGen 0 cap).field ≤ B := by
  let t := Prefix.flagTerm 0 cap (.lit 0) (.index 0)
  have h : t.Fields B := by simp [t,Prefix.flagTerm,Term.Fields,NatExpr.field,hc]
  change max (cap+1) (max (max 0 0) (max t.guard.field t.not.guard.field)) ≤ B
  apply max_le hc (max_le (by simp) ?_)
  exact max_le (Term.guard_field_le _ h (by change 1 ≤ B; omega)) (Term.guard_field_le _ h hB)

/-- Field widths for a single subtotal scan, including the quadratic flag offset. -/
theorem row_field_le (D : Directory) (id : ℕ) (bits : List ℕ) {M : ℕ}
    (hc : D.visitCount ≤ M) (hb : bits.length ≤ M) (ha : ∀ a ∈ bits, a ≤ M)
    (hscan : (sweep (stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤ 10000*(M+2)^3) :
    (row D id bits).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hdim : 16*M+20+(M+1)^2 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have haux : (D.visitCount+1)^2 ≤ (M+1)^2 := by gcongr
  rw [row,field_localFlags]
  simp only [checker,Stmt.field,← pow_two]
  apply max_le (haux.trans (by omega)) (max_le (init_field (by omega) (by omega)) (max_le hscan ?_))
  exact finishCount_field_le 0 _ _ _ (Nat.zero_le _) (by omega) (fun a h => by have := ha a h; omega) (by omega)

end Gadget

private theorem sum_zip_le {α : Type} (xs : List α) (f : α × ℕ → ℕ) (w : α → ℕ)
    (S : ℕ) (h : ∀ z ∈ xs.zipIdx, f z ≤ S + 999*(w z.1+1)) :
    (xs.zipIdx.map f).sum ≤ xs.length*S + 999*((xs.map w).sum + xs.length) := by
  have hh (ys : List (α × ℕ)) (hf : ∀ z ∈ ys, f z ≤ S+999*(w z.1+1)) :
      (ys.map f).sum ≤ ys.length*S + 999*((ys.map (w ∘ Prod.fst)).sum + ys.length) := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have h₁ := hf y List.mem_cons_self
      have h₂ := ih (fun z hz => hf z (.tail _ hz))
      simp only [List.map_cons,List.sum_cons,Function.comp_apply,List.length_cons]
      rw [Nat.succ_mul ys.length S]
      omega
  have eq : xs.zipIdx.map (w ∘ Prod.fst) = xs.map w := by rw [← List.map_map,List.zipIdx_map_fst]
  simpa only [List.length_zipIdx,eq] using hh _ h

/-- Each ID incurs one static scan; the final comparisons also account for the
sum of the named report widths, without padding them to the maximum width. -/
theorem Directory.subtotalGuards_mass_le (D : Directory) (S : ℕ)
    (h : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).mass ≤ S) :
    D.subtotalGuards.mass ≤ D.reportedCounts.length*S + 1000*(D.reportWidth + D.reportedCounts.length+1) := by
  rw [subtotalGuards,mass_sequence,List.length_map,List.length_zipIdx,List.map_map]
  have bound := sum_zip_le D.reportedCounts (fun z => (Gadget.row D z.2 z.1).mass) List.length S
    (fun z _ => Gadget.row_mass_le D z.2 z.1 (h z.2))
  change _ ≤ _ + 1000*((D.reportedCounts.map List.length).sum + D.reportedCounts.length+1)
  exact (Nat.add_le_add_right (Nat.add_le_add_left bound _) _).trans (by omega)

/-- All report rows use the same numeric scale as their one-copy factor scans. -/
theorem Directory.subtotalGuards_field_le (D : Directory) {M : ℕ} (hc : D.visitCount ≤ M)
    (hb : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M)
    (hscan : ∀ id, (sweep (Gadget.stepBody D.visitCount ((D.visitCount+1)^2) id) D.blocks 0).field ≤
      10000*(M+2)^3) : D.subtotalGuards.field ≤ 10000*(M+2)^3 := by
  apply field_sequence_le
  intro t ht
  obtain ⟨⟨bits,id⟩,hi,rfl⟩ := List.mem_map.mp ht
  obtain ⟨hl,ha⟩ := hb bits (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  exact Gadget.row_field_le _ _ _ hc hl ha (hscan id)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales RoutingISA

/-- A nonempty word width uses at most one physical word per framed input bit. -/
theorem packed_words_le_framed {w : ℕ} (hw : 0 < w) (payload : List Bool) :
    (CompactFrame.pack w payload).length ≤ 2*payload.length+1 := by
  rw [CompactFrame.length_pack, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hw]
  let l := 2*payload.length+1
  change l+w-1 < l.succ*w
  have := Nat.mul_le_mul_left l (show 1 ≤ w from hw)
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

private theorem logWidth_pos {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) : 1 ≤ logWidth r n := by
  have h : 2 ≤ 2*(n:ℝ)*r := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith
  have : (1:ℝ) ≤ Real.logb 2 (2*(n:ℝ)*r) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) (by linarith)).mpr h
  have hceil : (1:ℝ) ≤ logWidth r n := this.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private theorem compact_scale {M E n : ℕ} (hn : 1 ≤ n) (hM : M ≤ width n (1/5))
    (hE : E ≤ width n (1/4)) :
    ((M:ℝ)+1)^2+E+1 ≤ 6*(n:ℝ)^(2/5:ℝ) ∧
      ((M:ℝ)+E+1)^96 ≤ 3^96*(n:ℝ)^(24:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hm : (M:ℝ) ≤ (n:ℝ)^(1/5:ℝ) :=
    (Nat.cast_le.mpr hM).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have he : (E:ℝ) ≤ (n:ℝ)^(1/4:ℝ) :=
    (Nat.cast_le.mpr hE).trans (Nat.floor_le (Real.rpow_nonneg hnpos.le _))
  have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/5)
  have h25 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/5:ℝ) ≤ 1/4)
  have h40 := Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/4:ℝ) ≤ 2/5)
  constructor
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+1)
      (show (M:ℝ)+1 ≤ 2*(n:ℝ)^(1/5:ℝ) by linarith) 2
    rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/5:ℝ)) 2, ← Real.rpow_mul hnpos.le] at h
    norm_num at h
    linarith
  · have h := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ M+E+1)
      (show (M:ℝ)+E+1 ≤ 3*(n:ℝ)^(1/4:ℝ) by linarith) 96
    rwa [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/4:ℝ)) 96, ← Real.rpow_mul hnpos.le,
      show (1/4:ℝ)*(96:ℕ) = 24 by norm_num] at h

/-- One batch exponent works for every fixed coefficient. The work input includes generation,
the final reversal of the bytecode, and the interpreter. The conclusion accounts for the
framed word decoder and the factor of two for native tape steps as well. -/
theorem eventually_private_budget (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ,
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) →
      0 < w → w ≤ n → ∀ (payload : List Bool) (work : ℕ),
      payload.length ≤ A*((M+1)^2+E+1)*(logWidth r n+1)^D →
      work ≤ A*(M+E+1)^96*(logWidth r n+1)^D →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w)+work) ≤ n^25 := by
  obtain ⟨ω,hω,hp⟩ := exists_polylog_budget D (by norm_num : (0:ℝ) < 1/100)
  refine ⟨ω,hω,fun A => ?_⟩
  let c : ℝ := A*2^D
  have hs := eventually_rpow_gap (by norm_num : (2/5:ℝ)+1/100 < 1/2) (12*c+1)
  have ht := eventually_rpow_gap (by norm_num : (24:ℝ)+1/100 < 25) (6+2*c*3^96)
  filter_upwards [hp,hs,ht,eventually_ge_atTop 1] with n hp hs ht hn
  intro r M E w hr hrω hM hE hw hwn payload work hpayload hwork
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hl : (1:ℝ) ≤ logWidth r n := by exact_mod_cast logWidth_pos hn hr
  have hlog : ((logWidth r n:ℝ)+1)^D ≤ 2^D*(n:ℝ)^(1/100:ℝ) := by
    calc _ ≤ (2*(logWidth r n:ℝ))^D := pow_le_pow_left₀ (by positivity) (by linarith) _
         _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hp r hr hrω) (by positivity)
  obtain ⟨hcompact,hrun⟩ := compact_scale hn hM hE
  have hpl : (payload.length:ℝ) ≤ (A:ℝ)*(((M:ℝ)+1)^2+E+1)*((logWidth r n:ℝ)+1)^D := by
    exact_mod_cast hpayload
  have hc : (payload.length:ℝ) ≤ 6*c*(n:ℝ)^((2/5:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(6*(n:ℝ)^(2/5:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hpl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwds : (CompactFrame.pack w payload).length ≤ width n (1/2) := by
    apply (packed_words_le_framed hw payload).trans (Nat.le_floor ?_)
    push_cast
    have h1 := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 2/5+1/100)
    linarith only [hc,hs,h1]
  refine ⟨hwds,?_⟩
  have hwds' : (CompactFrame.pack w payload).length ≤ n := by
    apply hwds.trans
    have := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (1/2:ℝ) ≤ 1))
    simpa only [width, Real.rpow_one, Nat.floor_natCast] using this
  have hwl : (work:ℝ) ≤ (A:ℝ)*((M:ℝ)+E+1)^96*((logWidth r n:ℝ)+1)^D := by exact_mod_cast hwork
  have hc' : (work:ℝ) ≤ c*3^96*(n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (A:ℝ)*(3^96*(n:ℝ)^(24:ℝ))*(2^D*(n:ℝ)^(1/100:ℝ)) := hwl.trans (by gcongr)
         _ = _ := by rw [Real.rpow_add hnpos]; dsimp [c]; ring
  have hwords : ((CompactFrame.pack w payload).length:ℝ)*w ≤ (n:ℝ)^((24:ℝ)+1/100) := by
    calc _ ≤ (n:ℝ)^2 := by rw [pow_two]; exact mul_le_mul (Nat.cast_le.mpr hwds')
                                                (Nat.cast_le.mpr hwn) (by positivity) (by positivity)
         _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [show (25:ℝ) = (25:ℕ) by norm_num, Real.rpow_natCast] at ht
  exact_mod_cast (show (2:ℝ)*(3*(((CompactFrame.pack w payload).length:ℝ)*w)+work) ≤ (n:ℝ)^25 by
    linarith only [ht,hwords,hc'])

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

private theorem allFits (l : List Term) (d : ℕ) (h : ∀ t ∈ l, t.FitsAddr d) :
    (Term.all l).FitsAddr d := by
  induction l with
  | nil => trivial
  | cons t ts ih => exact ⟨h t List.mem_cons_self, ih (fun u hu => h u (.tail _ hu))⟩

/-- Comparing the announced binary subtotal to the selected final count
uses a loop followed by one bounded conditional. -/
theorem finishCount_fitsDepth (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).FitsDepth 8 3 := by
  have hflag : (Prefix.flagTerm base cap (.lit cap) (.index 0)).FitsAddr 8 := by
    simp [Prefix.flagTerm, Term.FitsAddr, depth]
  have hbits : (digitChecks off bits (.index 0)).FitsAddr 8 := by
    apply allFits
    intro t ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.equal_fitsAddr, Term.FitsAddr, depth]
  refine ⟨by decide, by simp [depth], by decide, by simp [depth], Term.guard_fitsDepth _ ?_ _,
    Term.guard_fitsDepth (Term.not _) hflag _⟩
  exact ⟨hflag,hbits⟩

/-- Each subtotal row uses the same finite-depth decoder as the original
signed and Boolean factor scans, independently of its copy count. -/
theorem Gadget.row_fitsDepth (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).FitsDepth 8 3 := by
  apply localFlags_fitsDepth _ _ _ (by decide)
  exact ⟨Prefix.initGen_fitsDepth 0 D.visitCount 8 3 (by decide) (by decide),
    Gadget.steps_fitsDepth D _ _ id, finishCount_fitsDepth 0 _ _ bits⟩

/-- Full program depth bound, covering physical wire guesses, public records,
the signed factor sweep, range tests, and every announced gadget subtotal. -/
theorem Directory.program_fitsDepth (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).FitsDepth 8 3 := by
  refine ⟨⟨by decide, by simp [depth], trivial⟩, D.recordGuards_fitsDepth,
    factorSweep_fitsDepth D 0, D.rangeGuard_fitsDepth, sequence_fitsDepth _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_fitsDepth D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellAddressLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Sequencing arbitrarily many commands with bounded lexical indices preserves the bound. -/
theorem sequence_lexical_le (xs : List Stmt) {k : ℕ} (h : ∀ s ∈ xs, s.lexical ≤ k) :
    (sequence xs).lexical ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons s xs ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

end CellSparse

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

private theorem header_length (e : NatExpr) :
    (Coding.code (OAI.Computability.BorderVNP.CellMacro.Address.fields e)).length ≤ 10 + 2*e.field.size + e.lexical := by
  have hb (b : Bool) : (Coding.code b).length = 1 := rfl
  cases e <;> simp [OAI.Computability.BorderVNP.CellMacro.Address.fields, NatExpr.field, NatExpr.lexical, hb, ← Nat.size_eq_bits_len] <;> omega

private theorem bounds_children (e : NatExpr) :
    ((OAI.Computability.BorderVNP.CellMacro.Address.children e).1.field ≤ e.field ∧ (OAI.Computability.BorderVNP.CellMacro.Address.children e).1.lexical ≤ e.lexical) ∧
    ((OAI.Computability.BorderVNP.CellMacro.Address.children e).2.field ≤ e.field ∧ (OAI.Computability.BorderVNP.CellMacro.Address.children e).2.lexical ≤ e.lexical) := by
  cases e <;> simp [OAI.Computability.BorderVNP.CellMacro.Address.children, NatExpr.field, NatExpr.lexical]

private theorem pack_length_rec (d : ℕ) (e : NatExpr) (M J : ℕ) (he : e.field ≤ M) (hj : e.lexical ≤ J) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+M.size+J) := by
  have hu := (header_length e).trans (show 10+2*e.field.size+e.lexical ≤ 10+2*M.size+J by
    have := Nat.size_le_size he; omega)
  induction d generalizing e with
  | zero => change (Coding.code (OAI.Computability.BorderVNP.CellMacro.Address.fields e)).length ≤ 64*(1+M.size+J); omega
  | succ d ih =>
    obtain ⟨⟨fl,jl⟩,fr,jr⟩ := bounds_children e
    have hl := ih (OAI.Computability.BorderVNP.CellMacro.Address.children e).1 (fl.trans he) (jl.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fl.trans he); omega))
    have hr := ih (OAI.Computability.BorderVNP.CellMacro.Address.children e).2 (fr.trans he) (jr.trans hj) ((header_length _).trans (by
      have := Nat.size_le_size (fr.trans he); omega))
    change (Coding.code (OAI.Computability.BorderVNP.CellMacro.Address.fields e, pack d (OAI.Computability.BorderVNP.CellMacro.Address.children e).1, pack d (OAI.Computability.BorderVNP.CellMacro.Address.children e).2)).length ≤ _
    simp only [prod_code_length] at hu
    simp only [prod_code_length, pow_succ (64 : ℕ) (d+1)]
    have hp : 1 ≤ 64^(d+1) := Nat.one_le_pow _ _ (by decide)
    have hbase := Nat.mul_le_mul_right (1+M.size+J) hp
    rw [Nat.one_mul] at hbase
    rw [Nat.mul_right_comm (64^(d+1)) 64 (1+M.size+J)]
    omega

/-- Fixed-depth encoding size is linear in the binary literal width and numerical
lexical index. Both children, including the zero padding at leaves, are accounted for. -/
theorem pack_length (d : ℕ) (e : NatExpr) :
    (Coding.code (pack d e)).length ≤ 64^(d+1)*(1+e.field.size+e.lexical) :=
  pack_length_rec d e _ _ le_rfl le_rfl

end CellMacro.Address

namespace CellMacro.Generator

open CellSparse

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting RationalHitting.StackLanguage

/-- Every lexical word is framed separately, including a zero loop counter. -/
theorem env_length (env : List ℕ) (h U : ℕ) (he : env.length ≤ h) (hu : ∀ i ∈ env, i ≤ U) :
    (Coding.code env).length ≤ h*(2*U.size+1) := by
  apply (listCode_length_le Nat.bits env U.size ?_).trans (Nat.mul_le_mul_right _ he)
  intro i hi
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hu i hi)

private theorem argument_bounds {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (a b : NatExpr) (ha : a.field ≤ M) (hb : b.field ≤ M)
    (ja : a.lexical ≤ J) (jb : b.lexical ≤ J) :
    (Coding.code (Address.pack d a,env)).length+1 ≤ visitScale d h * visitWidth M U J ∧
      (Coding.code ((Address.pack d a,Address.pack d b),env)).length+1 ≤ visitScale d h * visitWidth M U J := by
  let W := visitWidth M U J
  have aB (e : NatExpr) (hf : e.field ≤ M) (hj : e.lexical ≤ J) :
      (Coding.code (Address.pack d e)).length ≤ 64^(d+1)*W :=
    (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by
      have := Nat.size_le_size hf; dsimp [W,visitWidth]; omega))
  have h₁ := aB a ha ja
  have h₂ := aB b hb jb
  have hs := (env_length env h U he hu).trans (Nat.mul_le_mul_left h (show 2*U.size+1 ≤ 3*W by
    dsimp [W,visitWidth]; omega))
  have Wpos : 1 ≤ W := by dsimp [W,visitWidth]; omega
  rw [← Nat.mul_assoc, Nat.mul_comm h 3, Nat.mul_assoc] at hs
  change _ ≤ (6*64^(d+1)+3*h+4)*W ∧ _ ≤ (6*64^(d+1)+3*h+4)*W
  simp only [prod_code_length,Nat.add_mul,Nat.mul_assoc]
  omega

private theorem expr_value_le (d : ℕ) (e : NatExpr) (env : List ℕ) (hd : Address.depth e ≤ d) :
    (e.eval env).bits.length ≤ (clocks d).expr e env := by
  let p := (Address.machine d).choose
  have bound := p.size (Address.pack d e,env)
  rw [Address.eval_pack e env hd] at bound
  apply bound.trans
  change p.bound.eval _ ≤ (pairClock p).eval _
  simp only [pairClock,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_variable,TimeBound.eval_numeral]
  omega

/-- One visited expression has bounded input length, bounded clock, and a bounded binary result. -/
theorem expression_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (e : NatExpr) (hd : Address.depth e ≤ d) (hf : e.field ≤ M)
    (hj : e.lexical ≤ J) :
    (Coding.code (Address.pack d e,env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).expr e env ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (e.eval env).bits.length ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu e e hf hf hj hj).1
  have cost := (evalClock d).monotone input
  have value := expr_value_le d e env hd
  change _ ≤ (evalClock d).eval _ at value
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

/-- Extracting a bit pays for the packed pair of addresses and the shared lexical environment. -/
theorem bit_visit {d h M U J : ℕ} {env : List ℕ} (he : env.length ≤ h)
    (hu : ∀ i ∈ env, i ≤ U) (v i : NatExpr) (hv : v.field ≤ M) (hi : i.field ≤ M)
    (jv : v.lexical ≤ J) (ji : i.lexical ≤ J) :
    (Coding.code ((Address.pack d v,Address.pack d i),env)).length+1 ≤ (visitClock d h).eval (visitWidth M U J) ∧
    (clocks d).bit v i env ≤ (visitClock d h).eval (visitWidth M U J) := by
  have input := (argument_bounds (d := d) he hu v i hv hi jv ji).2
  have cost := (bitClock d).monotone input
  simp only [visitClock,TimeBound.eval_comp,TimeBound.eval_add,TimeBound.eval_variable,
    TimeBound.eval_mul,TimeBound.eval_const,clocks]
  omega

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSerializedLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

private theorem single_length (w : List Bool) : (records [w]).length = 2*w.length+2 := by
  simp [records, codeWord_length, Nat.add_assoc]

private theorem bounded_expr (d M J : ℕ) (e : NatExpr) (hm : e.field ≤ M) (hj : e.lexical ≤ J) :
    (exprBits d e).length ≤ 64^(d+1)*(1+M.size+J) :=
  (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by have := Nat.size_le_size hm; omega))

private theorem bounded_stream (d M J : ℕ) (s : Stmt) (h : ℕ)
    (fit : s.FitsDepth d h) (hf : s.field ≤ M) (hj : s.lexical ≤ J) :
    (serialized d s).length ≤ (16^(h+1)*(64^(d+1)*(1+M.size+J)))*s.mass := by
  let B := 64^(d+1)*(1+M.size+J)
  have hB : 2 ≤ B := by
    have hpow : 64^1 ≤ 64^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show 2 ≤ 64^(d+1) by norm_num at hpow; omega) (show 1 ≤ 1+M.size+J by omega)
    simpa [B] using this
  have hframe (k : ℕ) : 16*B ≤ 16^(k+1)*B := by
    have hh : 16^1 ≤ 16^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul_right B (by simpa using hh)
  have addr (e : NatExpr) (hm : e.field ≤ M) (he : e.lexical ≤ J) : (exprBits d e).length ≤ B :=
    bounded_expr d M J e hm he
  change (serialized d s).length ≤ (16^(h+1)*B)*s.mass
  induction s generalizing h with
  | nil => simp [serialized,wire,records,Stmt.mass]
  | fixed op =>
    cases op <;> simp only [serialized, wire, Stmt.mass, single_length, List.length_append,
      List.length_cons, List.length_nil, Op.bits, Nat.mul_one] at *
    case read k =>
      have := addr (.lit k) hf (Nat.zero_le _)
      have := hframe h
      omega
    all_goals have := hframe h; omega
  | read e =>
    have := addr e hf hj
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one]
    omega
  | bit a b =>
    have ha := addr a (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := addr b (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one, prod_code_length]
    unfold exprBits at ha hb
    omega
  | seq a b ia ib =>
    have ha := ia h fit.1 (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := ib h fit.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    simp only [serialized, wire, records_append, List.length_append, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have ha := addr e (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
      have hs := ih h fit.2.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, Loop.payload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ⊢
      omega
  | ifEq a b s t ihs iht =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have hab := addr (difference a b) (by rw [difference_field]; exact (max_le_iff.mp hf).1)
        (by rw [difference_lexical]; exact (max_le_iff.mp hj).1)
      have hs := ihs h fit.2.2.1 (max_le_iff.mp (max_le_iff.mp hf).2).1
        (max_le_iff.mp (max_le_iff.mp hj).2).1
      have ht := iht h fit.2.2.2 (max_le_iff.mp (max_le_iff.mp hf).2).2
        (max_le_iff.mp (max_le_iff.mp hj).2).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, branchPayload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ht ⊢
      omega

/-- Binary size of the entire compact record stream used by the actual finite dispatcher. -/
theorem serialized_length (d h : ℕ) (s : Stmt) (fit : s.FitsDepth d h) :
    (serialized d s).length ≤ (16^(h+1)*64^(d+1))*s.mass*(1+s.field.size+s.lexical) := by
  have H := bounded_stream d s.field s.lexical s h fit le_rfl le_rfl
  convert H using 1
  ring

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrefixLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A disjunction uses precisely the counters available to its components. -/
theorem Term.any_lexical_le («as» : List Term) {k : ℕ} (h : ∀ a ∈ «as», a.lexical ≤ k) : (Term.any «as»).lexical ≤ k := by
  induction «as» with
  | nil => exact Nat.zero_le _
  | cons a «as» ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

/-- Entering one additional loop raises referenced indices by at most one. -/
theorem NatExpr.weaken_lexical_le (a : NatExpr) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a <;> simp only [weaken,lexical,max_le_iff] <;> omega

theorem Term.weaken_lexical_le (a : Term) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a with
  | lit _ => exact Nat.zero_le _
  | wire a => exact a.weaken_lexical_le
  | paramBit a b =>
    simp only [weaken,lexical,max_le_iff]
    have := a.weaken_lexical_le; have := b.weaken_lexical_le; omega
  | not _ ih => exact ih
  | and a b iha ihb | or a b iha ihb => simp only [weaken,lexical,max_le_iff]; omega

/-- A word equality against a static number mentions only its bit-address counters. -/
theorem wordIs_lexical_le («as» : List NatExpr) (j : ℕ) {k : ℕ} (h : ∀ a ∈ «as», a.lexical ≤ k) :
    (wordIs «as» j).lexical ≤ k := by
  induction «as» generalizing j with
  | nil => exact Nat.zero_le _
  | cons a «as» ih =>
    simp only [wordIs,Term.equal_lexical,Term.lexical,max_zero,max_le_iff]
    exact ⟨h _ List.mem_cons_self, ih _ (fun t ht => h _ (.tail _ ht))⟩

namespace Prefix

/-- One row check embeds the caller's copy expression and predicate under a single fresh candidate loop. -/
theorem stepGen_lexical_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).lexical ≤ max i.lexical m.lexical + 1 := by
  simp only [stepGen,Stmt.lexical,NatExpr.lexical,Term.guard_lexical, rowTest,Term.equal_lexical,
    Term.lexical,flagTerm_lexical,zero_max,max_zero,max_le_iff]
  have := i.weaken_lexical_le
  have := m.weaken_lexical_le
  omega

/-- A complete prefix table only needs one index beyond those used by its match expression. -/
theorem generator_lexical_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).lexical ≤ (m (.index 0)).lexical+1 := by
  simpa [generator,Stmt.lexical,NatExpr.lexical] using stepGen_lexical_le base cap (.index 0) (m (.index 0))

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem row_lexical {α : Type} (off : NatExpr) (ws : List ℕ) (p : α → Bool)
    (rs : List α) : (rowTest (tableWires off ws) p rs).lexical ≤ off.lexical := by
  apply Term.any_lexical_le
  intro t ht
  obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp ht
  split at hz <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst t
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
  simp [NatExpr.lexical]

/-- A gadget selector references only counters in its supplied offset. -/
theorem factorSelect_lexical_le (off : NatExpr) (id : ℕ) (f : Factor) :
    (factorSelect off id f).lexical ≤ off.lexical := by
  cases f with
  | gadget ws rs => exact row_lexical off ws (fun x => decide (x = id)) rs
  | _ => exact Nat.zero_le _

private theorem pass_lexical (off copy : NatExpr) (f : Factor) :
    (factorPass off copy f).lexical ≤ max off.lexical copy.lexical := by
  cases f with
  | truth w r => exact (row_lexical off w id r).trans (le_max_left ..)
  | sign w r | gadget w r => exact (row_lexical off w (fun _ => true) r).trans (le_max_left ..)
  | unary w p => simp [factorPass, Term.lexical, NatExpr.lexical]

private theorem sign_lexical (off : NatExpr) (f : Factor) : (factorSign off f).lexical ≤ off.lexical := by
  cases f with
  | sign w r => exact row_lexical off w id r
  | _ => exact Nat.zero_le _

private theorem range_lexical (off : NatExpr) (limit : ℕ) (f : Factor) : (rangeTerm limit off f).lexical ≤ off.lexical := by
  cases f with
  | gadget w r => exact row_lexical off w (fun x => decide (limit ≤ x)) r
  | _ => exact Nat.zero_le _

private theorem fragment_lexical (b : BoxBlock) (start : ℕ) (body : FactorBody) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (b.fragment start body).lexical ≤ K := by
  refine max_le (Nat.zero_le _) (sequence_lexical_le _ ?_)
  intro s hs
  obtain ⟨fj,_,rfl⟩ := List.mem_map.mp hs
  exact h _ _ _ _ rfl rfl rfl

/-- Each sparse box introduces only the innermost copy counter. All three
arguments passed to the body have lexical index zero, irrespective of its copy stride. -/
theorem sweep_lexical_le (body : FactorBody) (bs : List BoxBlock) (start : ℕ) {K : ℕ}
    (h : ∀ f j off i, j.lexical = 0 → off.lexical = 0 → i.lexical = 0 → (body f j off i).lexical ≤ K) :
    (sweep body bs start).lexical ≤ K := by
  induction bs generalizing start with
  | nil => exact Nat.zero_le _
  | cons b bs ih => exact max_le (fragment_lexical b start body h) (ih _)

/-- The complete factor scan fits the directory interpreter's lexical-index bound. -/
theorem factorSweep_lexical_le (D : Directory) (aux : ℕ) :
    (sweep (factorBody aux) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f _ off i _ hoff hi
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a,NatExpr.lexical,hoff]
  have hp := pass_lexical a i (f.shift aux)
  have hs := sign_lexical a (f.shift aux)
  change max (factorPass a i (f.shift aux)).guard.lexical (factorSign a (f.shift aux)).sign.lexical ≤ 2
  simp only [Term.guard_lexical, Term.sign_lexical, max_le_iff]
  omega

/-- All range checks fit the same lexical-index bound. -/
theorem Directory.rangeGuard_lexical_le (D : Directory) : D.rangeGuard.lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off i _ hoff _
  rw [Term.guard_lexical]
  exact (range_lexical off _ f).trans (by omega)

/-- The prefix count steps add only the candidate counter under the box-copy counter. -/
theorem Gadget.steps_lexical_le (D : Directory) (cap aux id : ℕ) :
    (sweep (stepBody cap aux id) D.blocks 0).lexical ≤ 2 := by
  apply sweep_lexical_le
  intro f j off _ hj hoff _
  let a := NatExpr.add (.lit aux) off
  have ha : a.lexical = 0 := by simp [a, NatExpr.lexical, hoff]
  have hs := factorSelect_lexical_le a id (f.shift aux)
  exact (Prefix.stepGen_lexical_le 0 cap j (factorSelect a id (f.shift aux))).trans (by omega)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix

/-- A static term match reads lanes of the given symbolic copy only. -/
theorem selectTerm_lexical_le (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).lexical ≤ i.lexical := by
  apply wordIs_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  simp [portExpr,NatExpr.lexical]

private theorem rangeGen_lexical_le (off copies : ℕ) (s : Port) (w terms : ℕ) :
    (rangeGen off copies s w terms).lexical ≤ 0 := by
  simp only [rangeGen,Stmt.lexical,NatExpr.lexical,zero_max,Term.guard_lexical]
  apply Term.any_lexical_le
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact selectTerm_lexical_le ..

private theorem termGen_lexical_le (base off copies : ℕ) (s : Port) (w t adv : ℕ) :
    (termGen base off copies s w t adv).lexical ≤ 1 := by
  apply max_le
  · have h := generator_lexical_le (termBase base copies t) copies copies (selectTerm off s w t)
    have h₁ := selectTerm_lexical_le off s w t (.index 0)
    change _ ≤ 0 at h₁
    omega
  · rw [Term.guard_lexical]
    split <;> simp [Term.lexical,NatExpr.lexical]

private theorem routeGen_lexical_le (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) :
    (routeGen base off copies s w terms r).lexical ≤ 2 := by
  simp only [routeGen,Stmt.lexical,Term.guard_lexical,Term.lexical,NatExpr.lexical,zero_max,
    laneTest,Term.implies_lexical,Term.equal_lexical,flagTerm_lexical,portExpr,Port.expr_lexical,max_le_iff]
  have h := selectTerm_lexical_le off s w r.term (.index 2)
  change _ ≤ 2 at h
  omega

/-- The deepest three-loop route reads copy index 2, candidate index 1, and lane
index 0. All other profile checks stay within this same absolute index bound. -/
theorem profileGen_lexical_le (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) :
    (profileGen base off copies s w hist routes).lexical ≤ 2 := by
  apply max_le ((rangeGen_lexical_le ..).trans (by decide))
  apply max_le <;> apply sequence_lexical_le <;> intro a ha <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  · exact (termGen_lexical_le ..).trans (by decide)
  · exact routeGen_lexical_le ..

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAExternalBank
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellSparse CellMacro CellMacro.Generator

private theorem byte_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((pushLiterals bits s).expand env)).length =
        2*bits.length + (stream (s.expand env)).length ∧
      budget ((pushLiterals bits s).expand env) = 3*bits.length + budget (s.expand env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    obtain ⟨x,y⟩ := ih
    change ((Op.literal b).bits ++ stream ((pushLiterals bits s).expand env)).length = _ ∧
      (3+(((pushLiterals bits s).expand env).map Op.ticks).sum)+2 = _
    rw [List.length_append, show (Op.literal b).bits.length = 2 from rfl, List.length_cons]
    change (((pushLiterals bits s).expand env).map Op.ticks).sum+2 = _ at y
    omega

/-- Two emitted bits and three interpreter ticks suffice for each supplied external bit. -/
theorem byteCosts_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((withExternal external s).expand env)).length =
        2*external.length + (stream (s.expand env)).length ∧
      budget ((withExternal external s).expand env) = 3*external.length + budget (s.expand env) := by
  simpa only [withExternal, List.length_reverse] using byte_push external.reverse s env

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Static nodes in the complete validator, including private-wire guessing, all
public wiring guards, the signed factor checks, and all reported subtotal checks. -/
theorem Directory.program_mass_le (D : Directory) (p : ℕ) :
    (D.program p).mass ≤ D.recordMass + D.boxMass + D.gadgetMass + 10 := by
  have hf : (sweep (factorBody 0) D.blocks 0).mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ idx off copy _ ho hi => factorBody_mass_le 0 f idx off copy ho hi)
  have hr : D.rangeGuard.mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ _ off _ _ ho _ => rangeBody_mass_le D.reportedCounts.length f off ho)
  have ht := D.subtotalGuards_mass_le D.boxMass (fun id => sweep_mass_le _ _ _ _
    (fun _ _ f _ idx off copy hj ho _ => Gadget.stepBody_mass_le _ _ id f idx off copy hj ho))
  have hp := D.recordGuards_mass_le
  simp only [program,checkAssignment,countGuards,Stmt.mass,NatExpr.mass,gadgetMass]
  rw [Nat.succ_mul D.reportedCounts.length D.boxMass]
  omega

/-- Each literal in the complete generator is polynomially bounded by the physical
directory parameters, including fields introduced by the private flag rectangles. -/
theorem Directory.program_field_le (D : Directory) (p : ℕ) {M : ℕ} (h : D.CompactFields p M) :
    (D.program p).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hM : M ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hbox := fun b hb => (h.boxes b hb).1
  have visit : 0+(D.blocks.map fun b => b.copies*b.factors.length).sum ≤ M := by simpa only [Nat.zero_add,Directory.visitCount] using h.visits
  have hf := sweep_field_le D.blocks (factorBody 0) 0 hM visit hbox
    (fun b hb f hf idx off copy _ ho hi => factorBody_field_le 0 f idx off copy ((h.boxes b hb).2 _ hf)
      (Nat.zero_le _) ho hi)
  have hr : D.rangeGuard.field ≤ B := sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf _ off _ _ ho _ => rangeBody_field_le D.reportedCounts.length f off ((h.boxes b hb).2 _ hf) ho)
  have ht := D.subtotalGuards_field_le h.visits h.reports (fun id => sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf idx off copy hj ho _ => Gadget.stepBody_field_le _ _ id f idx off copy ((h.boxes b hb).2 _ hf)
      h.visits (by gcongr; exact h.visits) hj ho))
  have hrec := D.recordGuards_field_le h.records
  have hsmall : 100*(M+2)^3+1 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  exact max_le (max_le (h.privateWires.trans hM) (Nat.zero_le _))
    (max_le (hrec.trans hsmall) (max_le hf (max_le hr ht)))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Compact directory fields bound all addresses of all expanded factor occurrences,
including copies of a repeated box and outer reported-use wires. -/
theorem Directory.CompactFields.boxBounds {D : Directory} {p M : ℕ} (h : D.CompactFields p M) :
    D.BoxBounds M (4*(M+1)^3) := by
  intro o ho
  rw [← D.blocks_visits] at ho
  obtain ⟨b,hb,ho⟩ := List.mem_flatMap.mp ho
  obtain ⟨i,hi,ho'⟩ := List.mem_flatMap.mp ho
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ho'
  obtain ⟨hbase,hstride,hcopies,_⟩ := (h.boxes b hb).1
  have hiM := (List.mem_range.mp hi).le.trans hcopies
  obtain ⟨ht,hf'⟩ := (h.boxes b hb).2 f hf
  refine ⟨ht,?_⟩
  have addr (x : ℕ) (hx : x ≤ M) : b.base + i*b.stride + x ≤ 4*(M+1)^3 := by
    calc
      _ ≤ M + M*M + M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  cases f with
  | truth ws rs | sign ws rs | gadget ws rs => exact fun w hw => addr w (hf' w hw)
  | unary w port =>
    obtain ⟨hw,hpb,hpc,_⟩ := hf'
    refine ⟨addr w hw,?_⟩
    calc
      _ = port.base + i*port.copyStride := by simp [Port.atBit]
      _ ≤ M + M*M := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]

/-- Complete private binary instruction-stream length for the actual generated
program, in terms of the compact field, descriptor-count and subtotal-count bounds. -/
theorem Directory.program_work_polynomial (D : Directory) (p : ℕ) (env : List ℕ) (M : ℕ)
    (h : D.CompactFields p M) (hr : D.records.length ≤ M) (hg : D.reportedCounts.length ≤ M) :
    work (D.program p) env ≤ 30000*(M+2)^10 := by
  let A := 4*(M+1)^3
  have hM : M ≤ A := by dsimp [A]; nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hguess : work (.loop (.lit p) (.fixed .guess)) env = 2*p := by
    simp [work_loop,NatExpr.eval,Op.bits,List.map_const',Nat.mul_comm]
  have hw := D.recordGuards_work_le env M h.records
  have hb := h.boxBounds
  have hf := factorSweep_work_le D 0 env hb
  have hrg := D.rangeGuard_work_le env hb
  have hs := D.subtotalGuards_work_polynomial env hb h.visits hg le_rfl (fun bits hbits =>
    ⟨(h.reports bits hbits).1, fun b hbit => ((h.reports bits hbits).2 b hbit).trans hM⟩)
  simp only [Directory.program,Directory.checkAssignment,Directory.countGuards,work_seq,hguess]
  calc
    _ ≤ 2*M + (M*(16000*(M+2)^9) +
          (M*(2*guardCost A (factorNodeBound M)) + (M*guardCost A (factorNodeBound M) + 5000*(M+2)^8))) := by
      apply Nat.add_le_add (Nat.mul_le_mul_left _ h.privateWires)
      apply Nat.add_le_add (hw.trans (Nat.mul_le_mul_right _ hr))
      apply Nat.add_le_add (by simpa [A] using hf.trans (Nat.mul_le_mul_right _ h.visits))
      exact Nat.add_le_add (hrg.trans (Nat.mul_le_mul_right _ h.visits)) hs
    _ ≤ _ := by
      dsimp [guardCost,factorNodeBound,A]
      nlinarith only [Nat.zero_le M,Nat.zero_le (M^2),Nat.zero_le (M^3),Nat.zero_le (M^4),Nat.zero_le (M^5),
        Nat.zero_le (M^6),Nat.zero_le (M^7),Nat.zero_le (M^8),Nat.zero_le (M^9),Nat.zero_le (M^10)]

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Every transported scalar is bounded by the numeric data scale or the fixed tag 3. -/
theorem words_bounded (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    ∀ x ∈ words D p, x ≤ max 3 U := by
  apply small_append (small_append (small_append ?_ ?_) ?_) ?_
  · intro x hx; simp at hx; have := h.privateWires; omega
  · apply small_list _ _ h.lengths.1
    intro fs hs
    obtain ⟨hl,hf⟩ := h.boxes fs hs
    exact small_list _ _ hl (fun f hmem => factor_fields f (hf f hmem))
  · exact small_list _ _ h.lengths.2.1 (fun r hr => record_fields r (h.records r hr))
  · apply small_list _ _ h.lengths.2.2
    intro bs hb
    obtain ⟨hl,ha⟩ := h.reports bs hb
    exact small_vector hl (fun x hx => (ha x hx).trans (le_max_right ..))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExterior
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open RationalHitting.StackLanguage VPVNP.BurstRAM

/-- The zero-filled supplied interval has exactly the declared logical length. -/
theorem expand_length {width pos : ℕ} (tail : List Bool) (ss : List Span) (ordered : Ordered width pos ss) :
    pos+(expand width tail pos ss).length=width+tail.length := by
  induction ss generalizing pos with
  | nil => simp only [expand,List.length_append,List.length_replicate]; change pos ≤ width at ordered; omega
  | cons s ss ih =>
    have h := ih ordered.2
    simp only [expand,List.length_append,List.length_replicate,Span.stop] at h ⊢
    have := ordered.1
    omega

/-- Only addressed live bits, the true report tail and the word-sized interval
boundaries are read or written by the exterior serialization pass. -/
theorem encode_length {w width pos : ℕ} (tail : List Bool) (ss : List Span)
    (ordered : Ordered width pos ss) (fit : width < 2^w) :
    (encode width tail pos ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun s => s.bits.length)).sum+tail.length := by
  have finish (p : ℕ) (rows : List Span) (h : Ordered width p rows) : p ≤ width := by
    induction rows generalizing p with
    | nil => exact h
    | cons s ss ih => exact h.1.trans ((Nat.le_add_right ..).trans (ih _ h.2))
  have bitWidth (x : ℕ) (hx : x ≤ width) : x.bits.length ≤ w :=
    Nat.size_eq_bits_len x ▸ Nat.size_le.mpr (hx.trans_lt fit)
  induction ss generalizing pos with
  | nil =>
    have gap := bitWidth (width-pos) (Nat.sub_le ..)
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.length_nil,List.map_nil,List.sum_nil]
    omega
  | cons s ss ih =>
    have more := ih ordered.2
    have gap := bitWidth (s.start-pos) ((Nat.sub_le ..).trans ((Nat.le_add_right ..).trans (finish _ _ ordered.2)))
    simp only [encode,List.length_cons,List.length_append,codeWord_length,List.map_cons,List.sum_cons]
    rw [Nat.mul_succ]
    omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellScanCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

private theorem scan_single (j : Job) : scanCost [j] = 14*j.input.length+j.ticks+22 := by
  simp [scanCost]; omega

private theorem record_single (row : List Bool) : (records [row]).length = 2*row.length+2 := by
  simp [records,codeWord_length]

private theorem scan_append (xs ys : List Job) : scanCost (xs++ys) ≤ scanCost xs + scanCost ys := by
  simp [scanCost]; omega

private theorem loop_sweep_le (body env : List Bool) (cost weight : ℕ → ℕ) (B cap i n : ℕ)
    (hover : ∀ j, i ≤ j → j < i+n → 1 + Loop.overhead body env j ≤ B)
    (hchild : ∀ j, i ≤ j → j < i+n → cost j ≤ B*(cap+weight j)) :
    Loop.sweepCost body env cost i n ≤ 1+B*(n*(1+cap)+((List.range' i n).map weight).sum) := by
  induction n generalizing i with
  | zero => simp [Loop.sweepCost]
  | succ n ih =>
    have ho := hover i le_rfl (by omega)
    have hc := hchild i le_rfl (by omega)
    have hh := ih (i+1) (fun j hj hk => hover j (by omega) (by omega))
      (fun j hj hk => hchild j (by omega) (by omega))
    simp only [Loop.sweepCost, List.range'_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [Nat.mul_add,Nat.mul_one] at hc hh ⊢
    omega

private theorem read_cost (d : ℕ) (e : NatExpr) (env : List ℕ) (X : ℕ)
    (h₁ : ([false,false,true] ++ exprBits d e).length ≤ X)
    (h₂ : (clocks d).expr e env ≤ X) (h₃ : (e.eval env).bits.length ≤ X) (hX : 1 ≤ X) :
    scanCost (jobs (clocks d) d (.read e) env) ≤ 1000*X*(1+CellSparse.work (.read e) env) := by
  let n := e.eval env
  have hc := Nat.mul_le_mul_left (7*n+8) h₃
  have hx := Nat.mul_le_mul_left n hX
  change scanCost [OAI.Computability.BorderVNP.CellMacro.Generator.readJob _ _ _ _] ≤ _
  rw [scan_single]
  change 14*([false,false,true] ++ exprBits d e).length +
    (3+(clocks d).expr e env+(7*n+8)*n.bits.length+4*n+9)+22 ≤ _
  have hw : CellSparse.work (.read e) env = n+4 := by simp [CellSparse.work,stream,Stmt.expand,Op.bits,n]
  rw [hw]
  nlinarith only [h₁,h₂,hc,hx,hX]

private theorem fixed_cost (o : Op) (X : ℕ) (hX : 1 ≤ X)
    (hrow : ([false,false,false] ++ o.bits).length ≤ X) :
    scanCost [OAI.Computability.BorderVNP.CellMacro.Generator.fixedJob o] ≤ 1000*X := by
  rw [scan_single]
  change 14*([false,false,false] ++ o.bits).length+(3+4*o.bits.length+2)+22 ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega

private theorem loop_charge {expr body : List Bool} {k X costExpr : ℕ}
    (hin : ([true,false] ++ Loop.payload expr body).length ≤ X) (he : expr.length ≤ X)
    (hb : body.length ≤ X) (hk : k.bits.length ≤ X) (hc : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,false] ++ Loop.payload expr body).length +
      (2+Loop.overheadDispatch expr body k+costExpr)+22+1 ≤ 1000*X*(k+1) := by
  have hh := Nat.mul_le_mul_left (7*k+8) hk
  unfold Loop.overheadDispatch
  nlinarith only [hin,he,hb,hk,hc,hX,hh]

private theorem branch_charge {cond yes no : List Bool} {X vlen costExpr : ℕ}
    (hin : ([true,true] ++ branchPayload cond yes no).length ≤ X) (hc : cond.length ≤ X)
    (hy : yes.length ≤ X) (hn : no.length ≤ X) (hv : vlen ≤ X) (hcost : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,true] ++ branchPayload cond yes no).length + 2+costExpr+
      20*(cond.length+yes.length+no.length+vlen+3)+22 ≤ 1000*X := by omega

private theorem scan_bound {d H M J S : ℕ} (s : Stmt) (h : ℕ) (env : List ℕ)
    (fit : s.FitsDepth d h) (lit : s.LiteralLoops) (depthEnv : env.length+h ≤ H)
    (vals : ∀ i ∈ env, i ≤ M) (fields : s.field ≤ M) (lex : s.lexical ≤ J)
    (serial : (serialized d s).length ≤ S) :
    scanCost (jobs (clocks d) d s env) ≤
      1000*visitSize d H M J S * ((M+2)^h*s.mass + CellSparse.work s env) := by
  let X := visitSize d H M J S
  let B := 1000*X
  have hX : 1 ≤ X := by dsimp [X,visitSize]; omega
  have hS : S ≤ X := by dsimp [X,visitSize]; omega
  have hV : (visitClock d H).eval (visitWidth M M J) ≤ X := by dsimp [X,visitSize]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  change scanCost _ ≤ B*((M+2)^h*s.mass+CellSparse.work s env)
  induction s generalizing h env with
  | nil =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    change 1 ≤ B*((M+2)^h*1+0)
    simp only [Nat.mul_one,Nat.add_zero]
    exact one_le_mul_of_one_le_of_one_le hB hpow
  | fixed o =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    cases o with
    | read k =>
      have hrow : ([false,false,true] ++ exprBits d (.lit k)).length ≤ X := by
        simp only [serialized,wire,record_single] at serial; omega
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) fields (Nat.zero_le _)
      have hh := read_cost d (.lit k) env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
      change scanCost (jobs _ d (.read (.lit k)) env) ≤ _
      exact hh.trans (Nat.mul_le_mul_left _ (by change 1+CellSparse.work (.read (.lit k)) env ≤ (M+2)^h*1+CellSparse.work (.read (.lit k)) env; omega))
    | literal b | guess | nand | sign | guard =>
      apply (fixed_cost _ X hX ?_).trans
      · exact Nat.le_mul_of_pos_right B (by change 0 < (M+2)^h*1+_; omega)
      · simp only [serialized,wire,record_single] at serial; omega
  | read e =>
    have hrow : ([false,false,true] ++ exprBits d e).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    have hv := expression_visit (d := d) (h := H) (by omega) vals e fit fields lex
    have hh := read_cost d e env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_; omega)) _))
  | bit v i =>
    have hb := bit_visit (d := d) (h := H) (by omega) vals v i (max_le_iff.mp fields).1
      (max_le_iff.mp fields).2 (max_le_iff.mp lex).1 (max_le_iff.mp lex).2
    have hcost := hb.2.trans hV
    change scanCost [_] ≤ _
    rw [scan_single]
    have hrow : ([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    change 14*([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length+
      (2+(clocks d).bit v i env)+22 ≤ _
    have hbase : 1 ≤ (M+2)^h*(Stmt.bit v i).mass+CellSparse.work (.bit v i) env :=
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_+_; omega)).trans (Nat.le_add_right ..)
    apply le_trans _ (Nat.mul_le_mul_left B hbase)
    change _ ≤ 1000*X*1; rw [Nat.mul_one]; omega
  | seq a b ha hb =>
    have hs : (serialized d a).length+(serialized d b).length ≤ S := by
      simpa only [serialized,wire,records_append,List.length_append] using serial
    have h₁ := ha h env fit.1 lit.1 depthEnv vals (max_le_iff.mp fields).1 (max_le_iff.mp lex).1 (by omega)
    have h₂ := hb h env fit.2 lit.2 depthEnv vals (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 (by omega)
    apply (scan_append ..).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    simp only [Stmt.mass,work_seq,Nat.mul_add,Nat.mul_one]
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      obtain ⟨⟨k,rfl⟩,hchild⟩ := lit
      let expr := exprBits d (.lit k)
      let body := serialized d s
      have hs : (records [[true,false] ++ Loop.payload expr body]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,false] ++ Loop.payload expr body).length ≤ X := by omega
      simp only [Loop.payload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hsBody : body.length ≤ S := by omega
      have he : expr.length ≤ X := by omega
      have hk : k ≤ M := (max_le_iff.mp fields).1
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) hk (Nat.zero_le _)
      have hkbits : k.bits.length ≤ X := hv.2.2.trans hV
      have base := loop_charge hin he (hsBody.trans hS) hkbits (hv.2.1.trans hV) hX
      have hEnv : (Coding.code env).length ≤ X := (env_length env H M (by omega) vals).trans (by dsimp [X,visitSize]; omega)
      let cap := (M+2)^h*s.mass
      let weights := fun i => CellSparse.work s (i::env)
      have hsweep := loop_sweep_le body (Coding.code env)
        (fun i => scanCost (jobs (clocks d) d s (i::env))) weights B cap 0 k
        (fun j _ hj => by
          have hj' := Nat.size_le_size (show j ≤ k by omega)
          rw [← Nat.size_eq_bits_len j, ← Nat.size_eq_bits_len k] at hj'
          dsimp [Loop.overhead,B]; omega)
        (fun j _ hj => ih h (j::env) fit.2.2 hchild (by simp; omega)
          (by intro i hi; rcases List.mem_cons.mp hi with rfl|hh; omega; exact vals _ hh)
          (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 hsBody)
      rw [← List.range_eq_range'] at hsweep
      change scanCost [_] ≤ _
      rw [scan_single,work_loop]
      change 14*([true,false] ++ Loop.payload expr body).length+
        (2+Loop.overheadDispatch expr body k+(clocks d).expr (.lit k) env+
        Loop.sweepCost body (Coding.code env) _ 0 k)+22 ≤
        B*((M+2)^(h+1)*(1+1+s.mass)+((List.range k).map weights).sum)
      have room : k+1+k*(1+cap) ≤ (M+2)^(h+1)*(1+1+s.mass) := by
        have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hcap := Nat.mul_le_mul_right cap hk
        have hmul := Nat.mul_le_mul_left (M+2) hpow
        rw [pow_succ']; dsimp [cap] at hcap ⊢
        nlinarith only [hcap,hmul,hk]
      have htotal := Nat.mul_le_mul_left B (Nat.add_le_add_right room ((List.range k).map weights).sum)
      dsimp only [B] at base hsweep htotal ⊢
      simp only [Nat.mul_add,Nat.mul_one] at base hsweep htotal ⊢
      omega
  | ifEq a b y n iy ino =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      let e := difference a b
      let cond := exprBits d e
      let yes := serialized d y
      let no := serialized d n
      have hs : (records [[true,true] ++ branchPayload cond yes no]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,true] ++ branchPayload cond yes no).length ≤ X := by omega
      simp only [branchPayload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals e
        (by rw [show e = difference a b from rfl,depth_difference]; exact fit.2.1)
        (by rw [show e = difference a b from rfl,difference_field]; exact (max_le_iff.mp fields).1)
        (by rw [show e = difference a b from rfl,difference_lexical]; exact (max_le_iff.mp lex).1)
      have base := branch_charge hin (by omega) (by omega) (by omega) (hv.2.2.trans hV) (hv.2.1.trans hV) hX
      have h₁ := iy h env fit.2.2.1 lit.1 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).1
        (max_le_iff.mp (max_le_iff.mp lex).2).1 (show yes.length ≤ S by omega)
      have h₂ := ino h env fit.2.2.2 lit.2 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).2
        (max_le_iff.mp (max_le_iff.mp lex).2).2 (show no.length ≤ S by omega)
      have room (m : ℕ) (hm : m ≤ (Stmt.ifEq a b y n).mass-1) :
          1+(M+2)^h*m ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass := by
        have hp := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hmass : m+1 ≤ (Stmt.ifEq a b y n).mass := by simp only [Stmt.mass] at *; omega
        have hmul := Nat.mul_le_mul_left ((M+2)^h) hmass
        have hstep := Nat.mul_le_mul_right (Stmt.ifEq a b y n).mass
          (Nat.pow_le_pow_right (show 0 < M+2 by omega) (Nat.le_succ h))
        change (M+2)^h*(Stmt.ifEq a b y n).mass ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass at hstep
        simp only [Nat.mul_add,Nat.mul_one] at hmul
        omega
      change scanCost [_] ≤ _
      rw [scan_single]
      change 14*([true,true] ++ branchPayload cond yes no).length + (2+(clocks d).expr e env+
        (if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env) else scanCost (jobs (clocks d) d n env))+
        20*(cond.length+yes.length+no.length+(e.eval env).bits.length+3))+22 ≤ _
      by_cases hab : a.eval env = b.eval env
      · rw [ite_eq_left hab,show CellSparse.work (.ifEq a b y n) env = CellSparse.work y env by simp [CellSparse.work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room y.mass (by simp [Stmt.mass]; omega)) (CellSparse.work y env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₁ ⊢; omega
      · rw [ite_eq_right hab,show CellSparse.work (.ifEq a b y n) env = CellSparse.work n env by simp [CellSparse.work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room n.mass (by simp [Stmt.mass]; omega)) (CellSparse.work n env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₂ ⊢; omega

/-- The generator clock for a bounded-depth program with literal loop bounds. The descriptor
mass pays for repeated empty scans. The emitted stream pays for all unary read offsets. -/
theorem scanCost_le (s : Stmt) (d H : ℕ) (fit : s.FitsDepth d H) (lit : s.LiteralLoops) :
    scanCost (jobs (clocks d) d s []) ≤
      1000*visitSize d H s.field s.lexical (serialized d s).length *
        ((s.field+2)^H*s.mass + CellSparse.work s []) :=
  scan_bound s H [] fit lit (by simp) (by simp) le_rfl le_rfl le_rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryLexical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem all_lexical (l : List Term) {bound : ℕ} (h : ∀ t ∈ l, t.lexical ≤ bound) :
    (Term.all l).lexical ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t ts ih => exact max_le (h t List.mem_cons_self) (ih (fun u hu => h u (.tail _ hu)))

/-- Scratch allocation and disposal contain only a binary bound and fixed opcodes. -/
theorem localFlags_lexical (len : ℕ) (s : Stmt) : (localFlags len s).lexical = s.lexical := by
  simp [localFlags, Stmt.lexical, NatExpr.lexical]

/-- Every public record uses at most three nested counter positions, indexed from zero. -/
theorem recordGuard_lexical_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).lexical ≤ 2 := by
  cases r with
  | zero c l p => simp [recordGuard, zeroRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | equal c l p q => simp [recordGuard, equalRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | profile c s w hist routes =>
    rw [recordGuard, profileRow, localFlags_lexical]
    exact Profile.profileGen_lexical_le ..
  | box id base c stride => simp [recordGuard, Term.lexical]

/-- The whole stream of public guards preserves the absolute index bound. -/
theorem Directory.recordGuards_lexical_le (D : Directory) : D.recordGuards.lexical ≤ 2 := by
  apply sequence_lexical_le
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_lexical_le D.boxes r

/-- The comparison to each supplied count bit uses the innermost lexical counter. -/
theorem finishCount_lexical_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).lexical ≤ 2 := by
  have hb : (digitChecks off bits (.index 0)).lexical ≤ 2 := by
    apply all_lexical
    intro t ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.lexical, NatExpr.lexical]
  simpa [finishCount, Stmt.lexical, NatExpr.lexical, Term.lexical] using hb

/-- Complete subtotal rows retain the bound, including their signed-box traversal. -/
theorem Gadget.row_lexical_le (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).lexical ≤ 2 := by
  rw [Gadget.row, localFlags_lexical]
  simp only [Gadget.checker, Stmt.lexical, max_le_iff]
  exact ⟨by simp, Gadget.steps_lexical_le D _ _ id, finishCount_lexical_le 0 _ _ bits⟩

/-- At most two is stored in any unary lexical-reference field in a full
cell program, independently of all loop trip counts and private data. -/
theorem Directory.program_lexical_le (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).lexical ≤ 2 := by
  simp only [Directory.program, Directory.checkAssignment, Directory.countGuards,
    Stmt.lexical, NatExpr.lexical, max_le_iff]
  refine ⟨⟨by decide, by decide⟩, D.recordGuards_lexical_le, factorSweep_lexical_le D 0,
    D.rangeGuard_lexical_le, sequence_lexical_le _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_lexical_le D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- One polynomial in the base parameter's binary width suffices for all lexical and
arithmetic visits when the largest literal and largest actual counter have polynomial bounds. -/
theorem visitClock_polynomial_fields (d h J C₁ k₁ C₂ k₂ : ℕ) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ n M U : ℕ,
      M ≤ C₁*(n+2)^k₁ → U ≤ C₂*(n+2)^k₂ →
      (visitClock d h).eval (visitWidth M U J) ≤ A*(n.size+1)^k := by
  let B := 1+J+C₁.size+C₂.size+k₁+k₂
  obtain ⟨A,k,hA,hk,growth⟩ := (visitClock d h).growth
  refine ⟨A*B^k,k,Nat.mul_pos hA (pow_pos (show 0 < B by dsimp [B]; omega) _),hk,?_⟩
  intro n M U hM hU
  have bm := size_of_polynomial_field hM
  have bu := size_of_polynomial_field hU
  have w : visitWidth M U J ≤ B*(n.size+1) := by
    dsimp [B,visitWidth]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at *
    omega
  have h := growth (visitWidth M U J) (by dsimp [visitWidth]; omega)
  apply h.trans
  calc A*(visitWidth M U J)^k ≤ A*(B*(n.size+1))^k :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
       _ = _ := by rw [mul_pow,Nat.mul_assoc]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Generator

/-- Static syntax mass grows quadratically with the physical local load. -/
theorem Directory.program_mass_quadratic (D : Directory) (p : ℕ) {A M : ℕ} (h : D.StaticBounds A M) :
    (D.program p).mass ≤ directoryMassCoefficient A*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have ha : A*X ≤ A*X^2 := Nat.mul_le_mul_left A hX2
  obtain ⟨hr,hb,hw,hn⟩ := h
  apply (D.program_mass_le p).trans
  unfold Directory.gadgetMass
  calc
    _ ≤ A*X^2 + A*X + ((A*X+1)*(A*X) + 1000*(A*X^2+A*X+1)) + 10 := by
      gcongr
    _ ≤ _ := by
      change _ ≤ directoryMassCoefficient A*X^2
      unfold directoryMassCoefficient
      nlinarith only [ha,hX,hX2,Nat.zero_le (A*X^2)]

/-- Length of the actual framed command stream from an arbitrary polynomial upper bound
on its source fields. The numerical exponent enters only the constant coefficient. -/
theorem Directory.program_serialized_length_le (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (h : D.StaticBounds A M) (hf : D.CompactFields p U) (hu : U ≤ B*(n+2)^j) :
    (serialized 8 (D.program p)).length ≤
      (16^4*64^9 * directoryMassCoefficient A * ((10000*(B+2)^3).size+3*j+3)) *
        (M+1)^2 * (n.size+1) := by
  let s := D.program p
  have hp : 1 ≤ (n+2)^j := Nat.one_le_pow _ _ (by omega)
  have hu' : U+2 ≤ (B+2)*(n+2)^j := by rw [Nat.add_mul]; omega
  have hfield : s.field ≤ (10000*(B+2)^3)*(n+2)^(3*j) := by
    apply (D.program_field_le p hf).trans
    calc 10000*(U+2)^3 ≤ 10000*((B+2)*(n+2)^j)^3 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm j 3]; ring
  have hsize := size_of_polynomial_field hfield
  have hlex : s.lexical ≤ 2 := D.program_lexical_le p
  have hdigits : 1+s.field.size+s.lexical ≤ ((10000*(B+2)^3).size+3*j+3)*(n.size+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at hsize ⊢
    omega
  apply (serialized_length 8 3 s (D.program_fitsDepth p)).trans
  calc
    _ ≤ (16^4*64^9)*(directoryMassCoefficient A*(M+1)^2)*
          (((10000*(B+2)^3).size+3*j+3)*(n.size+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (D.program_mass_quadratic p h)) hdigits
    _ = _ := by ring

/-- The cubic field scale from local and external loads gives one logarithmic factor
in the global length, uniformly over all cells and all private-wire counts. -/
theorem uniform_program_input_size (A : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n M E p : ℕ, ∀ D : Directory, M ≤ n → E ≤ n →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      (D.program p).mass ≤ C*(M+1)^2 ∧
      (serialized 8 (D.program p)).length ≤ C*(M+1)^2*(n.size+1) := by
  let C := 16^4*64^9 * directoryMassCoefficient A * ((10000*((32:ℕ)+2)^3).size+3*3+3)
  refine ⟨C+directoryMassCoefficient A+1, by omega, ?_⟩
  intro n M E p D hM hE hs hf
  have hn : M+E+1 ≤ 2*(n+2) := by omega
  have hu : 4*(M+E+1)^3 ≤ 32*(n+2)^3 := by
    apply (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn 3)).trans
    rw [mul_pow]; omega
  exact ⟨(D.program_mass_quadratic p hs).trans (Nat.mul_le_mul_right _ (by omega)),
    (D.program_serialized_length_le p hs hf hu).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show C ≤ C+directoryMassCoefficient A+1 by omega)))⟩

end CellSparse

namespace RoutingISA.CompactMachine

open CellSparse CellMacro.Generator CellDispatch

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryLiteralLoops
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem loopLit (n : ℕ) {s : Stmt} (h : s.LiteralLoops) :
    (Stmt.loop (.lit n) s).LiteralLoops := ⟨⟨n,rfl⟩,h⟩

private theorem seqMap {α : Type*} (l : List α) (s : α → Stmt) (h : ∀ a, (s a).LiteralLoops) :
    (sequence (l.map s)).LiteralLoops := by
  apply sequence_literalLoops
  intro t ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  exact h a

/-- The flag-block machinery contributes only the two literal trip counts. -/
theorem localFlags_literalLoops (n : ℕ) {s : Stmt} (hs : s.LiteralLoops) : (localFlags n s).LiteralLoops :=
  ⟨loopLit n trivial, hs, loopLit n ⟨trivial,trivial,trivial⟩⟩

private theorem initLit (base cap : ℕ) : (Prefix.initGen base cap).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem stepLit (base cap : ℕ) (i : NatExpr) (m : Term) : (Prefix.stepGen base cap i m).LiteralLoops :=
  loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩

private theorem generatorLit (base copies cap : ℕ) (m : NatExpr → Term) :
    (Prefix.generator base copies cap m).LiteralLoops :=
  ⟨initLit _ _,loopLit _ (stepLit ..)⟩

/-- All loops in a public profile checker repeat a literal number of times. -/
theorem Profile.profileGen_literalLoops (base off c : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (rs : List Route) :
    (Profile.profileGen base off c s w hist rs).LiteralLoops :=
  ⟨loopLit _ (Term.guard_literalLoops _),
    seqMap _ _ (fun _ => ⟨generatorLit .., Term.guard_literalLoops _⟩),
    seqMap _ _ (fun _ => ⟨Term.guard_literalLoops _,loopLit _ (loopLit _ (loopLit _ (Term.guard_literalLoops _)))⟩)⟩

private theorem recordLit (boxes : List (List Factor)) (r : Record) : (recordGuard boxes r).LiteralLoops := by
  cases r with
  | zero _ _ _ | equal _ _ _ _ => exact loopLit _ (loopLit _ (Term.guard_literalLoops _))
  | profile _ _ _ _ _ => exact localFlags_literalLoops _ (Profile.profileGen_literalLoops ..)
  | box _ _ _ _ => exact Term.guard_literalLoops _

/-- A box traversal adds one literal-bound loop per descriptor and sequences
the repeated one-copy factor actions without any data-dependent trip counts. -/
theorem sweep_literalLoops (body : FactorBody) (bs : List BoxBlock) (start : ℕ)
    (hb : ∀ f j off i, (body f j off i).LiteralLoops) : (sweep body bs start).LiteralLoops := by
  induction bs generalizing start with
  | nil => trivial
  | cons b bs ih => exact ⟨loopLit _ (seqMap _ _ (fun _ => hb ..)), ih _⟩

private theorem gadgetLit (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).LiteralLoops := by
  apply localFlags_literalLoops
  exact ⟨initLit .., sweep_literalLoops _ _ _ (fun _ _ _ _ => stepLit ..),
    loopLit _ ⟨Term.guard_literalLoops _,Term.guard_literalLoops _⟩⟩

/-- Every loop in the actual sparse generator, including all box scans and
both branches of each count check, has a literal repetition count. -/
theorem Directory.program_literalLoops (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).LiteralLoops :=
  ⟨loopLit _ trivial, seqMap _ _ (recordLit D.boxes),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => ⟨Term.guard_literalLoops _,Term.emit_literalLoops _ _,trivial⟩),
    sweep_literalLoops _ _ _ (fun _ _ _ _ => Term.guard_literalLoops _),
    seqMap _ _ (fun z => gadgetLit D z.2 z.1)⟩

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryRuntime
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro CellMacro.Generator

private theorem field_scale (D : Directory) (p M E : ℕ)
    (h : D.CompactFields p (4*(M+E+1)^3)) :
    (D.program p).field ≤ (10000*6^3)*(M+E+1)^9 := by
  let x := M+E+1
  have h1 : 1 ≤ x^3 := Nat.one_le_pow _ _ (by dsimp [x]; omega)
  have hu : 4*x^3+2 ≤ 6*x^3 := by omega
  apply (D.program_field_le p h).trans
  calc 10000*(4*x^3+2)^3 ≤ 10000*(6*x^3)^3 := by gcongr
       _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm

private theorem trip_product (a p x : ℕ) :
    (a*x^9)^3*(p*x^2) = a^3*p*x^29 := by ring

private theorem runtime_product (a b x l : ℕ) :
    1000*(a*(x^2*l))*(b*x^30) = (1000*a*b)*x^32*l := by ring

/-- A fixed power of the binary input width bounds all expression calls. The physical
local load and delivered bits enter with degree at most 32, including private loop scans
and signed interpretation. -/
theorem directory_runtime_polynomial (A : ℕ) :
    ∃ C k : ℕ, 0 < k ∧ ∀ n M E p : ℕ, M ≤ n → E ≤ n → ∀ D : Directory,
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      generatedWork (D.program p) ≤ C*(M+E+1)^32*(n.size+1)^k := by
  let f := 10000*6^3
  let g := f*2^9
  obtain ⟨T,k,_,hk,vis⟩ := visitClock_polynomial_fields 8 3 2 g 9 g 9
  obtain ⟨P,_,syntaxBound⟩ := uniform_program_input_size A
  let V := P+T+7*(g.size+9)+4
  let W := 30000*6^10
  let Z := (f+2)^3*P+W
  refine ⟨1000*V*Z+7*W+3,k,hk,fun n M E p hMn hEn D st hf hr hg => ?_⟩
  let s := D.program p
  let x := M+E+1
  let L := n.size+1
  have hx : 1 ≤ x := by dsimp [x]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have powx (j : ℕ) : 1 ≤ x^j := Nat.one_le_pow j x hx
  have powL : 1 ≤ L^k := Nat.one_le_pow k L hL
  have Lk : L ≤ L^k := by simpa only [pow_one] using Nat.pow_le_pow_right hL hk
  have hfield : s.field ≤ f*x^9 := field_scale D p M E hf
  have hglobal : s.field ≤ g*(n+2)^9 := by
    apply hfield.trans
    have hx' : x ≤ 2*(n+2) := by dsimp [x]; omega
    calc f*x^9 ≤ f*(2*(n+2))^9 := by gcongr
         _ = _ := by rw [mul_pow]; exact (Nat.mul_assoc ..).symm
  have hsize : s.field.size ≤ (g.size+9)*L := by
    have hh := size_of_polynomial_field hglobal
    change s.field.size ≤ g.size+9*L at hh
    rw [Nat.add_mul]
    exact hh.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hL) _)
  have hvisit : (visitClock 8 3).eval (visitWidth s.field s.field s.lexical) ≤ T*L^k := by
    apply ((visitClock 8 3).monotone ?_).trans (vis n s.field s.field hglobal hglobal)
    have hh := D.program_lexical_le p
    change 1+s.field.size+s.field.size+s.lexical ≤ 1+s.field.size+s.field.size+2
    exact Nat.add_le_add_left hh _
  obtain ⟨hm,hs⟩ := syntaxBound n M E p D hMn hEn st hf
  have hxM : M+1 ≤ x := by dsimp [x]; omega
  have hmass : s.mass ≤ P*x^2 := hm.trans (by gcongr)
  let t := x^2*L^k
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le (powx 2) powL
  have hLt : L^k ≤ t := by dsimp [t]; exact Nat.le_mul_of_pos_left _ (powx 2)
  have hser : (serialized 8 s).length ≤ P*t := hs.trans (by dsimp [t]; rw [← Nat.mul_assoc]; gcongr)
  have hvt := hvisit.trans (Nat.mul_le_mul_left T hLt)
  have hst := hsize.trans (Nat.mul_le_mul_left _ (Lk.trans hLt))
  have hunit : visitSize 8 3 s.field s.lexical (serialized 8 s).length ≤ V*t := by
    dsimp only [visitSize,V]
    simp only [Nat.add_mul,Nat.mul_assoc] at hst ⊢
    omega
  have hu : 4*x^3+2 ≤ 6*x^3 := by have := powx 3; omega
  have he : work s [] ≤ W*x^30 := by
    apply (D.program_work_polynomial p [] _ hf hr hg).trans
    calc 30000*(4*x^3+2)^10 ≤ 30000*(6*x^3)^10 := by gcongr
         _ = _ := by rw [mul_pow,← pow_mul]; exact (Nat.mul_assoc ..).symm
  have hf' : s.field+2 ≤ (f+2)*x^9 := by rw [Nat.add_mul]; have := powx 9; omega
  have htrip : (s.field+2)^3*s.mass ≤ (f+2)^3*P*x^30 := by
    calc _ ≤ ((f+2)*x^9)^3*(P*x^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hf' 3) hmass
         _ = (f+2)^3*P*x^29 := trip_product (f+2) P x
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (show 29 ≤ 30 by decide))
  have hchildren : (s.field+2)^3*s.mass+work s [] ≤ Z*x^30 := by
    rw [show Z*x^30 = (f+2)^3*P*x^30 + W*x^30 from Nat.add_mul ..]
    exact Nat.add_le_add htrip he
  have hscan := scanCost_le s 8 3 (D.program_fitsDepth p) (D.program_literalLoops p)
  have hrun : scanCost (jobs (clocks 8) 8 s []) ≤ (1000*V*Z)*x^32*L^k := by
    apply hscan.trans
    calc 1000*visitSize 8 3 s.field s.lexical (serialized 8 s).length*
          ((s.field+2)^3*s.mass+work s []) ≤ 1000*(V*t)*(Z*x^30) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hunit) hchildren
         _ = _ := runtime_product V Z x (L^k)
  let u := x^32*L^k
  have huu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (powx 32) powL
  have he' : work s [] ≤ W*u := he.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hx
    (show 30 ≤ 32 by decide)).trans (Nat.le_mul_of_pos_right _ powL)))
  have hb : budget (s.expand []) ≤ 5*work s []+2 := budget_le _
  change scanCost (jobs (clocks 8) 8 s []) + (2*work s []+1) + budget (s.expand []) ≤
    (1000*V*Z+7*W+3)*x^32*L^k
  rw [Nat.mul_assoc,show x^32*L^k = u from rfl,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7]
  rw [Nat.mul_assoc _ (x^32) (L^k)] at hrun
  change _ ≤ 1000*V*Z*u at hrun
  omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketInputSize
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open CellMacro.Generator RationalHitting.StackLanguage

private theorem flatMap_le {α β : Type} (xs : List α) (f : α → List β) (w : α → ℕ) (C : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ C*w x) : (xs.flatMap f).length ≤ C*(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem record_length_le (r : Record) : (record r).length ≤ r.guardMassBound := by
  cases r with
  | zero c l p | equal c l p q | box id b c stride => simp [record,port,Record.guardMassBound]
  | profile c p w hist rs =>
    have hr := flatMap_le rs route (fun _ => 1) 8 (fun _ _ => le_rfl)
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at hr
    simp only [record,Record.guardMassBound,port,vector,fieldList,List.length_cons,List.length_append,List.length_nil]
    nlinarith [Nat.zero_le (w*hist.length),Nat.zero_le (w*rs.length)]

private theorem boxes_words_le (bs : List (List Factor)) :
    (bs.flatMap (fieldList factor)).length ≤
      bs.length + 5*(bs.map fun fs => (fs.map Factor.staticMass).sum).sum := by
  induction bs with
  | nil => simp
  | cons fs bs ih =>
    have h := flatMap_le fs factor Factor.staticMass 5 (fun f _ => factor_length_le f)
    simp only [List.flatMap_cons,List.length_append,fieldList,List.length_cons,List.map_cons,List.sum_cons] at ⊢
    omega

private theorem reports_words (reports : List (List ℕ)) :
    (reports.flatMap vector).length = reports.length + (reports.map List.length).sum := by
  induction reports with
  | nil => rfl
  | cons bs r ih => simp [vector,ih]; omega

/-- Number of transported scalar fields; all emitted private factors and public rows
are charged directly to the input that contains them. -/
theorem words_length_le (D : Directory) (p : ℕ) : (words D p).length ≤
    5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 := by
  have hb := boxes_words_le D.boxes
  have hr := flatMap_le D.records record Record.guardMassBound 1 (fun r _ => by simpa using record_length_le r)
  simp only [Nat.one_mul] at hr
  simp only [words,fieldList,List.length_append,List.length_cons,List.length_nil,
    storedMass,Directory.recordMass,Directory.reportWidth,reports_words]
  omega

/-- Bounding all stored one-copy factors and the public rows bounds the number
of transported scalars quadratically in the local load scale. -/
theorem words_length_from_static (D : Directory) (p : ℕ) {A M : ℕ}
    (hstatic : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) :
    (words D p).length ≤ (8*A+4)*(M+1)^2 := by
  let X := M+1
  have hX : 1 ≤ X := by dsimp [X]; omega
  have hX2 : X ≤ X^2 := by simpa [pow_two] using Nat.mul_le_mul_left X hX
  have hr := hstatic.records
  have hd := hstatic.digits
  have hl := hstatic.reports.trans (Nat.mul_le_mul_left A hX2)
  have hw : 5*storedMass D + D.recordMass + D.reportWidth + D.reportedCounts.length + 4 ≤
      (8*A+4)*X^2 := by
    change storedMass D ≤ A*X^2 at hstore
    change D.recordMass ≤ A*X^2 at hr
    change D.reportWidth ≤ A*X^2 at hd
    nlinarith only [hstore,hr,hd,hl,hX2,hX]
  exact (words_length_le D p).trans hw

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Filter Packing TeamScales Crossing
open scoped Classical

variable (I : Type) [Fintype I] [Nonempty I]

private theorem eventually_blockWidth (e : ℝ) (he : 1/10 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      blockWidth (r*n) V ≤ width n e := by
  let F := CoverScale.factor I
  have hF : 0 < (F : ℝ) := by exact_mod_cast (zero_lt_one.trans (CoverScale.one_lt_factor I))
  have hslack := eventually_le_rounded_width he (by linarith) (show (0 : ℝ) < 1 by norm_num) (F : ℝ)
  have hbase := eventually_rpow_gap (show (0 : ℝ) < 9/10 by norm_num) (CoverScale.sites I 1 : ℝ)
  filter_upwards [hslack,hbase,eventually_ge_atTop 1] with n hw hb hn
  simp only [one_mul] at hw
  simp only [Real.rpow_zero,mul_one] at hb
  intro r hr V
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb' := hb.trans (le_mul_of_one_le_left (Real.rpow_nonneg hn'.le _) hr')
  have hv := (CoverScale.initial_sites I hb').1
  change (r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F < (V : ℝ) at hv
  have hV : 0 < V := Fintype.card_pos
  apply (ceilDiv_le_iff_le_mul hV).mpr
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_mul]
  calc
    (r : ℝ)*n = ((r : ℝ)*(n : ℝ)^(9/10 : ℝ)/F) * ((F : ℝ)*(n : ℝ)^(1/10 : ℝ)) := by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      field_simp
      rw [← Real.rpow_add hn']
      norm_num
    _ ≤ (V : ℝ)*(width n e : ℝ) := mul_le_mul hv.le hw (by positivity) (by positivity)

/-- Uniform site-block hypotheses for the exact ceiling allocation, for either
all processor slots or any positive retained prefix no larger than `r*n`. -/
theorem eventually_block_fields {α τ : ℝ} {K : ℕ} (hα : 0 < α) (hα' : α < 1/1000)
    (hτ : 0 ≤ τ) (hτ' : τ < α/100) (hK : 1 ≤ K) (fan : τ * Real.logb 2 K ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → ∀ slots : ℕ, 0 < slots → slots ≤ r*n →
      let V := CoverScale.sites I (CoverScale.initialDepth I r n)
      let g := blockWidth slots V
      0 < g ∧ slots ≤ V*g ∧ g ≤ literal α n ∧ g ≤ link (τ/5) (teams α τ K n) n := by
  have hlit := eventually_blockWidth I (1-α/3) (by linarith)
  have hext := eventually_blockWidth I (1-τ/5-2*α) (by linarith)
  have ht := eventually_many_teams hα τ hK 1
  filter_upwards [hlit,hext,ht,eventually_ge_atTop 1] with n h₁ h₂ ht hn
  intro r hr slots hs hslots V g
  have hv : 0 < V := Fintype.card_pos
  have hroom : slots ≤ V*g := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hg : 0 < g := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,mul_zero] at hroom
    omega
  have htotal : r*n ≤ V*blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mp le_rfl
  have hmono : g ≤ blockWidth (r*n) V := (ceilDiv_le_iff_le_mul hv).mpr (hslots.trans htotal)
  refine ⟨hg,hroom,hmono.trans (h₁ r hr),?_⟩
  exact hmono.trans ((h₂ r hr).trans (link_lower hn ht (teams_le hK hn hτ fan)))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open Filter TeamScales CellMacro CellMacro.Generator RoutingISA

private theorem width_le_input {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≤ 1) :
    width n a ≤ n := by
  have h := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) ha)
  simpa only [width,Real.rpow_one,Nat.floor_natCast] using h

/-- Space and time at the actual word interface for a cell with the given local load.
Any additional private translation uses its own measured clock in this statement. -/
theorem eventually_compiled_load_log (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ D : Directory, D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      ∀ (payload : List Bool) (extra : ℕ),
      payload.length ≤ B*((M+1)^2+E+1)*(logWidth r n+1)^j →
      extra ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w payload).length ≤ width n (1/2) ∧
      2*(3*((CompactFrame.pack w payload).length*w) + generatedWork (D.program p)+extra) ≤ n^25 := by
  obtain ⟨C,k,_,runtime⟩ := directory_runtime_polynomial A
  obtain ⟨ω,hω,room⟩ := eventually_private_budget (max k j)
  refine ⟨ω,hω,?_⟩
  filter_upwards [room (B+C),eventually_ge_atTop 1] with n budget hn
  intro r M E w p hr hrω hM hE hw hwn D st hf hc hg payload extra hlen he
  have hmn := hM.trans (width_le_input hn (by norm_num))
  have hen := hE.trans (width_le_input hn (by norm_num))
  have run := runtime n M E p hmn hen D st hf hc hg
  let L := (logWidth r n+1)^(max k j)
  have hp (d : ℕ) (hd : d ≤ max k j) : (n.size+1)^d ≤ L :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ (size_le_logWidth n r hr)) d).trans
      (Nat.pow_le_pow_right (by omega) hd)
  have hsmall : (logWidth r n+1)^j ≤ L := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hbig := hp k (le_max_left ..)
  have hpre := hlen.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right B C)) hsmall)
  let T := (M+E+1)^96*L
  have hclock : generatedWork (D.program p) ≤ C*T := by
    rw [show C*T = C*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact run.trans (Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by omega) (by decide))) hbig)
  have hmore : extra ≤ B*T := by
    rw [show B*T = B*(M+E+1)^96*L from (Nat.mul_assoc ..).symm]
    exact he.trans (Nat.mul_le_mul_left _ hsmall)
  have hwork : generatedWork (D.program p)+extra ≤ (B+C)*(M+E+1)^96*L := by
    rw [Nat.mul_assoc,Nat.add_mul]
    change _ ≤ B*T+C*T; omega
  obtain ⟨hq,ht⟩ := budget r M E w hr hrω hM hE hw hwn payload _ hpre hwork
  exact ⟨hq,by simpa only [Nat.add_assoc] using ht⟩

end CellSparse

namespace RoutingISA.CompactMachine

open Filter TeamScales CellSparse CellMacro CellMacro.Generator

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketPhysical
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open Filter TeamScales CellSparse CellMacro CellMacro.Generator RationalHitting.StackLanguage

/-- Translation and boundary injection add an exact term to the private validation work. -/
theorem packet_work (d : Directory) (p t : ℕ) (ext : List Bool) :
    let s := d.program p
    let metadata := Packet.bits d p
    let ops := (CompactMachine.withExternal ext s).expand []
    generationCost 8 metadata ext s t + (2*(stream ops).length+1) + budget ops =
      generatedWork s + (t+14*metadata.length+12*ext.length+22) := by
  dsimp only
  obtain ⟨hs,hb⟩ := CompactMachine.byteCosts_withExternal ext (d.program p) []
  rw [hs,hb]
  unfold generationCost generatedWork CellSparse.work
  omega

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketBitWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open RationalHitting.StackLanguage

/-- Each raw numeric field costs at most four bits per binary digit plus four framing
bits. The packet is delimited once before the external Boolean assignment. -/
theorem input_length_of_width (D : Directory) (p : ℕ) (ext : List Bool) {W L : ℕ}
    (hw : (words D p).length ≤ W) (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ W*(4*L+4) + 1 + ext.length := by
  have hb : (bits D p).length ≤ W*(2*L+2) :=
    (OAI.Computability.BorderVNP.CellSparse.Packet.scalar_records_le _ width).trans (Nat.mul_le_mul_right _ hw)
  rw [input, List.length_append, codeWord_length]
  calc
    _ ≤ 2*(W*(2*L+2)) + 1 + ext.length := by omega
    _ = _ := by ring

/-- The one-copy syntax weights determine the word count independently of the numerical
values of global gadget IDs and raw pointers. Only their actual binary width is charged. -/
theorem input_length_from_static (D : Directory) (p : ℕ) (ext : List Bool) {A M L : ℕ}
    (hs : D.StaticBounds A M) (hb : storedMass D ≤ A*(M+1)^2)
    (width : ∀ x ∈ words D p, x.size ≤ L) :
    (input D p ext).length ≤ (8*A+4)*(M+1)^2*(4*L+4) + 1 + ext.length :=
  input_length_of_width D p ext (words_length_from_static D p hs hb) width

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorRestore
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior.Private

open CellSparse.Packet.Native CellMacro.Generator VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

/-- The private clock is polynomial in the expanded local size. Positive-width
fragments ensure even a list of many tiny pieces fits the same local bound. -/
theorem restore_cost_le (width pos : ℕ) (tail : List Bool) (spans : List Span)
    (ordered : Ordered width pos spans) (positive : ∀ s ∈ spans, 0<s.bits.length) :
    cost width tail pos spans+2*(expand width tail pos spans).length+1 ≤ 100*(width+tail.length+1)^3 := by
  have calcCost {p : ℕ} (ss : List Span) (h : Ordered width p ss) (posBits : ∀ s ∈ ss, 0<s.bits.length) :
      cost width tail p ss ≤ 45*(width+1)^2*(width-p+1)+2*tail.length+3 := by
    induction ss generalizing p with
    | nil =>
      have le := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sub_le width p) 1) 2
      have hi : 45*(width+1)^2 ≤ 45*(width+1)^2*(width-p+1) := Nat.le_mul_of_pos_right _ (by omega)
      dsimp [cost]; omega
    | cons s ss ih =>
      have start := h.1
      have stop := expand_length [] ss h.2
      simp only [List.length_nil,Nat.add_zero] at stop
      have used : s.stop ≤ width := by omega
      have t := ih h.2 (fun a ha => posBits a (List.mem_cons_of_mem _ ha))
      have length : s.bits.length ≤ width := by unfold Span.stop at used; omega
      have next : p < s.stop := by
        have := posBits s List.mem_cons_self
        unfold Span.stop; omega
      have step : width-s.stop+1+1 ≤ width-p+1 := by omega
      have slot := Nat.mul_le_mul_left (45*(width+1)^2) step
      rw [Nat.mul_succ] at slot
      have startWidth : s.start ≤ width := (Nat.le_add_right s.start s.bits.length).trans used
      have gap := Nat.pow_le_pow_left (Nat.add_le_add_right ((Nat.sub_le s.start p).trans startWidth) 1) 2
      have widthSq : width+1 ≤ (width+1)^2 := Nat.le_self_pow (by decide) _
      dsimp only [cost]
      omega
  have bound := calcCost spans ordered positive
  have len := expand_length tail spans ordered
  have cub := Nat.mul_le_mul_left (45*(width+1)^2) (Nat.add_le_add_right (Nat.sub_le width pos) 1)
  have mono := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right width tail.length) 1) 3
  have size : width+tail.length+1 ≤ (width+tail.length+1)^3 := Nat.le_self_pow (by decide) _
  rw [show 45*(width+1)^2*(width+1)=45*(width+1)^3 from by ring] at cub
  omega

end RoutingISA.SparseExterior.Private

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenStageSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Cover Finset
open scoped Classical

universe u v

namespace Levels

variable {b : ℕ} (word : Fin b → ℕ)

/-- The exact input-output quotient equation for each finite stage. -/
theorem step (terminal last : ℕ) (i : Fin b) :
    level word terminal last i.val + 1 = (level word terminal last (i.val+1) + 1) + 2*word i := by
  unfold level
  rw [remaining_step]
  omega

/-- At the initial pack the scheduled depth is the final depth plus the entire drop. -/
theorem start (terminal last : ℕ) : level word terminal last 0 = terminal + totalDrop word last := by
  simp [level,totalDrop,remaining,Nat.add_assoc]

/-- Every output level is at least the final rounded level. -/
theorem terminal_le (terminal last j : ℕ) : terminal ≤ level word terminal last j := by
  unfold level; omega

/-- Every intermediate level is at most the starting level. -/
theorem le_start (terminal last j : ℕ) : level word terminal last j ≤ level word terminal last 0 := by
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro i _
  simp only [Nat.zero_le,ite_true]
  split_ifs <;> omega

end Levels
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicScheduleLevels
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Adaptive Cover Packing TeamScales Filter
open scoped Classical

variable {rounds : ℕ} (word : Fin rounds → ℕ) (last : ℕ)

/-- At the actual rounded initial depth, all seed levels fit the initial
quotient. Every executed node has a positive auxiliary depth, satisfies its
fixed decoding cutoff, and uses the high input prescribed by the stage path. -/
theorem eventually_schedule_levels (I : Type*) [Fintype I] [Nonempty I] (cut : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ)
    (hg : τ*Real.logb 2 ((CoverScale.factor I : ℝ)^Levels.totalDrop word last) ≤ α/10)
    (hα : α/10 < 9/10) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let start := CoverScale.initialDepth I r n
      (∀ t j, seedDepth word last start t j ≤ start+1) ∧
      ∀ t < epochs τ n, ∀ j : Fin rounds,
        ∃ d : ℕ, 1 ≤ d ∧ d+2*word j = seedDepth word last start t j ∧
          cut ≤ d+2*word j+2*word j ∧
          d+2*word j+2*word j = Levels.level word (terminalDepth word last start t) last j.val+1 := by
  let loss := Levels.totalDrop word last
  let bound := max loss (cut+2*Finset.univ.sup word)
  filter_upwards [CoverScale.eventually_depths I loss bound hτ hg hα] with n depth
  intro r hr start
  obtain ⟨hfloor,hstart,_,_,_⟩ := depth r hr
  change bound+1 ≤ start-loss*epochs τ n at hfloor
  change (start-loss*epochs τ n)+loss*epochs τ n = start at hstart
  have hls : loss ≤ start := (le_max_left _ _ : loss ≤ bound).trans (by omega)
  constructor
  · intro t j
    have once : loss ≤ loss*(t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    have boundHigh : terminalDepth word last start t+loss ≤ start := by
      change start-loss*(t+1)+loss ≤ start
      omega
    have atStart := Levels.le_start word (terminalDepth word last start t) last (j.val+1)
    rw [Levels.start] at atStart
    exact Nat.succ_le_succ (atStart.trans boundHigh)
  · intro t ht j
    have used := Nat.mul_le_mul_left loss (show t+1 ≤ epochs τ n by omega)
    have terminal : bound+1 ≤ terminalDepth word last start t := by
      change bound+1 ≤ start-loss*(t+1)
      omega
    have wordCap := Finset.le_sup (f := word) (Finset.mem_univ j)
    have floorCap : cut+2*word j ≤ bound :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 wordCap) cut).trans (le_max_right _ _)
    have low := Levels.terminal_le word (terminalDepth word last start t) last (j.val+1)
    have step := Levels.step word (terminalDepth word last start t) last j
    let s := seedDepth word last start t j
    change _ = s+2*word j at step
    have good : cut+2*word j+1 ≤ s := by
      change _ ≤ Levels.level word (terminalDepth word last start t) last (j.val+1)+1
      omega
    exact ⟨s-2*word j,by omega,by omega,by omega,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CoverDeckPackWidth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckCandidate

/-- The public word length is at most twelve times the logarithm of its
ordinary layout parameters. -/
theorem packWidth_le (n P k H : ℕ) : packWidth n P k H ≤ 12*Nat.clog 2 (n+P+k+H+2) := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 12

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicPaddedWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing TeamScales Filter Finset
open scoped Classical

/-- The ordinary address logarithm of §7 equals the binary ceiling logarithm. -/
theorem public_logWidth (n r : ℕ) : logWidth r n = Nat.clog 2 (2*n*r) := by
  unfold logWidth
  rw [← Real.natCeil_logb_natCast]
  norm_cast

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- For all large lengths and all team sizes, the true static row-name range
is at most the ordinary processor address range. The fixed extra constant
for the initial grid is absorbed before any team size is selected. -/
theorem eventually_row_names {fan : ℕ} (hf : 1 ≤ fan) (rounds extra bins : ℕ)
    {α τ : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ)
    (hg : τ * Real.logb 2 (epochFactor e fan rounds extra bins) ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ (V : ℕ) (seeds : ℕ → ℕ → ℕ) (initial : Shape),
      (∀ t j, seeds t j ≤ V*bins) →
      (initial.volume V : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ)) →
      ∀ t < epochs τ n, ∀ j < rounds,
        let old := epochRows e fan rounds extra seeds initial t
        let rows := (combineRows e fan (seeds t) (old.subdivide extra) j).parallel fan
        rows.volume V ≤ r*n := by
  let G := epochFactor e fan rounds extra bins
  have tend := (tendsto_rpow_atTop (show 0 < (1/20:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,tend.eventually_ge_atTop A] with n hn hA
  intro r V seeds initial hs hi t ht j hj old rows
  have cap : (rows.volume V : ℝ) ≤ (G : ℝ)^epochs τ n * initial.volume V := by
    exact_mod_cast joinedRows_le e hf rounds extra V bins seeds hs initial ht hj
  have hG := epoch_growth_le (by exact_mod_cast epochFactor_pos e hf rounds extra bins : 1 ≤ (G : ℝ)) hn hτ hg
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have he : (n : ℝ)^(α/10) ≤ (n : ℝ)^(1/20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  change A ≤ (n : ℝ)^(1/20 : ℝ) at hA
  have hcap := cap.trans (mul_le_mul (hG.trans he) hi (by positivity) (by positivity))
  have final : (rows.volume V : ℝ) ≤ (r : ℝ)*n := by
    apply hcap.trans
    calc
      _ ≤ (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) := by gcongr
      _ = _ := by
        rw [show (n : ℝ)^(1/20 : ℝ)*((n : ℝ)^(1/20 : ℝ)*(r*(n : ℝ)^(9/10 : ℝ))) =
          r*((n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(1/20 : ℝ)*(n : ℝ)^(9/10 : ℝ)) by ring,
          ←Real.rpow_add hn0,←Real.rpow_add hn0]
        norm_num
  exact_mod_cast final

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicBottomCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Epoch Crossing Packing DeckGrid GridPlacement
open scoped Classical

variable {q D z leaves copies s hops : ℕ} {P : Type} {bits : P → ℕ}

/-- The repeated bottom bundle has a fixed number of public rows per tile. -/
theorem grid_volume {tiles : ℕ} (ht : 1 ≤ tiles) (directions : ℕ) :
    (gridShape tiles directions).volume tiles ≤ (directions+3)*tiles := by
  simp only [gridShape,Shape.volume]
  nlinarith

variable (position : (Fin q → Deck (z+1)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (input : P ≃ Fin leaves) (order : Fin (Fintype.card (Fin q → Deck (z+1))) ≃ (Fin q → Deck (z+1)))

variable {I : Type} [Fintype I] (enum : Fin q ≃ I)

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicWordRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open Cover Cover.AddressCircuit Epoch TeamScales PublicSegments PublicPopulation
open scoped Classical

/-- The same three-address word also holds both successor pointer arrays,
including the seed and band rectangles reserved at this very stage. -/
theorem successorPointers_fit {D m : ℕ} {K : Type*} [Field K] (e : Crossing.PaidIdentity K D m)
    (s : Shape) (V seeds bins r n : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcap : s.volume V ≤ r*n) (hseeds : seeds ≤ V*bins) (hfixed : sewFactor e bins ≤ n) :
    StaticRows.siteCapacity e s.sites seeds ≤ 2^(3*logWidth r n) ∧
      StaticRows.edgeCapacity e s.edges seeds ≤ 2^(3*logWidth r n) := by
  let U := 2*n*r
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hsu : s.volume V ≤ U := hcap.trans (by dsimp [U]; nlinarith)
  have cap : (s.sew e seeds).volume V ≤ U^2 :=
    (Shape.sew_volume e s bins V seeds hseeds).trans ((Nat.mul_le_mul (hfixed.trans hnu) hsu).trans_eq (sq U).symm)
  have cube : U^2 ≤ 2^(3*logWidth r n) := by
    rw [public_logWidth, mul_comm 3 _,pow_mul]
    exact (Nat.pow_le_pow_right hU (by decide : 2 ≤ 3)).trans
      (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) 3)
  have ht := cap.trans cube
  change StaticRows.siteCapacity e s.sites seeds + StaticRows.edgeCapacity e s.edges seeds + V + 1 ≤ _ at ht
  omega

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedGridWidthBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridPlacement

open CoverScale TeamScales
open scoped Classical

private theorem block_product_le (n V : ℕ) :
    V * blockWidth n V ≤ n + V := by
  unfold blockWidth
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (by omega)

/-- The depth of a stable product deck with at most the physical slot
budget is bounded by the actual machine address width. -/
theorem depth_le_logWidth (I : Type) [Fintype I] [Nonempty I] {d r n : ℕ}
    (hv : sites I (d+1) ≤ r*n) : d ≤ logWidth r n := by
  have hpow : 2^d ≤ sites I (d+1) := by
    rw [sites_stable]
    have hv1 : 0 < sites I 1 := Fintype.card_pos
    exact (Nat.pow_le_pow_left (one_lt_factor I) _).trans (Nat.le_mul_of_pos_right _ hv1)
  rw [Shortening.PublicCapacity.public_logWidth]
  exact (Nat.le_log_of_pow_le (by decide) hpow).trans ((Nat.log_le_clog 2 _).trans
    (Nat.clog_mono_right _ (hv.trans (by nlinarith))))

/-- Every site and uniform Cayley channel, with the rounded block widths and
the actual integral congestion bound used by the public routing. The bound
is independent of the private routing choices and of the team size. -/
theorem grid_width_budget_with_factor (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ C : ℝ} (hC : 1 ≤ C)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ C * volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * (C * volume τ r n) * (logWidth r n : ℝ)^3 := by
  let V := sites I (d+1)
  let L := logWidth r n
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hL : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    exact (show 1 = Nat.clog 2 2 by decide).le.trans h
  have hV : V ≤ r*n := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    apply hsite.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num : (9/10:ℝ) ≤ 1))
  have hslots : ((r*n : ℕ) : ℝ) ≤ volume τ r n := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa using (Real.rpow_le_rpow_of_exponent_le hn' (by linarith : 1 ≤ 1+τ/20))
  have hbudget : volume τ r n ≤ C * volume τ r n :=
    le_mul_of_one_le_left ((Nat.cast_nonneg (r*n)).trans hslots) hC
  have hd : d ≤ L := depth_le_logWidth I hV
  have hc : Nat.clog 2 V ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact Nat.clog_mono_right 2 (hV.trans (by nlinarith))
  have hh : q*(1+3*d^3)+1 ≤ (4*q+1)*L^3 := by
    have hp := Nat.pow_le_pow_left hd 3
    have hp' : 1 ≤ L^3 := Nat.one_le_pow _ _ hL
    nlinarith [Nat.mul_le_mul_left q hp,Nat.mul_le_mul_left q hp']
  have endp : V * endpointBudget (r*n) s V ≤ 3*(r*n+s+2*V) := by
    unfold endpointBudget
    have h1 := block_product_le (r*n) V
    have h2 := block_product_le s V
    nlinarith
  have hlog : L ≤ L^3 := by nlinarith [Nat.one_le_pow 2 L hL,Nat.mul_le_mul_left L (Nat.one_le_pow 2 L hL)]
  have hcount : Fintype.card (I → Cover.Deck (d+2)) = V := by
    unfold V sites
    simp only [← Nat.card_eq_fintype_card]
  let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
  have hraw : V*H ≤ (24*(r*n+s+2*V)*(4*q+1)+V)*L^3 := by
    unfold H cableWidth
    rw [hcount]
    calc
      _ = 8*(V*endpointBudget (r*n) s V)*(q*(1+3*d^3)+1) + V*Nat.clog 2 V := by ring
      _ ≤ 8*(3*(r*n+s+2*V))*((4*q+1)*L^3) + V*L^3 := by
        gcongr; exact hc.trans hlog
      _ = _ := by ring
  have hv' : (V : ℝ) ≤ volume τ r n := (Nat.cast_le.mpr hV).trans hslots
  have hraw' : (V : ℝ)*H ≤ (24*((r*n : ℕ)+s+2*(V : ℝ))*(4*q+1)+V)*(L : ℝ)^3 := by
    exact_mod_cast hraw
  let B := C * volume τ r n
  have hvB : (V : ℝ) ≤ B := hv'.trans hbudget
  apply hraw'.trans
  calc
    _ ≤ (24*(B+B+2*B)*(4*q+1)+B)*(L : ℝ)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add _ hvB
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (add_le_add (hslots.trans hbudget) hs) (mul_le_mul_of_nonneg_left hvB (by norm_num))
    _ = _ := by dsimp only [B]; ring

/-- The unit-volume specialization of the uniform grid bound. -/
theorem grid_width_budget (I : Type) [Fintype I] [Nonempty I] {q d r n s : ℕ} {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hτ : 0 ≤ τ)
    (hsite : (sites I (d+1) : ℝ) ≤ r * (n : ℝ) ^ (9/10 : ℝ)) (hs : (s : ℝ) ≤ volume τ r n) :
    let V := sites I (d+1)
    let H := cableWidth (I → Cover.Deck (d+2)) (endpointBudget (r*n) s V) (q*(1+3*d^3))
    (V : ℝ) * H ≤ (96 * (4*q+1) + 1 : ℝ) * volume τ r n * (logWidth r n : ℝ)^3 := by
  simpa only [one_mul] using
    (grid_width_budget_with_factor I (q := q) (s := s) (C := 1) le_rfl hn hr hτ hsite (by simpa only [one_mul] using hs))

end Packing.GridPlacement

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedResourceRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

/-- The explicit ParseBatch verifier volume obeys the paper's input budget
uniformly over processor counts in the stated subexponential range. -/
theorem eventually_batch_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      (batchVolume n r : ℝ) ≤ volume τ r n := by
  obtain ⟨ω,hω,hpoly⟩ := exists_polylog_budget 3 (show 0 < τ/40 by positivity)
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpoly,eventually_rpow_gap (show τ/40 < τ/20 by linarith) (180000000*64),
    eventually_ge_atTop 1] with n hp hc hn
  intro r hr hmax
  let L := logWidth r n
  have hlen : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have hL : 1 ≤ L := hlen ▸ ((by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith : 2 ≤ 2*n*r)))
  have hlog : Nat.clog 2 (2*n*r)+3 ≤ 4*L := by omega
  have hcube : (((Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ 64*(L:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hlog 3
    rw [mul_pow] at h
    exact_mod_cast h
  have hterm : 180000000*((Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤ (n:ℝ)^(τ/20) := by
    calc
      _ ≤ (180000000*64:ℝ)*(L:ℝ)^3 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp r hr hmax) (by positivity)).trans hc
  unfold batchVolume volume
  push_cast
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_add hn',Real.rpow_one]
  convert! mul_le_mul_of_nonneg_left hterm (show 0 ≤ (r:ℝ)*n by positivity) using 1 <;> push_cast <;> ring

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

/-- Eventual one-copy capacities for the level actually selected from the
initial scale, with no choices depending on the private witness. -/
theorem eventually_seed_capacity (q : ℕ) [NeZero q] {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      (seedChannelWidth n r q depth : ℝ) ≤
        ((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^3 ∧
      GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
      seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  obtain ⟨ω,hω,hbatch⟩ := eventually_batch_volume ht
  refine ⟨ω,hω,?_⟩
  filter_upwards [hbatch,eventually_rpow_gap (show (0:ℝ)<9/10 by norm_num) (sites (Fin q) 1),
    eventually_ge_atTop 1] with n hB hcover hn
  intro r hr hmax depth hd
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hcover' : (sites (Fin q) 1 : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using hcover : (sites (Fin q) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR)
  have h := initial_sites (Fin q) hcover'
  rw [← hd,site_count] at h
  exact ⟨seedChannelWidth_le hn hr ht.le h.2 h.1 (hB r hr hmax),seed_capacity_le ..⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ShortenPublicSelectorWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicCapacity

open TeamScales Cover.AddressCircuit

/-- Numerical range of the actual candidate comparator, including its sorting
pad and the stable-row names passed through its public front end. -/
theorem selector_word_ranges (n r vol P fan H rows sites : ℕ)
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hvol : vol ≤ 2*n*r) (hp : P ≤ 2*n*r)
    (hk : fan ≤ 2*n*r) (hc : H ≤ (2*n*r)^2) (he : rows ≤ 2*n*r) (hv : sites ≤ 2*n*r) :
    let W := 60*logWidth r n
    let T := 2^W
    P < T ∧ H < T ∧ packRunWidth vol P fan H ≤ W ∧ rows ≤ T ∧ sites ≤ T ∧
      W ≤ Nat.clog 2 (T+1) ∧ Nat.clog 2 (T+vol+2)+1 ≤ W+3 := by
  intro W T
  let U := 2*n*r
  let L := logWidth r n
  have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hu1 : 1 ≤ U := by omega
  have usq : U ≤ U^2 := by simpa [sq] using Nat.le_mul_of_pos_right U (by omega : 0 < U)
  have sCap : vol+P+fan+H+2 ≤ U^5 := by
    have five : 5 ≤ U^3 := (by decide : 5 ≤ (2:ℕ)^3).trans (Nat.pow_le_pow_left hU _)
    calc
      _ ≤ 5*U^2 := by change H ≤ U^2 at hc; omega
      _ ≤ U^3*U^2 := Nat.mul_le_mul_right _ five
      _ = _ := (pow_add U 3 2).symm
  have base : U ≤ 2^L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact Nat.le_pow_clog (by decide) _
  have logarithm : Nat.clog 2 (vol+P+fan+H+2) ≤ 5*L := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm,pow_mul]
    exact sCap.trans (Nat.pow_le_pow_left base _)
  have pack : packWidth vol P fan H ≤ W :=
    (packWidth_le _ _ _ _).trans (by change 12*_ ≤ 60*L; omega)
  obtain ⟨pf,hf,run⟩ := packWidth_fits vol P fan H
  have lift : 2^packWidth vol P fan H ≤ T := Nat.pow_le_pow_right (by decide) pack
  have ulim : U ≤ T := base.trans (Nat.pow_le_pow_right (by decide) (by change L ≤ 60*L; omega))
  have pad : W ≤ Nat.clog 2 (T+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (Nat.lt_succ_self T) |>.le
  have depth : Nat.clog 2 (T+vol+2) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    change T+vol+2 ≤ T*4
    omega
  exact ⟨pf.trans_le lift,hf.trans_le lift,run.trans pack,he.trans ulim,hv.trans ulim,pad,by omega⟩

end Shortening.PublicCapacity

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseExteriorBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open Filter TeamScales CellMacro CellMacro.Generator CellSparse
open OAI.Computability.BorderVNP.RoutingISA.TypedBatch (compact_digits small_width)

private theorem spans_size (ss : List Span) (width pos : ℕ) (ordered : Ordered width pos ss) :
    pos+(ss.map (fun s => s.bits.length)).sum ≤ width := by
  induction ss generalizing pos with
  | nil => simpa [Ordered] using ordered
  | cons s ss ih =>
    have h := ih s.stop ordered.2
    have start := ordered.1
    simp only [List.map_cons,List.sum_cons,Span.stop] at h ⊢
    omega

private theorem span_count (ss : List Span) (positive : ∀ s ∈ ss, 0<s.bits.length) :
    ss.length ≤ (ss.map fun s => s.bits.length).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have a := positive s List.mem_cons_self
    have b := ih (fun x hx => positive _ (List.mem_cons_of_mem _ hx))
    simp; omega

/-- Per-cell compact payload, using the binary width of actual gaps and avoiding
an extra factor of the external RAM word width on the square-root probe bound. -/
theorem Field.bytes_le (e : Field) {E L : ℕ} (bound : e.width+e.tail.length ≤ E) (digits : e.width.size ≤ L)
    (ordered : Ordered e.width 0 e.spans) (positive : ∀ s ∈ e.spans, 0<s.bits.length) :
    e.bytes.length ≤ 8*(E+1)*(L+1) := by
  have length := encode_length e.tail e.spans ordered (Nat.lt_size_self e.width)
  have total := spans_size e.spans e.width 0 ordered
  have count := (span_count e.spans positive).trans (by simpa only [Nat.zero_add] using total)
  have product := Nat.mul_le_mul (show 2*e.width.size+4 ≤ 4*(L+1) by omega)
    (show e.spans.length+1 ≤ E+1 by omega)
  have paid : E ≤ (E+1)*(L+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  change (encode e.width e.tail 0 e.spans).length ≤ _
  rw [show 4*(L+1)*(E+1)=4*((E+1)*(L+1)) by ring] at product
  rw [Nat.mul_assoc]
  omega

/-- With the genuine typed-directory compiler and RLE restorer installed,
the same uniform `n^(1/2)` word and `n^25` transition bounds follow from the
local expanded dimensions. This covers arbitrary gap positions and report bits. -/
theorem eventually_private_cell (A T B j H R k : ℕ) :
    ∃ ω : ℝ, 0<ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w p U : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) →
      M ≤ TeamScales.width n (1/5) → E ≤ TeamScales.width n (1/4) → 0<w → w≤n →
      ∀ (D : Directory) (f : Field), f.width+f.tail.length ≤ E → Ordered f.width 0 f.spans →
      (∀ s ∈ f.spans, 0<s.bits.length) →
      D.StaticBounds A M → D.CompactFields p (4*(M+E+1)^3) →
      D.records.length ≤ 4*(M+E+1)^3 → D.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass D ≤ A*(M+1)^2 → Packet.RawFields D p U → U.size+1 ≤ B*(logWidth r n+1)^j →
      (∀ row ∈ D.records, (Packet.record row).length ≤ H) → (∀ fs ∈ D.boxes, ∀ z ∈ fs, z.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*(logWidth r n+1)^k) →
      (CompactFrame.pack w (Packet.input D p f.bytes)).length ≤ TeamScales.width n (1/2) ∧ clock w D p f ≤ n^25 := by
  obtain ⟨K,g,_,_,compile⟩ := CellPrivate.translateClock_physical A T B j 10 1 H R k
  let e := max 1 (max j g)
  let W := B+2
  let P := (8*A+4)*(4*W+4)+9
  let C := K+42*P+140
  obtain ⟨ω,hω,physical⟩ := eventually_compiled_load_log A C e
  refine ⟨ω,hω,?_⟩
  filter_upwards [physical,eventually_ge_atTop 1] with n budget hn
  intro r M E w p U hr batch hM hE hw hwn D f he order positive static compact rec report mass raw rawDigits fmt tabs widths
  let X := M+E+1
  let Y := (M+1)^2+E+1
  let L := logWidth r n+1
  have x1 : 1≤X := by dsimp [X]; omega
  have l1 : 1≤L := by dsimp [L]; omega
  have y1 : 1≤Y := by dsimp [Y]; omega
  have pow1 : 1 ≤ L^e := Nat.one_le_pow _ _ l1
  have powL : L ≤ L^e := by simpa using Nat.pow_le_pow_right l1 (le_max_left 1 (max j g))
  have hJ := Nat.pow_le_pow_right l1 ((le_max_left j g).trans (le_max_right 1 _))
  have hG : L^g ≤ L^e := Nat.pow_le_pow_right l1 ((le_max_right j g).trans (le_max_right 1 _))
  have mn := hM.trans (small_width hn _ (by norm_num))
  have en := hE.trans (small_width hn _ (by norm_num))
  have cubic := compact_digits hr mn en
  have work := compile D p M E U (4*X^3) L l1 static mass raw rawDigits compact (by simpa only [pow_one,X,L] using cubic) fmt tabs widths
  have tr := work.trans (Nat.mul_le_mul (Nat.mul_le_mul_left K (Nat.pow_le_pow_right x1 (show 63≤96 by decide))) hG)
  have scalar (v : ℕ) (hv : v ∈ Packet.words D p) : v.size ≤ W*L^e := by
    have lim := Packet.words_bounded _ _ raw v hv
    rcases max_choice 3 U with h|h
    · rw [h] at lim
      have b : (3:ℕ).size ≤ W := by change 2≤B+2; omega
      exact (Nat.size_le_size lim).trans (b.trans (Nat.le_mul_of_pos_right _ pow1))
    · rw [h] at lim
      exact (Nat.size_le_size lim).trans ((Nat.le_succ _).trans (rawDigits.trans (Nat.mul_le_mul (Nat.le_add_right ..) hJ)))
  have pay := Packet.input_length_from_static D p f.bytes static mass scalar
  have digits : f.width.size ≤ logWidth r n := (Nat.size_le_size ((Nat.le_add_right ..).trans (he.trans en))).trans (size_le_logWidth n r hr)
  have ext := f.bytes_le he digits order positive
  change f.bytes.length ≤ 8*(E+1)*L at ext
  have large : E+1 ≤ Y := by dsimp [Y]; omega
  have pp : (M+1)^2 ≤ Y := by dsimp [Y]; omega
  have p1 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 large) powL
  have pf : 4*(W*L^e)+4 ≤ (4*W+4)*L^e := by rw [Nat.add_mul (4*W) 4, Nat.mul_assoc 4 W]; omega
  have mp := Nat.mul_le_mul (Nat.mul_le_mul_left (8*A+4) pp) pf
  have yz : 1 ≤ Y*L^e := y1.trans (Nat.le_mul_of_pos_right _ pow1)
  have hpay : (Packet.input D p f.bytes).length ≤ P*(Y*L^e) := by
    change _ ≤ (8*A+4)*(M+1)^2*(4*(W*L^e)+4)+1+f.bytes.length at pay
    rw [show (8*A+4)*Y*((4*W+4)*L^e)=(8*A+4)*(4*W+4)*(Y*L^e) by ring] at mp
    have exBound := ext.trans p1
    rw [Nat.mul_assoc 8] at exBound
    dsimp only [P]; rw [Nat.add_mul]; omega
  have sc := Private.restore_cost_le f.width 0 f.tail f.spans order positive
  change f.restoreCost ≤ _ at sc
  have xp := Nat.pow_le_pow_right x1 (show 3≤96 by decide)
  have root : f.width+f.tail.length+1 ≤ X := by dsimp [X]; omega
  have re := sc.trans (Nat.mul_le_mul_left 100 ((Nat.pow_le_pow_left root 3).trans xp))
  have scale := Nat.le_mul_of_pos_right (X^96) pow1
  have yx := (Nat.pow_le_pow_left (show M+1≤X by dsimp [X]; omega) 2).trans (Nat.pow_le_pow_right x1 (by decide : 2≤96))
  have lin : X ≤ X^96 := by simpa using Nat.pow_le_pow_right x1 (by decide : 1≤96)
  have ex : E ≤ X := by dsimp [X]; omega
  have scale1 := x1.trans (lin.trans scale)
  have yg : Y ≤ 3*X^96 := by dsimp [Y]; omega
  have metaBound : (Packet.bits D p).length ≤ (Packet.input D p f.bytes).length := by simp [Packet.input,RationalHitting.StackLanguage.codeWord_length]; omega
  have mt := metaBound.trans (hpay.trans (Nat.mul_le_mul_left P (Nat.mul_le_mul_right (L^e) yg)))
  have length := expand_length f.tail f.spans order
  have dense : f.values.length ≤ E := by change (expand _ _ _ _).length ≤ _; omega
  have paid : f.restoreCost+CellPrivate.translateClock D p+14*(Packet.bits D p).length+12*f.values.length+22 ≤ C*X^96*L^e := by
    have regroup (p x l : ℕ) : p*(3*x*l)=3*(p*(x*l)) := by ring
    rw [regroup] at mt
    rw [Nat.mul_assoc K] at tr
    have combine (k p x l : ℕ) : (k+42*p+140)*x*l=k*(x*l)+42*(p*(x*l))+140*(x*l) := by ring
    rw [show C=K+42*P+140 from rfl,combine]
    omega
  obtain ⟨q,h⟩ := budget r M E w p hr batch hM hE hw hwn D static compact rec report _ _
    (by simpa only [Nat.mul_assoc,L,Y] using hpay.trans (Nat.mul_le_mul_right _ (show P≤C by dsimp [C]; omega))) paid
  refine ⟨q,?_⟩
  dsimp only [clock]
  have eq := CompactPacket.packet_work D p (f.restoreCost+CellPrivate.translateClock D p) f.values
  dsimp only at eq
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalExternalSewResourceScale
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamScales Packing Filter

/-- Even charging all previous public records once for each copy in the
bottom group fits the required public-record exponent. -/
theorem eventually_public_sewn {α τ C : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ) (hC : 1 ≤ C)
    (growth : τ*Real.logb 2 C ≤ α/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) ≤ TeamScales.width n (1/100) := by
  have goal := eventually_le_rounded_width (show α/10+α+α < 1/100 by linarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (5*A)
  filter_upwards [goal,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have he := epoch_growth_le hC hn1 hτ growth
  have hw : (width n α : ℝ) ≤ (n : ℝ)^α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ = (5*A)*(C^(epochs τ n)*(width n α : ℝ)*(width n α : ℝ)) := by ring
    _ ≤ (5*A)*((n : ℝ)^(α/10)*(n : ℝ)^α*(n : ℝ)^α) := by gcongr
    _ = (5*A)*(n : ℝ)^(α/10+α+α) := by rw [Real.rpow_add hn0,Real.rpow_add hn0]
    _ ≤ _ := by simpa only [one_mul] using hn

/-- On the same processor-length regime, the final cost factors for public
and expanded records preserve both rounded thresholds of Proposition 7.2. -/
theorem eventually_sewn_resources {α τ C : ℝ} {K : ℕ} (hα : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (hk : 1 ≤ K) (hteam : τ*Real.logb 2 K ≤ α)
    (hC : 1 ≤ C) (growth : τ*Real.logb 2 C ≤ α/10) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ (oldPublic oldExpanded : ℕ),
      (oldPublic : ℝ) ≤ A*C^(epochs τ n)*width n α →
      (oldExpanded : ℝ) ≤ A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
      5*width n α*oldPublic ≤ TeamScales.width n (1/100) ∧ 7*oldExpanded ≤ TeamScales.width n (1/5) := by
  obtain ⟨ω,hω,resource⟩ := eventually_sparse_resources hα hτ ht hk hteam hC growth d
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [resource (7*A) (by positivity),eventually_public_sewn hα hτ.le hC growth A hA] with n hmass hpub
  intro r hr room pub mass hp hm
  constructor
  · exact_mod_cast (calc
      5*(width n α : ℝ)*(pub : ℝ) ≤ 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) := by gcongr
      _ ≤ _ := hpub)
  · exact_mod_cast (calc
      7*(mass : ℝ) ≤ 7*(A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d) := by gcongr
      _ = _ := by ring
      _ ≤ (TeamScales.width n (1/5) : ℝ) := (hmass r hr room).1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedTapeRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

private theorem seedTape_le (n r q depth H bodyCap A L D : ℕ) (head : H ≤ A*L^D)
    (body : bodyCap ≤ A*(seedChannelWidth n r q depth+1)*L^D) :
    seedDescriptionWidth n r q depth H bodyCap ≤ 9*A*(seedChannelWidth n r q depth+1)*L^D := by
  let C := seedChannelWidth n r q depth
  have cap := (seed_capacity_le n r q depth).2
  change seedSiteCapacity n r q depth ≤ 2*C at cap
  change bodyCap ≤ A*(C+1)*L^D at body
  change H+bodyCap+H*(1+3*seedSiteCapacity n r q depth) ≤ 9*A*(C+1)*L^D
  nlinarith only [head,body,Nat.mul_le_mul_left H (Nat.mul_le_mul_left 3 cap),
    Nat.mul_le_mul_right (6*C) head,Nat.zero_le (A*L^D),Nat.zero_le (A*L^D*C)]

/-- At the actual selected cover level a padded box with a bounded number of word fields
per incident fine factor fits in one processor half-literal. All original bundles'
full strings, including their sidecars, simultaneously fit in the reserved tails.
The same bound supplies the per-site payload used by the expanded record accounting. -/
theorem eventually_seed_tapes {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q D : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      ∀ H bodyCap K : ℕ, H ≤ A*(logWidth r n)^D →
        bodyCap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^D →
        let V := GridHosts.tileCount q depth
        let dB := seedDescriptionWidth n r q depth H bodyCap
        (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^(D+3) ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^(D+3) ∧
        dB ≤ literal α n/2 ∧ K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,hv,tails⟩ := eventually_private_directory_fits hα hα' hτ hτ' (D+3)
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget (D+3) (show 0 < τ/2000 by positivity)
  let ω := min (min u v) w
  refine ⟨ω,lt_min (lt_min hu hv) hw,fun A => ?_⟩
  let C : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := (9*A:ℝ)*(C+1)
  have hB : 0 ≤ B := by dsimp [B,C]; positivity
  refine ⟨B,hB,?_⟩
  have short := eventually_le_rounded_width
    (show 1/10+τ/20+τ/2000 < 1-α/3 by linarith) (show 0 < 1-α/3 by linarith)
    (show (0:ℝ) < 1/2 by norm_num) B
  filter_upwards [seed,tails B hB,poly,short,eventually_ge_atTop 1,
    eventually_rpow_gap (show (0:ℝ) < 9/10 by norm_num) (sites (Fin q) 1)] with n seedN tailN polyN shortN hn coverN
  intro r hr rmax depth hd H bodyCap K head body V dB
  let L := logWidth r n
  let θ := (1/10+τ/20:ℝ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn1
  have hr1 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hLN : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast hLN
  have hθ : 1 ≤ (n:ℝ)^θ := Real.one_le_rpow hn1 (by dsimp [θ]; positivity)
  have hc := (seedN r hr (batch_mono hn ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd).1
  have hc1 : (seedChannelWidth n r q depth:ℝ)+1 ≤ (C+1)*(n:ℝ)^θ*L^3 := by
    have one := one_le_mul_of_one_le_of_one_le hθ (one_le_pow₀ hl (n:=3))
    change (seedChannelWidth n r q depth:ℝ) ≤ C*(n:ℝ)^θ*L^3 at hc
    linarith
  have raw := seedTape_le n r q depth H bodyCap A L D head body
  have sized : (dB:ℝ) ≤ B*(n:ℝ)^θ*L^(D+3) := calc
    _ ≤ (9*A:ℝ)*((seedChannelWidth n r q depth:ℝ)+1)*L^D := by exact_mod_cast raw
    _ ≤ (9*A:ℝ)*((C+1)*(n:ℝ)^θ*L^3)*L^D := by gcongr
    _ = _ := by rw [pow_add]; dsimp [B]; ring
  have cover : (sites (Fin q) 1:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using coverN : (sites (Fin q) 1:ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (by positivity) hr1)
  have hV := (initial_sites (Fin q) cover).2
  rw [←hd] at hV
  have siteEq : sites (Fin q) (depth+1) = V := by
    dsimp only [V,sites,GridHosts.tileCount]
    simp only [← Nat.card_eq_fintype_card]
  rw [siteEq] at hV
  have total : ((V*dB:ℕ):ℝ) ≤ B*volume τ r n*(L:ℝ)^(D+3) := calc
    _ ≤ (r*(n:ℝ)^(9/10:ℝ))*(B*(n:ℝ)^θ*L^(D+3)) := by push_cast; gcongr
    _ = _ := by
      rw [volume, show (1+τ/20:ℝ) = 9/10+θ by dsimp [θ]; ring,Real.rpow_add hn0 (9/10) θ]; ring
  have small := polyN r hr (batch_mono hn (min_le_right _ _) rmax)
  have smallTape : (dB:ℝ) ≤ (1/2:ℝ)*literal α n := calc
    _ ≤ B*(n:ℝ)^θ*(n:ℝ)^(τ/2000) := sized.trans (mul_le_mul_of_nonneg_left small (by positivity))
    _ = B*(n:ℝ)^(θ+τ/2000) := by rw [Real.rpow_add hn0 θ (τ/2000)]; ring
    _ ≤ _ := shortN
  have fit : dB ≤ literal α n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith)
  exact ⟨sized,total,fit,tailN r K V dB hr (batch_mono hn ((min_le_left _ _).trans (min_le_right _ _)) rmax) total⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBoxRate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- The actual padded route budget controls all relative indices in the one-copy body. -/
theorem seedBoxCapacity_le (n r q depth degree : ℕ) :
    seedBoxCapacity n r q depth degree ≤ (11+2*degree)*seedChannelWidth n r q depth := by
  have h := seed_capacity_le n r q depth
  unfold seedBoxCapacity
  nlinarith only [Nat.mul_le_mul_left 5 h.2,h.1]

private theorem box_bounds {n r q depth degree : ℕ} (hn : 8 ≤ n) (hr : 1 ≤ r)
    (cap : seedBoxCapacity n r q depth degree ≤ n) :
    BottomGridBank.bodyBudget (seedBoxCapacity n r q depth degree) ≤
      (4*(1+19*(11+2*degree)))*(seedChannelWidth n r q depth+1)*logWidth r n := by
  let C := seedChannelWidth n r q depth
  let K := seedBoxCapacity n r q depth degree
  let L := logWidth r n
  have bits := (Nat.size_le_size (max_le hn cap)).trans (CellMacro.Generator.size_le_logWidth n r hr)
  have length : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth ..]
    exact (show 1 = Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
  have hcap := seedBoxCapacity_le n r q depth degree
  change K ≤ (11+2*degree)*C at hcap
  have hbase : 1+19*K ≤ (1+19*(11+2*degree))*(C+1) := by nlinarith only [hcap]
  have hbits : 2*(max 8 K).size+2 ≤ 4*L := by change (max 8 K).size ≤ L at bits; omega
  exact (Nat.mul_le_mul hbase hbits).trans_eq (by ring)

/-- Instantiate the original tape rate with the actual length formula for the stored
one-copy Boolean factors and the three-field weighted-occurrence sidecar. Both the
individual two-processor delivery and the simultaneous storage of every original site
hold for one common width fixed solely by the dimensions. -/
theorem eventually_padded_seed_description {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (hτ' : τ < α/100) (q degree headerFactor : ℕ) [NeZero q] :
    ∃ ω B : ℝ, 0 < ω ∧ 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      let H := headerFactor*logWidth r n
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth H (BottomGridBank.bodyBudget cap)
      let V := GridHosts.tileCount q depth
      cap ≤ n ∧ (dB:ℝ) ≤ B*(n:ℝ)^(1/10+τ/20)*(logWidth r n:ℝ)^4 ∧
        ((V*dB : ℕ):ℝ) ≤ B*volume τ r n*(logWidth r n:ℝ)^4 ∧ dB ≤ literal α n/2 ∧
        ∀ K, K^epochs τ n * V * dB ≤ teams α τ K n*r*(literal α n/2) := by
  obtain ⟨u,hu,tapes⟩ := eventually_seed_tapes hα hα' hτ hτ' q 1
  let A := max headerFactor (4*(1+19*(11+2*degree)))
  obtain ⟨B,hB,rates⟩ := tapes A
  obtain ⟨v,hv,seed⟩ := eventually_seed_capacity q hτ
  obtain ⟨w,hw,poly⟩ := exists_polylog_budget 3 (show (0:ℝ)<1/10 by norm_num)
  let ω := min (min u v) w
  let C : ℝ := (11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))
  have hg := eventually_rpow_gap (show 1/10+τ/20+1/10 < (1:ℝ) by linarith) C
  refine ⟨ω,B,lt_min (lt_min hu hv) hw,hB,?_⟩
  filter_upwards [rates,seed,poly,hg,eventually_ge_atTop 8] with n rateN seedN polyN absorb hn
  intro r hr rmax depth hd H cap dB V
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have sm := (seedN r hr (OAI.Computability.BorderVNP.Packing.DeckGrid.batch_mono hn1 ((min_le_left _ _).trans (min_le_right _ _)) rmax) depth hd).1
  have log := polyN r hr (OAI.Computability.BorderVNP.Packing.DeckGrid.batch_mono hn1 (min_le_right _ _) rmax)
  have capBound : cap ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    calc
      (cap:ℝ) ≤ (11+2*(degree:ℝ))*seedChannelWidth n r q depth := by exact_mod_cast seedBoxCapacity_le n r q depth degree
      _ ≤ C*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(1/10:ℝ) := by
        apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ 11+2*(degree:ℝ))).trans
        dsimp only [C]
        calc
          _ = ((11+2*(degree:ℝ))*((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20))*(logWidth r n:ℝ)^3 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left log (by positivity)
      _ = C*(n:ℝ)^(1/10+τ/20+1/10) := by rw [Real.rpow_add hn0 (1/10+τ/20) (1/10)]; ring
      _ ≤ _ := by simpa only [Real.rpow_one] using absorb
  have head : H ≤ A*(logWidth r n)^1 := by
    rw [pow_one]
    exact Nat.mul_le_mul_right _ (le_max_left ..)
  have body : BottomGridBank.bodyBudget cap ≤ A*(seedChannelWidth n r q depth+1)*(logWidth r n)^1 := by
    rw [pow_one]
    exact (box_bounds hn hr capBound).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have run := rateN r hr (OAI.Computability.BorderVNP.Packing.DeckGrid.batch_mono hn1 ((min_le_left _ _).trans (min_le_left _ _)) rmax) depth hd H
    (BottomGridBank.bodyBudget cap)
  have one := run 1 head body
  exact ⟨capBound,one.1,one.2.1,one.2.2.1,fun K => (run K head body).2.2.2⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedSewnCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- Specializing the two sewn resource estimates to the true finite-cover
width and complete one-copy private descriptor, with integral copy, epoch and
cell thresholds. The fixed bound A may include the direction catalog and
the native per-record constants. -/
theorem eventually_seed_sewn_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q degree headerFactor A : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      ∀ BP BE : ℕ, BP ≤ A*b → BE ≤ A*b*(1+H+dB) →
        5*b*(C^T*BP) ≤ TeamScales.width n (1/100) ∧ 7*(C^T*BE) ≤ TeamScales.width n (1/5) ∧ BE ≤ TeamScales.width n (1/5) := by
  obtain ⟨u,hu,hw⟩ := eventually_seed_capacity q hτ
  obtain ⟨v,B,hv,hB,htape⟩ := eventually_padded_seed_description hα hα' hτ ht q degree headerFactor
  have hcr : 1 ≤ (C:ℝ) := by exact_mod_cast hc
  obtain ⟨z,hz,hbud⟩ := eventually_sewn_resources hα' hτ ht hfan fanGrowth hcr growth 4
  let A₁ := (96*(4*(q:ℝ)+1)+1)*factor (Fin q)
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  let A₂ := (A:ℝ)*(1+A₁+B)
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  refine ⟨min u (min v z),lt_min hu (lt_min hv hz),?_⟩
  filter_upwards [hw,htape,hbud A₂ hA₂,eventually_ge_atTop 1] with n hW hT hS hn
  intro r hr room depth level H cap dB b T BP BE hp he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have mono (γ : ℝ) (hγ : min u (min v z) ≤ γ) : (r:ℝ) ≤ 2^((n:ℝ)^γ) :=
    room.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.rpow_le_rpow_of_exponent_le hn' hγ))
  have hH := (hW r hr (mono u (min_le_left ..)) depth level).1
  have hdB := (hT r hr (mono v ((min_le_right ..).trans (min_le_left ..))) depth level).2.1
  let L := (logWidth r n:ℝ)
  let N := (n:ℝ)^(1/10+τ/20)
  have hL : 1 ≤ L := by
    have h := Nat.clog_mono_right 2 (show 2 ≤ 2*n*r by nlinarith)
    change 1 ≤ (logWidth r n:ℝ)
    rw [Shortening.PublicCapacity.public_logWidth n r]
    exact_mod_cast ((by decide : 1 ≤ Nat.clog 2 2).trans h)
  have hN : 1 ≤ N := Real.one_le_rpow hn' (by linarith)
  have hH' : (H:ℝ) ≤ A₁*N*L^4 := hH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 3 ≤ 4)) (by positivity))
  have hdB' : (dB:ℝ) ≤ B*N*L^4 := hdB
  have hsum : (1+H+dB:ℝ) ≤ (1+A₁+B)*(N*L^4) := by
    have h₁ : 1 ≤ N*L^4 := one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hL)
    nlinarith only [hH',hdB',h₁]
  have hA : (A:ℝ) ≤ A₂ := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have pub : ((C^T*BP:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b := by
    push_cast
    have hp' : (BP:ℝ) ≤ A*b := by exact_mod_cast hp
    calc
      _ ≤ (C:ℝ)^T*(A₂*b) := mul_le_mul_of_nonneg_left (hp'.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))) (by positivity)
      _ = _ := by ring
  have mass : ((C^T*BE:ℕ):ℝ) ≤ A₂*(C:ℝ)^T*b*N*L^4 := by
    have he' : (BE:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast he
    push_cast
    calc
      _ ≤ (C:ℝ)^T*((A:ℝ)*b*((1+A₁+B)*(N*L^4))) := by gcongr; exact he'.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = _ := by dsimp [A₂]; ring
  have h := hS r hr (mono z ((min_le_right ..).trans (min_le_right ..))) (C^T*BP) (C^T*BE) pub mass
  refine ⟨h.1,h.2,?_⟩
  have hpow : 0 < C^T := pow_pos (by omega) _
  exact ((Nat.le_mul_of_pos_left BE hpow).trans (Nat.le_mul_of_pos_left _ (by decide : 0<7))).trans h.2

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedBaseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement TeamScales Diagonal.ExternalSew

/-- The fixed geometric direction catalog determines one coefficient for both
initial caps, independently of the amount of private verifier data. -/
theorem baseMass_scale (n r q depth degree copies dB : ℕ) (hc : 0 < copies) :
    let A := seedPublicBase degree + 12 + 810489*(11+2*degree) + (2*degree+1) + 1
    let H := seedChannelWidth n r q depth
    seedPublicBase degree ≤ A*copies ∧
    baseMass degree (seedBoxCapacity n r q depth degree) H copies dB ≤ A*copies*(1+H+dB) := by
  intro A H
  have hk : seedBoxCapacity n r q depth degree ≤ (11+2*degree)*H := seedBoxCapacity_le ..
  let B := seedPublicBase degree+12
  have hB : B ≤ B*copies := Nat.le_mul_of_pos_right _ hc
  have hK : 810487*seedBoxCapacity n r q depth degree ≤ copies*(810487*((11+2*degree)*H)) :=
    (Nat.mul_le_mul_left 810487 hk).trans (Nat.le_mul_of_pos_left _ hc)
  have hw := Nat.mul_le_mul_left copies (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hk) dB) ((2*degree+1)*H))
  have hA : seedPublicBase degree ≤ A := by dsimp only [A]; omega
  refine ⟨hA.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  change B+810487*seedBoxCapacity n r q depth degree+copies*(2*seedBoxCapacity n r q depth degree+dB+(2*degree+1)*H) ≤ _
  apply (Nat.add_le_add (Nat.add_le_add hB hK) hw).trans
  let D := 810489*(11+2*degree)+(2*degree+1)
  have hBD : B ≤ A := by dsimp only [A,B]; omega
  have hDA : D ≤ A := by dsimp only [D,A]; omega
  have h1 : 1 ≤ A := by dsimp only [A]; omega
  calc
    _ = copies*(B+D*H+1*dB) := by dsimp only [D]; ring
    _ ≤ copies*(A+A*H+A*dB) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add hBD
      (Nat.mul_le_mul_right _ hDA)) (Nat.mul_le_mul_right _ h1))
    _ = A*copies*(1+H+dB) := by ring

end Packing.DeckGrid

namespace Packing.DeckGrid.WiredWitness

open Cover Crossing Diagonal.CellEntries TeamContraction GridPlacement Shortening Shortening.Adaptive
open Diagonal.ExternalSew GridBoxes BottomReports BottomGridBank Inherited Epoch Epoch.Round PhysicalEpochs
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (GridHosts.tileCount q depth) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

attribute [local instance] seedBaseDeckEq









variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns)
    (edgeID : (W.routedFine position).Edge ↪ Fin ne) (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np)
    (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa)



variable (copies dB : ℕ)




end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedSelectedCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter

/-- Both final thresholds and the input threshold with the published base
budgets substituted. The integral one-plus local-record counts are what
the geometric record recurrence propagates. -/
theorem eventually_seed_actual_caps {α τ : ℝ} (hα : 0 < α) (hα' : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) {fan C : ℕ} (hfan : 1 ≤ fan) (hc : 1 ≤ C)
    (fanGrowth : τ*Real.logb 2 fan ≤ α) (growth : τ*Real.logb 2 C ≤ α/10)
    (q headerFactor : ℕ) [NeZero q] :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ depth, depth+1 = initialDepth (Fin q) r n →
      let degree := Fintype.card (Direction q)
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let B := baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧
        7*(C^T*B) ≤ TeamScales.width n (1/5) ∧ B ≤ TeamScales.width n (1/5) := by
  let deg := Fintype.card (Direction q)
  let A := seedPublicBase deg + 12 + 810489*(11+2*deg)+(2*deg+1)+1
  obtain ⟨ω,hω,h⟩ := eventually_seed_sewn_caps hα hα' hτ ht hfan hc fanGrowth growth q deg headerFactor A
  refine ⟨ω,hω,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with n hn hn1
  intro r hr hm depth hd degree H cap dB b T B
  have hpos : 0 < b := by
    change 1 ≤ ⌊(n:ℝ)^α⌋₊
    exact Nat.le_floor (by simpa using (Real.one_le_rpow (by exact_mod_cast hn1) hα.le))
  obtain ⟨hp,he⟩ := baseMass_scale n r q depth degree b dB hpos
  exact hn r hr hm depth hd _ _ hp he

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalEpochScales
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing PackedHistoryCircuit.Normalized Packing Cover Epoch
open scoped Classical

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

/-- The enlarged private descriptors carried by the dense bank construction
use the same saving as the original public records. -/
theorem EpochScales.bank_rate {S : SiteSchedule e} {a extra : ℕ} (s : EpochScales S a extra) :
    (s.τ:ℝ)*Real.logb 2 (S.bankRecordFactor+1 : ℕ) ≤ (s.α:ℝ)/10 := by
  apply s.rate (by omega)
  exact (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankEpochFactors
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing InheritedBank
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- A partial sequence of inner stages and its initial subdivision fit the full
epoch factor, before the terminal route is applied. -/
theorem SiteSchedule.partialProgramFactor_le (n : ℕ) (hn : n≤S.rounds) (B : ℕ) :
    (1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn)^n*
      (1040*(1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius)))*B) ≤
      S.publicProgramFactor*B := by
  let f := 1+∑ i, loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let subdiv := 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
  let b := 1040*subdiv*B
  have hf : 0 < f := Nat.add_pos_left (by decide : 0 < 1) _
  apply (Nat.mul_le_mul_right b (Nat.pow_le_pow_right hf hn)).trans
  apply (Nat.le_mul_of_pos_left (f^S.rounds*b) (show 0 < 1+S.finalCap by omega)).trans_eq
  change (1+S.finalCap)*(f^S.rounds*(1040*subdiv*B)) = 1040*((1+S.finalCap)*f^S.rounds*subdiv)*B
  ring

end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSelectedScheduleRanges
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Cover.AddressCircuit Epoch Packing Shortening PublicCapacity Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The actual relative bin cardinal at every tile fits the fixed source maximum. -/
theorem seeds_le (start : ℕ) (levels : ∀ (t : ℕ) (j : Fin S.rounds), stageLevel S start t (j.val+1)+1 ≤ start+1)
    (t j : ℕ) : seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S := by
  by_cases h : j<S.rounds
  · simp only [seedCount,dite_eq_left h]
    exact Nat.mul_le_mul (tiles_mono (Cube D) (levels t ⟨j,h⟩)) (Finset.le_sup (f := fun i => Fintype.card (S.source.pattern i).bins.Bin) (Finset.mem_univ (⟨j,h⟩ : Fin S.rounds)))
  · simp [seedCount,h]

/-- The complete selector range holds at every internal node of every epoch
for all sufficiently large lengths, uniformly over the processor count. -/
theorem eventually_ranges {a x : ℕ} (s : EpochScales S a x) (den cut : Fin S.rounds → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let start := CoverScale.initialDepth (Cube D) r n
      (∀ t j, seedCount S start t j ≤ CoverScale.sites (Cube D) start * bins S) ∧
      ∀ t < epochs s.τ n, ∀ j : Fin S.rounds, Ranges S r n start t j (den j) (cut j) := by
  let word := fun i => (S.source.pattern i).word
  let lim := Finset.univ.sup fun i => cut i + (S.source.pattern i).floor + 2*word i + 2
  let dirs := Fintype.card (DeckGrid.Direction (Fintype.card (Cube D)))
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cover := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S x).2.2.1
  have cover' : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cover
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have stages := eventually_schedule_levels word S.last (Cube D) lim ht.le cover' small
  have rowRate := s.rate (epochFactor_pos e S.positiveFanIn S.rounds (interiors S) (bins S))
    (epochGrowth_bounds S x).2.2.2.2.1
  let A : ℝ := dirs+3
  have rowNames := eventually_row_names e S.positiveFanIn S.rounds (interiors S) (bins S)
    s.alpha_small ht.le rowRate A
  have large := ((tendsto_rpow_atTop (show 0 < (9/10 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites (Cube D) 1 : ℝ)
  filter_upwards [stages,rowNames,large,eventually_ge_atTop 1,
    eventually_ge_atTop (Finset.univ.sup den),eventually_ge_atTop (bins S),
    eventually_ge_atTop (DirectoryCircuit.widthMultiplier e),eventually_ge_atTop S.fanIn,
    eventually_ge_atTop (sewFactor e (bins S))] with n stage rows base hn hden hbins hmul hk hsew
  intro r hr start
  let V := CoverScale.sites (Cube D) start
  obtain ⟨shallow,depth⟩ := stage r hr
  have tile (t : ℕ) (j : Fin S.rounds) : CoverScale.sites (Cube D) (stageLevel S start t (j.val+1)) ≤ V :=
    tiles_mono (Cube D) (shallow t j)
  have hs := seeds_le S start shallow
  refine ⟨hs,fun t ht' j => ?_⟩
  let lev := stageLevel S start t (j.val+1)
  let sub := (before S start t j).parallel S.fanIn
  let U := 2*n*r
  let L := logWidth r n
  have hu : 2 ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul hn hr]
  have hnu : n ≤ U := by dsimp [U]; nlinarith [Nat.mul_le_mul_left n hr]
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 U from public_logWidth n r]
    exact (by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 hu)
  have hnR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  change (CoverScale.sites (Cube D) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at base
  have scale := (CoverScale.initial_sites (Cube D) (r := r) (n := n)
    (base.trans (le_mul_of_one_le_left (by positivity) hnR))).2
  have initCap : ((bottom (D := D) start).volume V:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) := by
    have ini : ((bottom (D := D) start).volume V:ℝ) ≤ (dirs+3:ℝ)*V := by
      exact_mod_cast grid_volume (Fintype.card_pos : 1 ≤ V) dirs
    exact ini.trans (mul_le_mul_of_nonneg_left scale (by positivity))
  have rc : sub.volume V ≤ r*n := rows r V (seedCount S start) (bottom (D := D) start) hs initCap t ht' j.val j.isLt
  have rU : r*n ≤ U := by dsimp [U]; nlinarith
  have oldCap : sub.sites+sub.edges+V+1 ≤ U := (show sub.volume V ≤ U from rc.trans rU)
  have dcap := (Finset.le_sup (f := den) (Finset.mem_univ j)).trans (hden.trans hnu)
  let vol := CoverScale.sites (Cube D) lev
  have vcap := tile t j
  change vol ≤ V at vcap
  obtain ⟨dfit,_,run,edge,site,pad,log⟩ := selector_word_ranges n r vol (den j) S.fanIn (U^2)
    sub.edges sub.sites hn hr (by omega) dcap (hk.trans hnu) le_rfl (by omega) (by omega)
  have uPow : U ≤ 2^L := by rw [show L = Nat.clog 2 U from public_logWidth n r]; exact Nat.le_pow_clog (by decide) _
  have big : U^5 ≤ 2^(60*L) := by
    calc
      _ ≤ (2^L)^5 := Nat.pow_le_pow_left uPow _
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have score : DirectoryCircuit.widthMultiplier e * (S.fanIn*U^2)+1 ≤ 2^(60*L) := by
    have u4 : DirectoryCircuit.widthMultiplier e*(S.fanIn*U^2) ≤ U*(U*U^2) :=
      Nat.mul_le_mul (hmul.trans hnu) (Nat.mul_le_mul_right _ (hk.trans hnu))
    have inc : U^4+1 ≤ U^5 := by
      rw [show U^5=U^4*U by ring]
      have z := Nat.mul_le_mul_left (U^4) hu
      have p := Nat.one_le_pow 4 U (by omega)
      omega
    exact (Nat.succ_le_succ (u4.trans_eq (by ring))).trans (inc.trans big)
  have μ : 1 ≤ DirectoryCircuit.widthMultiplier e := by unfold DirectoryCircuit.widthMultiplier; omega
  have packed : S.fanIn*U^2 < 2^(60*L) := lt_of_lt_of_le
    (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ μ)) score
  have successor := successorPointers_fit e sub V (seedCount S start t j) (bins S) r n hn hr rc (hs t j) hsew
  have lift : 2^(3*L) ≤ 2^(60*L) := Nat.pow_le_pow_right (by decide) (by omega)
  have square : U*U ≤ U^5 := by rw [←sq]; exact Nat.pow_le_pow_right (by omega) (by decide : 2≤5)
  have seedFit : seedCount S start t j ≤ 2^(60*L) := (hs t j).trans
    ((Nat.mul_le_mul (by omega : V ≤ U) (hbins.trans hnu)).trans (square.trans big))
  change Nat.clog 2 (2^(60*L)+vol+2)+1 ≤ 60*L+3 at log
  have log63 := log.trans (by omega : 60*L+3 ≤ 63*L)
  have link := Adaptive.Levels.step word (terminalDepth word S.last start t) S.last j
  change stageLevel S start t j.val + 1 = lev+1+2*word j at link
  have step : stageLevel S start t j.val = lev+2*word j := by omega
  obtain ⟨d,hd,dl,hcut,_⟩ := depth t ht' j
  change d+2*word j = lev+1 at dl
  have floor := Finset.le_sup (f := fun i => cut i+(S.source.pattern i).floor+2*word i+2) (Finset.mem_univ j)
  change lim ≤ d+2*word j+2*word j at hcut
  change cut j+(S.source.pattern j).floor+2*word j+2 ≤ lim at floor
  exact ⟨⟨d,hd,dl.symm,by omega,by omega⟩,step,⟨dfit,packed,run,site,edge,seedFit,
    successor.1.trans lift,successor.2.trans lift,Nat.clog_le_of_le_pow score,pad,log63⟩,vcap⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedHistoryNormalizedProcessor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Adaptive Packing PublicCapacity
open Diagonal TeamScales Filter EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The two boundary rectangles both fit the chosen processor word width.
The first and last actual inner stages witness these two inequalities. -/
theorem boundary_fits {r n start t : ℕ} {den cut : Fin S.rounds → ℕ}
    (range : ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    ((boundaryShape S start t).subdivide (interiors S)).sites ≤ 2^(60*logWidth r n) ∧
      (boundaryShape S start (t+1)).sites ≤ 2^(60*logWidth r n) := by
  let first : Fin S.rounds := ⟨0,S.rounds_pos⟩
  let last : Fin S.rounds := ⟨S.rounds-1,by have := S.rounds_pos; omega⟩
  have hfirst := (range first).words.2.2.2.1
  have hlast := (range last).words.2.2.2.2.2.2.1
  constructor
  · exact (Nat.le_mul_of_pos_left _ S.positiveFanIn).trans hfirst
  · have h : last.val+1 = S.rounds := by change S.rounds-1+1 = S.rounds; have := S.rounds_pos; omega
    change (before S start t (last.val+1)).sites ≤ _ at hlast
    rw [h] at hlast
    exact hlast

variable {S} {P : Type} [Fintype P] (bits : P → ℕ) {start T : ℕ}
    (deep : S.floor+1+S.drop*T ≤ start) (budget : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) (w : ℕ)






variable {bits deep budget cap w} (C : Compiled bits deep budget cap w)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing PackedHistoryCircuit.Normalized Cover Epoch TeamScales

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}

variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The source multiplicity and all machine widths agree on every positive input. -/
theorem JointSchedule.sizes (b : JointSchedule.{u} s E d Q A B j) {n : ℕ} (hn : 1 ≤ n) :
    let R := teams s.α s.τ (epochCopies S) n
    let w := logWidth (stretch b.ρ n) n^(E+1)
    b.physical.teamsPred n+1 = R ∧ b.physical.link n = link ((s.τ:ℝ)/5) R n ∧
    b.physical.word n = w ∧ b.physical.tally n = w ∧ b.physical.multBits n = w := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  apply physicalSchedule_teams
  · exact_mod_cast s.alpha_pos.le
  · exact hn

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankSelectedWordRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.CoverScale Packing.DeckGrid Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem room_of_exponent {a x : ℕ} (s : EpochScales S a x) (β : ℝ) (ha : (s.α : ℝ) ≤ β) (small : β < 1/1000)
    (growth : (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ β/10)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hc : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have fanRate := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  obtain ⟨ω,hω,actual⟩ := eventually_seed_actual_caps (hα.trans_le ha) small hτ (s.tau_small.trans_le (by linarith)) (epochCopies_pos S)
    hc (fanRate.trans (by linarith)) growth q headerFactor
  refine ⟨ω,hω,?_⟩
  filter_upwards [actual,eventually_ge_atTop 1] with n caps hn
  intro r hr maxR d hd q' deg H cap dB b T M
  obtain ⟨hp,he,_⟩ := caps r hr maxR d hd
  have copies : b ≤ width n β := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha)
  have mass : baseMass deg cap H b dB ≤ baseMass deg cap H (width n β) dB := Nat.add_le_add_left (Nat.mul_le_mul_right _ copies) _
  have smaller := (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left (S.publicProgramFactor^T) mass)).trans he
  refine ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 copies)).trans hp,smaller,smaller.trans_lt ?_⟩
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  exact rounded.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

/-- The complete per-epoch stored-program multiplier obeys the selected
growth bound, including the subdivision surcharge. -/
theorem calibrated_program_rate {a x : ℕ} (s : EpochScales S a x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ 3*(s.α : ℝ)/10 := by
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hb : 0 < S.bankRecordFactor := by unfold SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have bankLe := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < S.bankRecordFactor by exact_mod_cast hb)
    (show (S.bankRecordFactor : ℝ) ≤ (S.bankRecordFactor+1 : ℕ) by exact_mod_cast Nat.le_succ S.bankRecordFactor)
  have bank := (mul_le_mul_of_nonneg_left bankLe hτ.le).trans s.bank_rate
  have c : Real.logb 2 1040 ≤ 11 := calc
    _ ≤ Real.logb 2 ((2 : ℝ)^11) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _ = 11 := by rw [Real.logb_pow]; norm_num
  calc
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor =
        (s.τ : ℝ)*(Real.logb 2 1040+Real.logb 2 S.bankRecordFactor) := by
      rw [SiteSchedule.publicProgramFactor,Nat.cast_mul,Real.logb_mul (by norm_num) (by exact_mod_cast hb.ne')]
      norm_num
    _ ≤ (s.τ : ℝ)*11+(s.α : ℝ)/10 := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left c hτ.le) bank
    _ ≤ 3*(s.α : ℝ)/10 := by linarith [s.tau_small]

/-- For every positive cube dimension the fixed subdivision multiplier contributes
less than eleven binary digits per epoch. An enlarged auxiliary exponent absorbs this term while preserving the
original seed multiplicity and the prescribed public and private thresholds. -/
theorem eventually_calibrated_bank_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have αcube := s.alpha_cube
  have adim := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ a by exact_mod_cast dim) hα.le
  exact room_of_exponent S s (3*(s.α : ℝ)) (by linarith) (by linarith) (calibrated_program_rate S s) headerFactor

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

theorem JointSchedule.eventually_lengths (b : JointSchedule.{u} s E d Q A B j) (cut : ℕ) :
    ∀ᶠ n : ℕ in atTop, LengthBudget b cut n := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S extra).2.2.1
  have he : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have cover := CoverScale.eventually_depths (Cube D) S.drop S.floor τ0.le he small
  have seeds := Shortening.PublicCapacity.eventually_schedule_levels (fun i => (S.source.pattern i).word) S.last
    (Cube D) cut τ0.le he small
  filter_upwards [ParseBatchVerifier.eventually_replication b.sigma_pos b.sigma_rho,
    ParseBatchVerifier.eventually_parse_volume (b.sigma_pos.trans b.sigma_rho) b.parse_gap,
    eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 3,cover,seeds,
    b.machine.packet.stretched b.rho_omega.le,b.machine.log.stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n rep parse many sites ranges packet logs hn
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have hc := sites r (stretch_one ..)
  refine ⟨rep,parse,?_,hc,?_,ranges r (stretch_one ..),packet,logs⟩
  · rw [(b.sizes hn).1]
    exact ⟨many,teams_le (epochCopies_pos S) hn τ0.le s.copy_rate⟩
  · change ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
    intro t ht
    let T := epochs s.τ n
    have cap : S.drop*T ≤ start := by
      have q : start-S.drop*T+S.drop*T=start := hc.2.1
      omega
    have ht' : t+1 ≤ T := ht
    have used := Nat.mul_le_mul_left S.drop ht'
    have floor : S.floor+1 ≤ start-S.drop*T := hc.1
    have hi : S.drop*(t+1) = S.drop*t+S.drop := Nat.mul_succ ..
    have hu : S.drop*t+S.drop ≤ start := hi ▸ used.trans cap
    have back : start-S.drop*(t+1)-1+1 = start-S.drop*(t+1) := by omega
    refine ⟨start-S.drop*(t+1)-1,by omega,by omega,?_⟩
    change (start-S.drop*(t+1)-1+1)+S.drop = start-S.drop*t
    rw [back,hi]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized

universe u

/-- A squared logarithmic word transports all fixed polynomials in the
combined input and batch size, with one threshold for every positive batch. -/
theorem eventually_polynomial_words (C d E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      C*(r*n+1)^d < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_ge_atTop (2^(C+d+2)),eventually_ge_atTop 1] with n threshold hn
  intro r hr
  let L := logWidth r n
  have logEq : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have wide : 2^(C+d+2) ≤ 2*n*r :=
    threshold.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr))
  have lower : C+d+2 ≤ L := by
    rw [logEq,← Nat.clog_pow 2 (C+d+2) (by decide)]
    exact Nat.clog_mono_right 2 wide
  have rn : r*n+1 ≤ 2*n*r := by
    rw [Nat.mul_comm r n]
    nlinarith only [Nat.mul_pos hn hr]
  have field : r*n+1 ≤ 2^L := rn.trans (logEq ▸ Nat.le_pow_clog (by decide) _)
  have widen : d*L+2*L ≤ L^2 := by
    have h := Nat.mul_le_mul_right L (show d+2 ≤ L by omega)
    simpa only [Nat.add_mul,pow_two] using h
  have square : C+L*d < L^2 := by rw [Nat.mul_comm L d]; omega
  have width : L^2 ≤ L^(E+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    C*(r*n+1)^d ≤ 2^C*(2^L)^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left field _)
    _ = 2^(C+L*d) := by rw [pow_add,pow_mul]
    _ < 2^(L^(E+2)) := Nat.pow_lt_pow_right (by decide) (square.trans_le width)

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The machine, tally, and private-multiplicity words fit their fields and
the true processor ceiling simultaneously. -/
theorem JointSchedule.eventually_word_capacity (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let value := C*(r*n+1)^k
      logWidth r n ≤ b.physical.word n ∧ b.physical.word n ≤ n ∧
        value < 2^b.physical.word n ∧ value < 2^b.physical.tally n ∧
        value < 2^b.physical.multBits n := by
  filter_upwards [eventually_polynomial_words C k E,(b.machine.ports 1).stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n words ports hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have hr := stretch_one b.ρ n
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r]
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans
      (Nat.clog_mono_right _ (by nlinarith only [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r))
  have cap : L^(E+2) ≤ n := by
    change 1*TeamContraction.Wires.innerWidth r 64 (L^(E+2)) _ (L^(E+2)+1) ≤ n at ports
    unfold TeamContraction.Wires.innerWidth at ports
    omega
  have fit := words r hr
  exact ⟨Nat.le_self_pow (by omega) _,cap,fit,fit,fit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPlacement
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing PackedHistoryCircuit.Normalized TeamScales Packing Epoch
open VPVNP BurstRAM TeamContraction

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {G : PaidIdentity F D m}
variable {S : SiteSchedule G} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The same rational parameters meet the slack and traffic conditions used
for native label selection and cube-group enumeration. -/
theorem EpochScales.label_slack (s : EpochScales S a extra) :
    (s.τ:ℝ)/5 < (s.α:ℝ)/3 ∧
    24*(s.α:ℝ)*a+1/4 < 1-(s.τ:ℝ)/5 ∧ 8*(s.α:ℝ)*a < 1-(s.τ:ℝ)/5 := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have bounds := s.alpha_cube
  have hτ := s.tau_small
  have hs := s.alpha_small
  refine ⟨?_,?_,?_⟩ <;> nlinarith only [α0,bounds,hτ,hs]

/-- Word blocks at the exact input-cover volume fit the literal and exterior
links. Packet padding and loads fit for the actual cube block size. -/
theorem JointSchedule.eventually_placement {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s E d Q A B j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let V := CoverScale.sites (Cube D) (CoverScale.initialDepth (Cube D) r n)
      let ξ := (s.τ:ℝ)/5
      let l := Cube.alphabet s.α n
      let X := exterior ξ r n*R
      (∀ slots : ℕ, 0 < slots → slots ≤ r*n → let g := Packing.blockWidth slots V
        0 < g ∧ slots ≤ V*g ∧ g ≤ literal s.α n ∧ g ≤ b.physical.link n) ∧
      ((cube.pred+1:ℕ):ℝ)/l ≤ 1/10^6 ∧ 1024*(10*(M+1)+4)*R ≤ l ∧
      Cube.Physical.blocksFor X (cube.h*cube.b) (l^(cube.pred+1)) *
        (cube.h*cube.b)*(l^(cube.pred+1))^2 ≤ 5*X ∧
      ∀ z : ℕ, z ≤ 3*R*r*literal s.α n → 4096*z ≤ X := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cap := ExternalSew.eventually_block_fields (Cube D) α0 s.alpha_small τ0.le s.tau_small
    (epochCopies_pos S) s.copy_rate
  have cub := Cube.Physical.eventually_group_charge_room α0 s.label_slack.1 (cube.pred+1)
    (cube.h*cube.b) M cube.block_pos s.label_slack.2.2
  filter_upwards [cap,cub,b.eventually_lengths 0,eventually_ge_atTop 1] with n hb hc fits hn
  let r := stretch b.ρ n
  have hr := stretch_one b.ρ n
  have gr := hc r _ hr (by have := fits.teams.1; omega) fits.teams.2
  exact ⟨hb r hr,gr⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointPacketOccurrences
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

/-- Each full packet has two vertices per unweighted padded incidence in its grouping
cut. Counting over all packets bounds the number of scalar occurrences globally. -/
theorem packet_vertex_card_le_padded (n d blocks width : ℕ) (hwidth : 0 < width) :
    Fintype.card (Packet n d blocks × Vertex (n+1)) ≤ 2*padded n d blocks width := by
  have count := packet_count n d blocks 1
  have weighted : padded n d blocks 1 ≤ padded n d blocks width := by
    unfold padded
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
  rw [Fintype.card_prod,show Fintype.card (Vertex (n+1)) = 2^(n+1) by simp [Vertex,ZMod.card]]
  simpa only [Nat.mul_one,pow_succ,← Nat.mul_assoc,Nat.mul_comm 2] using
    Nat.mul_le_mul_right 2 (count.trans weighted)

/-- Rounding the true occupied volume to a uniform number of blocks is monotone
in the chosen total budget, including zero-sized allocations. -/
theorem blocksFor_mono {W X : ℝ} (le : W ≤ X) (width Z : ℕ) :
    blocksFor W width Z ≤ blocksFor X width Z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity))

end Cube.Physical

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- At the actual §11.3 scales, the total number of possible packet-vertex
occurrences is at most `10*(r*n+1)^2`, and fits each of the three chosen words.
The native label budget is the product of the team count and the exterior volume. -/
theorem JointSchedule.eventually_packet_occurrences {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        let count := Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1))
        count ≤ 10*(r*n+1)^2 ∧ count < 2^b.physical.word n ∧
          count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_placement cube 0,b.eventually_lengths 0,b.eventually_word_capacity 10 2,
    eventually_ge_atTop 1] with n placement lengths words hn
  intro r R ξ symbols W budget blocks count
  let Z := symbols ^ (cube.pred+1)
  let X := exterior ξ r n * R
  have room := placement.2.2.2.1
  change blocksFor (X:ℝ) (cube.h*cube.b) Z * (cube.h*cube.b) * Z^2 ≤ 5*X at room
  have mono : blocks ≤ blocksFor (X:ℝ) (cube.h*cube.b) Z := by
    apply blocksFor_mono
    simpa only [X,Nat.mul_comm R] using budget
  have pad : padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) ≤ 5*X :=
    (Nat.mul_le_mul_right (Z^2) (Nat.mul_le_mul_right (cube.h*cube.b) mono)).trans room
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have teams : R ≤ n := by
    have bound := lengths.teams.2
    have exp : 2*(s.α:ℝ) ≤ 1 := by linarith only [s.alpha_small]
    have tight := bound.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have tau : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have xi : 0 ≤ ξ := div_nonneg tau.le (by norm_num)
  have lane : TeamScales.width n (1-ξ) ≤ n := by
    have exp : 1-ξ ≤ 1 := by linarith only [xi]
    have upper := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le one exp)
    simpa [TeamScales.width] using upper
  have hr := stretch_one b.ρ n
  have nn : n ≤ r*n+1 := (Nat.le_mul_of_pos_left n hr).trans (Nat.le_succ _)
  have exteriorBound : exterior ξ r n ≤ r*n+1 := (Nat.mul_le_mul_left r lane).trans (Nat.le_succ _)
  have total : X ≤ (r*n+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul exteriorBound (teams.trans nn)
  have bounded : count ≤ 10*(r*n+1)^2 := calc
    count ≤ 2*padded cube.pred (Cube.alphabet s.α n) blocks (cube.h*cube.b) :=
      packet_vertex_card_le_padded _ _ _ _ cube.block_pos
    _ ≤ 2*(5*X) := Nat.mul_le_mul_left 2 pad
    _ ≤ 10*(r*n+1)^2 := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left 10 total
  exact ⟨bounded,bounded.trans_lt words.2.2.1,bounded.trans_lt words.2.2.2.1,bounded.trans_lt words.2.2.2.2⟩

/-- Combine the calibrated global packet bound with the polynomial bound on the
expanded host records. This applies to each numbered path by its actual occurrence
inequality, and leaves the exponent and coefficients independent of the history. -/
theorem JointSchedule.eventually_payload_packet_capacity {K : Type*} [Field K] (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let R := b.physical.teamsPred n+1
      let ξ := (s.τ:ℝ)/5
      let symbols := Cube.alphabet s.α n
      ∀ W : ℝ, W ≤ (R*exterior ξ r n : ℕ) →
        let blocks := blocksFor W (cube.h*cube.b) (symbols^(cube.pred+1))
        ∀ payload count : ℕ, payload ≤ C*(r*n+1)^k →
          count ≤ payload+Fintype.card (Packet cube.pred symbols blocks × Vertex (cube.pred+1)) →
          count ≤ (C+10)*(r*n+1)^(max k 2) ∧ count < 2^b.physical.word n ∧
            count < 2^b.physical.tally n ∧ count < 2^b.physical.multBits n := by
  filter_upwards [b.eventually_packet_occurrences cube,b.eventually_word_capacity (C+10) (max k 2)] with n packet cap
  intro r R ξ symbols W budget blocks payload count host paths
  have grow (k' : ℕ) (hh : k' ≤ max k 2) : (r*n+1)^k' ≤ (r*n+1)^(max k 2) :=
    Nat.pow_le_pow_right (by omega) hh
  have cubeRoom := (packet W budget).1.trans (Nat.mul_le_mul_left 10 (grow 2 (le_max_right ..)))
  have hostRoom := host.trans (Nat.mul_le_mul_left C (grow k (le_max_left ..)))
  have bound := paths.trans (Nat.add_le_add hostRoom cubeRoom)
  rw [← Nat.add_mul] at bound
  exact ⟨bound,bound.trans_lt cap.2.2.1,bound.trans_lt cap.2.2.2.1,bound.trans_lt cap.2.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkHorizon
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.StaticRows
open Packing PublicCapacity EnrichedOuter InheritedBank TeamScales
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
variable {start T w : ℕ}

/-- The actual selected range certificate supplies the site word fits. -/
theorem WidthRanges.of_ranges {r n : ℕ} {den cut : Fin S.rounds → ℕ}
    (ranges : ∀ t, t<T → ∀ i : Fin S.rounds, Ranges S r n start t i (den i) (cut i)) :
    WidthRanges S start T (60*logWidth r n) :=
  ⟨fun t ht => (boundary_fits S (ranges t ht)).1,
   fun t ht i => (ranges t ht i).words.2.2.2.2.2.2.1⟩

/-- All partial internal depths fit the same horizon-wide bound. -/
theorem widthBudget_horizon (B : ℕ) {t j : ℕ} (ht : t<T) (hj : j ≤ S.rounds) :
    widthBudget S (S.publicProgramFactor^t*B) j ≤ S.publicProgramFactor^T*B := by
  have step := S.partialProgramFactor_le j hj (S.publicProgramFactor^t*B)
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor
    positivity
  apply step.trans
  rw [←Nat.mul_assoc,←pow_succ']
  exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right pos ht)

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedBankHookWordRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.Inherited Packing.InheritedBank Packing.CoverScale
open Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

private theorem sourceRoom_scaled_le (a b T : ℕ) :
    HookTape.sourceRoom e (0,false) (a*T) (b*T) ≤ HookTape.sourceRoom e (0,false) a b*(T+1) := by
  let extra := BankJoint.addressCoefficient e (0,false)*(BankCharges.bound e*a+a+T)+b
  exact (Nat.le_add_right (HookTape.sourceRoom e (0,false) (a*T) (b*T)) extra).trans_eq
    (by dsimp only [extra, HookTape.sourceRoom]; ring)

private theorem fixed_factor_word_fit {n r A M : ℕ} (hr : 1 ≤ r) (ha : A ≤ n) (hm : M ≤ n) :
    A*(M+1) < 2^(60*logWidth r n) := by
  have fits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  calc
    A*(M+1) < 2^logWidth r n*(M+1) := Nat.mul_lt_mul_of_pos_right (ha.trans_lt fits) (Nat.succ_pos _)
    _ ≤ 2^logWidth r n*2^logWidth r n := Nat.mul_le_mul_left _ (hm.trans_lt fits)
    _ = 2^(logWidth r n+logWidth r n) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- The native hook source and twice the successor budget fit the selected word at
every stage of every active epoch, using the original seed multiplicity and epoch count. -/
theorem eventually_calibrated_hook_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      ∀ t < epochs (s.τ : ℝ) n, ∀ i : Fin S.rounds,
      let B := initialMass (D := D) n r d (width n (s.α : ℝ)) headerFactor
      let bound := widthBudget S (S.publicProgramFactor^t*B)
      let step := (S.source.pattern i).record*S.fanIn
      HookTape.sourceRoom e (0,false) (loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val)
          ((measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin) e S.saving).choose*
            (step*bound i.val)) < 2^(60*logWidth r n) ∧
        2*bound (i.val+1) < 2^(60*logWidth r n) := by
  let V (i : Fin S.rounds) := (measured_population_cap (I := Cube D) (B := (S.source.pattern i).bins.Bin)
    e S.saving).choose
  let step (i : Fin S.rounds) := (S.source.pattern i).record*S.fanIn
  let bank (i : Fin S.rounds) := loadMultiplier e*(S.source.pattern i).record*S.fanIn
  let coefficient (i : Fin S.rounds) := HookTape.sourceRoom e (0,false) (bank i) (V i*step i)
  obtain ⟨ω, hω, caps⟩ := eventually_calibrated_bank_word_room S s dim headerFactor
  refine ⟨ω, hω, ?_⟩
  filter_upwards [caps, eventually_ge_atTop (∑ i, coefficient i), eventually_ge_atTop 1] with n room hcoeff hn
  intro r hr maxR d hd t ht i B bound
  let T := epochs (s.τ : ℝ) n
  let M := S.publicProgramFactor^T*B
  have cap : 7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := (room r hr maxR d hd).2
  have child : bound i.val ≤ M := widthBudget_horizon S B ht i.isLt.le
  have next : bound (i.val+1) ≤ M := widthBudget_horizon S B ht i.isLt
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1))
  have total : M ≤ n := (Nat.le_mul_of_pos_left _ (by decide : 0 < 7)).trans (cap.1.trans rounded)
  have coeff := (Finset.single_le_sum (f := coefficient) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hcoeff
  constructor
  · change HookTape.sourceRoom e (0,false) (bank i*bound i.val) (V i*(step i*bound i.val)) < _
    rw [← Nat.mul_assoc (V i)]
    exact (sourceRoom_scaled_le (e := e) (bank i) (V i*step i) (bound i.val)).trans_lt
      (fixed_factor_word_fit hr coeff (child.trans total))
  · exact (Nat.mul_le_mul (by decide : 2 ≤ 7) next).trans_lt cap.2

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSignedSeedDecay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch Shortening Packing PhysicalEpochs DeckGrid GridPlacement
open Diagonal.ExternalSew TeamContraction PreparedBins TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n d : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (copies : ℕ)



private theorem log_cube_le {τ : ℝ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (parse : (batchVolume n r:ℝ) ≤ volume τ r n) : (logWidth r n:ℝ)^3 ≤ (n:ℝ)^(τ/20) := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have rpos : 0 < (r:ℝ) := by exact_mod_cast hr
  apply le_of_mul_le_mul_left _ (mul_pos rpos npos)
  calc
    (r:ℝ)*n*(logWidth r n:ℝ)^3 ≤ (batchVolume n r:ℝ) := by
      have budget : r*n*logWidth r n^3 ≤ batchVolume n r := by
        rw [PublicCapacity.public_logWidth]
        unfold batchVolume
        rw [Nat.mul_comm r n]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
      exact_mod_cast budget
    _ ≤ (r:ℝ)*n*(n:ℝ)^(τ/20) := by simpa only [volume,Real.rpow_add npos,Real.rpow_one,mul_assoc] using parse

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalChosenTallyCapacity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized Branch ResidueIndex ResidueBox
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BigOperators

universe u

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E d Q A B j : ℕ}

/-- All parameter powers and scalar multiplicities on one complete assigned row
fit the actual chart and machine fields. The threshold precedes the field chart,
history, payload, pin, and the matrix reader. The measured host and packet counts
refer to this row's own terminal layout. -/
theorem JointSchedule.eventually_reader_tally_inputs {K : Type*} [Field K] (cube : FixedCube K)
    {scales : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{u} scales (E+1) d Q A B j) :
    ∀ᶠ n : ℕ in atTop, ReaderTallyInputsAt cube b n := by
  filter_upwards [b.eventually_lengths 0,b.eventually_word_capacity 288 7,
    b.eventually_payload_packet_capacity cube 1 2,eventually_ge_atTop 1] with n length words capacity hn
  intro k eqn
  subst n
  intro r size R h ξ symbols W occupied blocks Gadget deg t payload measured multiplicities
  have hr := stretch_one b.ρ (k+1)
  have nn : k+1 ≤ r*(k+1)+1 := (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_succ _)
  have sizeLe : size ≤ r := by
    have bound := length.replication
    have power := Nat.le_self_pow (by decide : (24:ℕ) ≠ 0) (k+1+size+2)
    exact (show size ≤ k+1+size+2 by omega).trans (power.trans bound)
  have teams : R ≤ k+1 := by
    have exp : 2*(scales.α:ℝ) ≤ 1 := by linarith only [scales.alpha_small]
    have one : 1 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast hn
    have tight := length.teams.2.trans (Real.rpow_le_rpow_of_exponent_le one exp)
    rw [Real.rpow_one] at tight
    exact_mod_cast tight
  have hs : size ≤ r*(k+1)+1 := sizeLe.trans ((Nat.le_mul_of_pos_right _ hn).trans (Nat.le_succ _))
  have cap (g : Gadget) := capacity W occupied payload (∑ team, t.counts team g)
    (by simpa only [one_mul] using measured) (multiplicities g)
  exact ⟨t.assigned_shift deg,t.assigned_power_lt hr (teams.trans nn) hs words.2.2.2.1,
    fun g => (cap g).2.2.2,fun g => (cap g).2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockTotal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open BorderVNP.Cube TeamScales Filter VPVNP CellPacketGeometry

/-- Passing from the two measured work scales to the rounded native clock
also works for arbitrary interleavings of public and local instructions. -/
theorem eventually_mixedClock (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ<1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ r R N core total : ℕ,
      1 ≤ r → 1 ≤ R → (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      core ≤ 2048*(exterior ξ r n+(R+1)^3+N+r+1) → (N:ℝ) ≤ A*publicWork a α r n R →
      (total:ℝ) ≤ core+B*(publicWork a α r n R+localWork a D α ξ r n R) → total ≤ ticks ξ r n := by
  obtain ⟨ω,positive,h⟩ := eventually_eval_clock a D ha hα small hξ hξ'
  refine ⟨ω,positive,?_⟩
  intro A B hA hB
  filter_upwards [h A (B+1) hA (by linarith),eventually_ge_atTop 1] with n bound hn
  intro r R N core total hr hR batch teams cCap rowCap cost
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have rp : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have nz : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have base : 1 ≤ (r:ℝ)*(n:ℝ)^(19/20:ℝ) := one_le_mul_of_one_le_of_one_le rp (Real.one_le_rpow nz (by norm_num))
  have pp : 1 ≤ P := by dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have table : 1 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
  have lp : 1 ≤ L := by
    apply one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈B*x⌉₊:ℝ) ≤ (B+1)*x := by
    have h0 := Nat.ceil_lt_add_one (mul_nonneg hB (zero_le_one.trans hx))
    linarith
  have c := bound r R N core ⌈B*P⌉₊ ⌈B*L⌉₊ hr hR batch teams cCap rowCap (ceil P pp) (ceil L lp)
  apply le_trans _ c
  have u := Nat.le_ceil (B*P)
  have v := Nat.le_ceil (B*L)
  change (total:ℝ) ≤ core+B*(P+L) at cost
  exact_mod_cast (show (total:ℝ) ≤ (core:ℝ)+(⌈B*P⌉₊:ℝ)+(⌈B*L⌉₊:ℝ) by linarith only [cost,u,v])

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedParseTapes
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

/-- Pay both the routed channel and its complete fixed-width private tape
on the real cover at every batch with the stated verifier-volume bound. -/
theorem eventually_seed_stored_of_parse {τ : ℝ} (ht : 0 < τ) (hs : τ < 1/100)
    (q degree head : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ (r d : ℕ), 1 ≤ r →
      (GridHosts.tileCount q d:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) →
      (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q d →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d degree
      let dB := seedDescriptionWidth n r q d (head*logWidth r n) (BottomGridBank.bodyBudget cap)
      cap ≤ n ∧ (1+H+dB:ℝ) ≤ (n:ℝ)^(1/10+τ/5) := by
  let A : ℝ := (96*(4*q+1)+1:ℝ)*factor (Fin q)
  let B := max head (4*(1+19*(11+2*degree)))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have capRoom := eventually_rpow_gap (by linarith : 1/10+τ/10 < 1) ((11+2*degree:ℝ)*A)
  have pay := eventually_rpow_gap (by linarith : 1/10+τ/10+τ/20 < 1/10+τ/5) ((1+9*B:ℝ)*(A+1))
  filter_upwards [capRoom,pay,eventually_ge_atTop 8] with n hc hp hn
  intro r d hr small large parse H cap dB
  have hn1 : 1 ≤ n := by omega
  have realn : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have pos := zero_lt_one.trans_le realn
  let L := logWidth r n
  have hlog : (L:ℝ)^3 ≤ (n:ℝ)^(τ/20) := OAI.Computability.BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.log_cube_le hn1 hr parse
  have hL : (L:ℝ) ≤ (n:ℝ)^(τ/20) := by
    have one : 1 ≤ L := by
      dsimp only [L]; rw [Shortening.PublicCapacity.public_logWidth]
      exact (show 1=Nat.clog 2 2 by decide).le.trans (Nat.clog_mono_right 2 (by nlinarith))
    have cmp : (L:ℝ) ≤ (L:ℝ)^3 := by
      simpa only [pow_one] using pow_le_pow_right₀ (by exact_mod_cast one : 1 ≤ (L:ℝ)) (by decide : 1 ≤ 3)
    exact cmp.trans hlog
  have hH : (H:ℝ) ≤ A*(n:ℝ)^(1/10+τ/10) := by
    have g := seedChannelWidth_le (q := q) hn1 hr ht.le small large parse
    calc
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(L:ℝ)^3 := g
      _ ≤ A*(n:ℝ)^(1/10+τ/20)*(n:ℝ)^(τ/20) := by gcongr
      _ = _ := by rw [mul_assoc,←Real.rpow_add pos]; congr 2; ring
  have capN : cap ≤ n := by
    have capH : (cap:ℝ) ≤ (11+2*degree:ℝ)*H := by exact_mod_cast seedBoxCapacity_le n r q d degree
    have h := capH.trans (mul_le_mul_of_nonneg_left hH (by positivity))
    rw [Real.rpow_one] at hc
    have bound : (cap:ℝ) ≤ n := h.trans (by simpa only [mul_assoc] using hc)
    exact_mod_cast bound
  have body : BottomGridBank.bodyBudget cap ≤ B*(H+1)*L^1 := by
    rw [pow_one]
    exact (OAI.Computability.BorderVNP.Packing.DeckGrid.box_bounds hn hr capN).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right ..)))
  have hhead : head*L ≤ B*L^1 := by rw [pow_one]; exact Nat.mul_le_mul_right _ (le_max_left ..)
  have tape : (dB:ℝ) ≤ 9*B*(H+1)*(L:ℝ) := by
    have h := OAI.Computability.BorderVNP.Packing.DeckGrid.seedTape_le n r q d (head*L) (BottomGridBank.bodyBudget cap) B L 1 hhead body
    rw [pow_one] at h
    exact_mod_cast h
  have h1 := Real.one_le_rpow realn (show 0 ≤ 1/10+τ/10 by linarith)
  have L1 := Real.one_le_rpow realn (show 0 ≤ τ/20 by linarith)
  have hplus : (H:ℝ)+1 ≤ (A+1)*(n:ℝ)^(1/10+τ/10) := by linarith only [hH,h1]
  have exactSum : 1+H+dB ≤ (1+9*B:ℝ)*((A+1)*(n:ℝ)^(1/10+τ/10))*(n:ℝ)^(τ/20) := by
    have t := tape.trans (mul_le_mul (mul_le_mul_of_nonneg_left hplus (by positivity)) hL (by positivity) (by positivity))
    have u := hplus.trans (le_mul_of_one_le_right (by positivity) L1)
    linarith only [t,u]
  refine ⟨capN,exactSum.trans ?_⟩
  calc
    _ = ((1+9*B:ℝ)*(A+1))*(n:ℝ)^(1/10+τ/10+τ/20) := by rw [Real.rpow_add pos (1/10+τ/10) (τ/20)]; ring
    _ ≤ _ := hp

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedSeedParseCaps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover CoverScale TeamScales Filter Diagonal.ExternalSew

set_option maxHeartbeats 1500000 in
/-- All original metadata and every chosen terminal charge fit at the same
batch as the prewired verifier, using its true cover bounds and input volume. -/
theorem eventually_seed_actual_caps_of_parse {α τ : ℝ} (ha : 0<α) (small : α<1/1000)
    (ht : 0<τ) (tiny : τ<α/100) {C : ℕ} (factorPos : 1≤C) (growth : τ*Real.logb 2 C ≤ 2*α)
    (q degree headerFactor : ℕ) [NeZero q] :
    ∀ᶠ n : ℕ in atTop, ∀ r depth : ℕ, 1≤r →
      let V := GridHosts.tileCount q depth
      (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) → (r:ℝ)*(n:ℝ)^(9/10:ℝ)/factor (Fin q)<V →
      (batchVolume n r:ℝ) ≤ volume τ r n →
      let H := seedChannelWidth n r q depth
      let cap := seedBoxCapacity n r q depth degree
      let dB := seedDescriptionWidth n r q depth (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n α
      let T := epochs τ n
      let M := C^T*baseMass degree cap H b dB
      5*b*(C^T*seedPublicBase degree) ≤ TeamScales.width n (1/100) ∧ 7*M ≤ TeamScales.width n (1/5) ∧
        dB ≤ literal α n/2 ∧ ∀ fan, fan^T*V*dB ≤ teams α τ fan n*r*(literal α n/2) := by
  let β := 1/10+τ/5
  let A := seedPublicBase degree+12+810489*(11+2*degree)+(2*degree+1)+1
  have sizes := eventually_seed_stored_of_parse ht (by linarith) q degree headerFactor
  have pub := eventually_le_rounded_width (show α+2*α < 1/100 by linarith) (by norm_num)
    (by norm_num : (0:ℝ)<1) (5*seedPublicBase degree:ℝ)
  have mass := eventually_le_rounded_width (show 2*α+α+β < 1/5 by dsimp [β]; linarith)
    (by norm_num) (by norm_num : (0:ℝ)<1) (7*A:ℝ)
  have lit : 0<1-α/3 := by linarith
  have single := eventually_le_rounded_width (show β<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/2) 1
  have copies := eventually_le_rounded_width (show α/2<α by linarith) ha (by norm_num : (0:ℝ)<1) 1
  have half := eventually_le_rounded_width (show 9/10+β-α/2<1-α/3 by dsimp [β]; linarith) lit
    (by norm_num : (0:ℝ)<1/4) 1
  have two := eventually_le_rounded_width (show 0<1-α/3 by linarith) lit (by norm_num : (0:ℝ)<1) 2
  filter_upwards [sizes,pub,mass,single,copies,half,two,eventually_ge_atTop 1] with n nsize np nm ns nb nh nt hn
  intro r d hr V hv large parse H cap dB b T M
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hC : 1≤(C:ℝ) := by exact_mod_cast factorPos
  have hfactor : ((C^T:ℕ):ℝ) ≤ (n:ℝ)^(2*α) := by exact_mod_cast epoch_growth_le hC hn ht.le growth
  have hb : (b:ℝ)≤(n:ℝ)^α := Nat.floor_le (by positivity)
  have one : 0<b := Nat.le_floor (by simpa using Real.one_le_rpow hn' ha.le)
  have store : 1+H+dB ≤ (n:ℝ)^β := (nsize r d hr hv large parse).2
  have tape : (dB:ℝ)≤(n:ℝ)^β := by linarith only [store,Nat.cast_nonneg (α:=ℝ) H]
  have raw := (baseMass_scale n r q d degree b dB one).2
  have data : (baseMass degree cap H b dB:ℝ) ≤ A*b*(1+H+dB) := by exact_mod_cast raw
  have htwoR : (2:ℝ)≤literal α n := by simpa only [literal,Real.rpow_zero,mul_one,one_mul] using nt
  have htwo : 2≤literal α n := by exact_mod_cast htwoR
  have hhalf : (literal α n:ℝ)/4 ≤ ((literal α n/2:ℕ):ℝ) := by
    apply (div_le_iff₀ (by norm_num)).mpr
    exact_mod_cast (show literal α n ≤ literal α n/2*4 by omega)
  have factor' : (C:ℝ)^T ≤ (n:ℝ)^(2*α) := by exact_mod_cast hfactor
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ 5*(n:ℝ)^α*((n:ℝ)^(2*α)*seedPublicBase degree) := by gcongr
      _ = (5*seedPublicBase degree:ℝ)*(n:ℝ)^(α+2*α) := by rw [Real.rpow_add hn0]; ring
      _ ≤ _ := by simpa only [one_mul] using np
  · apply (Nat.cast_le (α:=ℝ)).mp
    dsimp only [M]
    push_cast
    calc
      _ ≤ 7*((n:ℝ)^(2*α)*((A:ℝ)*(n:ℝ)^α*(n:ℝ)^β)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul factor' (data.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) store (by positivity) (by positivity))) (by positivity) (by positivity)
      _ = (7*A:ℝ)*(n:ℝ)^(2*α+α+β) := by rw [Real.rpow_add hn0 (2*α+α) β,Real.rpow_add hn0 (2*α) α]; ring
      _ ≤ _ := by simpa only [one_mul] using nm
  · apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have fit : (n:ℝ)^β ≤ (1/2:ℝ)*literal α n := by simpa only [literal,one_mul] using ns
    exact_mod_cast (show (dB:ℝ)*2 ≤ literal α n by linarith only [tape,fit])
  · intro fan
    have ncopy : (n:ℝ)^(α/2) ≤ b := by simpa only [one_mul] using nb
    have ntail : (n:ℝ)^(9/10+β-α/2) ≤ ((literal α n/2:ℕ):ℝ) :=
      (show (n:ℝ)^(9/10+β-α/2) ≤ (literal α n:ℝ)/4 by unfold literal; linarith only [nh]).trans hhalf
    have bound : V*dB ≤ r*(b*(literal α n/2)) := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      calc
        _ ≤ ((r:ℝ)*(n:ℝ)^(9/10:ℝ))*(n:ℝ)^β := by gcongr
        _ = (r:ℝ)*((n:ℝ)^(α/2)*(n:ℝ)^(9/10+β-α/2)) := by
          rw [←Real.rpow_add hn0 (α/2) (9/10+β-α/2),show α/2+(9/10+β-α/2)=9/10+β by ring,Real.rpow_add hn0 (9/10) β]; ring
        _ ≤ _ := by gcongr
    simpa only [teams,mul_comm,mul_left_comm,mul_assoc] using Nat.mul_le_mul_left (fan^T) bound

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalJointSeedStorage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales ExternalSew
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- This works on the common chosen stretched sequence itself. The threshold
does not request a further restriction on the stretch exponent. -/
theorem JointSchedule.eventually_seedStorage (b : JointSchedule.{u} s E deg Q A B j) (factor header : ℕ)
    (positive : 1 ≤ factor) (rate : (s.τ:ℝ)*Real.logb 2 factor ≤ 2*(s.α:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) factor header s.α := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have caps := eventually_seed_actual_caps_of_parse α0 s.alpha_small τ0 s.tau_small positive rate
    q (Fintype.card (Direction q)) header
  filter_upwards [b.eventually_lengths 0,caps,eventually_ge_atTop 1] with n h room hn
  intro r d
  have hr : 1 ≤ r := stretch_one ..
  let start := CoverScale.initialDepth (Cube D) r n
  have hstart : 1 ≤ start := Nat.succ_pos _
  have hd : d+1=start := by dsimp only [d,start] at *; omega
  have tile : GridHosts.tileCount q d = CoverScale.sites (Cube D) start := by
    rw [←hd]
    simp only [q,GridHosts.tileCount,CoverScale.sites,Fintype.card_fun,Fintype.card_fin]
  have fac : CoverScale.factor (Fin q) = CoverScale.factor (Cube D) := by
    simp only [q,CoverScale.factor,Fintype.card_fun,Fintype.card_fin]
  have raw := room r d hr
  obtain ⟨sparse,expanded,individual,total⟩ := raw (tile ▸ h.cover.2.2.2.1)
    (by rw [fac,tile]; exact h.cover.2.2.1) h.parse
  have small : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  refine ⟨sparse,expanded,expanded.trans_lt (small.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))),
    individual,total _⟩

/-- The genuine propagated stored-program mass fits the physical selector
and final cell addressing width on that very same processor sequence. -/
theorem JointSchedule.eventually_programSeedStorage {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e} {s : EpochScales S a extra}
    (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      SeedStorage (Fintype.card (Cube D)) n r d (TeamScales.width n s.α) (epochs s.τ n) (S.fanIn^S.rounds) S.publicProgramFactor header s.α := by
  have pos : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have alpha : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  exact b.eventually_seedStorage _ _ pos ((calibrated_program_rate S s).trans (by linarith))

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAScheduleClockWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open TeamScales Filter

/-- The exact rounded windows precede the geometry, choice tape, and
per-cell inputs. Their sum fits the single tick bound uniformly in the
allowed batch and team counts. -/
theorem eventually_uniformWindows (a D K fixed F H : ℕ) (ha : 1 ≤ a) {α ξ : ℝ}
    (hα : 0 ≤ α) (small : α*a < 1/10^6) (hξ : 0 < ξ) (hξ' : ξ < 1/25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → (R:ℝ) ≤ (n:ℝ)^(2*α) →
      let c := uniformWindows r R (exterior ξ r n) ⌈publicWork a α r n R⌉₊
        ⌈localWork a D α ξ r n R⌉₊ K fixed F H
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ξ r n := by
  obtain ⟨ω,hω,h⟩ := eventually_mixedClock a D ha hα small hξ hξ'
  let C : ℝ := 3000000000+2*K+2*fixed+8*F+256*H
  refine ⟨ω,hω,?_⟩
  filter_upwards [h 4 C (by norm_num) (by dsimp [C]; positivity),eventually_ge_atTop 1] with n clock hn
  intro r R hr hR batch teams c
  let P := publicWork a α r n R
  let L := localWork a D α ξ r n R
  have npos : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have rpos : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have Rpos : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have rP : (r:ℝ) ≤ P := by
    have b := mul_le_mul_of_nonneg_left (Real.one_le_rpow npos (by norm_num : 0≤(19/20:ℝ))) (Nat.cast_nonneg r)
    rw [mul_one] at b
    dsimp [P,publicWork]; linarith [show 0 ≤ ((Routing.labelCount a α n:ℝ)+R)^10 by positivity]
  have oneP := rpos.trans rP
  have oneL : 1 ≤ L := by
    have table := one_le_pow₀ (n:=10) (show 1 ≤ (Routing.labelCount a α n:ℝ)+R by
      linarith [Nat.cast_nonneg (α:=ℝ) (Routing.labelCount a α n)])
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (exterior ξ r n)])
      (one_le_pow₀ (by exact_mod_cast (GeometryAdviceRate.indexWidths hr hn).1))
  have ceil (x : ℝ) (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
    have b := Nat.ceil_lt_add_one (zero_le_one.trans hx); linarith
  have pcap := ceil P oneP
  have lcap := ceil L oneL
  let pC : ℝ := 4096+8192+fixed+65
  let lC : ℝ := K+(1400001000+2*F)+(64+2*F+128*H)
  have pc := mul_le_mul_of_nonneg_left pcap (show 0 ≤ pC by dsimp [pC]; positivity)
  have lc := mul_le_mul_of_nonneg_left lcap (show 0 ≤ lC by dsimp [lC]; positivity)
  apply clock r R (2*⌈P⌉₊) c.core _ hr hR batch teams (by rfl)
  · change ((2*⌈P⌉₊:ℕ):ℝ) ≤ 4*P
    push_cast; linarith
  · push_cast
    change (c.core+c.before+c.argumentsCalls+c.finish+c.reader:ℝ) ≤ c.core+C*(P+L)
    have shape : (c.before+c.argumentsCalls+c.finish+c.reader:ℝ) =
        pC*(⌈P⌉₊:ℝ)+lC*(⌈L⌉₊:ℝ)+2*r := by
      dsimp [c,uniformWindows,P,L,pC,lC]; push_cast; ring
    have pCoeff : 2*pC+2 ≤ C := by dsimp [pC,C]; linarith [Nat.cast_nonneg (α:=ℝ) K,Nat.cast_nonneg (α:=ℝ) F,Nat.cast_nonneg (α:=ℝ) H]
    have lCoeff : 2*lC ≤ C := by dsimp [lC,C]; linarith [Nat.cast_nonneg (α:=ℝ) fixed]
    have pMax := mul_le_mul_of_nonneg_right pCoeff (zero_le_one.trans oneP)
    have lMax := mul_le_mul_of_nonneg_right lCoeff (zero_le_one.trans oneL)
    linarith only [shape,pc,lc,rP,pMax,lMax]

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSelectedPhaseWindows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Packing Cover Epoch PackedHistoryCircuit.Normalized TeamScales
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock

variable {D m : ℕ} [NeZero D] {L : Type*} [Field L] {e : PaidIdentity L D m} {S : SiteSchedule e}
    {a extra : ℕ} (s : EpochScales S a extra)

/-- Choose the allowed interval of processor exponents before the candidate circuit or
the public geometry branches are supplied. It pays every phase of the signed evaluator
at the same physical length, batch size and team count. -/
theorem EpochScales.signed_clock_range (degree K fixed F H : ℕ) (ha : 1 ≤ a) :
    ∃ ν : ℝ, 0 < ν ∧ AdmissibleRange ν (fun n r =>
      let c := s.signedWindows degree K fixed F H n r
      c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ ticks ((s.τ:ℝ)/5) r n) := by
  have ht : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have hα : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  obtain ⟨ν,pos,windows⟩ := eventually_uniformWindows a degree K fixed F H ha hα.le s.alpha_cube
    (by positivity : 0 < (s.τ:ℝ)/5) (by linarith [s.tau_small,s.alpha_small])
  refine ⟨ν,pos,?_⟩
  filter_upwards [windows,eventually_many_teams hα (s.τ:ℝ) (epochCopies_pos S) 1,eventually_ge_atTop 1]
    with n fit enough hn
  intro r hr cap
  exact fit r _ hr enough cap (teams_le (epochCopies_pos S) hn ht.le s.copy_rate)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.PackedInheritedWorkJointRange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing DeckGrid Filter TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The actual processor exponent selected for the diagonal argument provides the
public rectangle fits and the horizon-wide word bound for the inherited-width gates. -/
theorem JointSchedule.eventually_inheritedWidthInputs (b : JointSchedule.{u} s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let copies := TeamScales.width n s.α
      let T := epochs s.τ n
      let w := 60*logWidth r n
      WidthRanges S (d+1) T w ∧ 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := by
  filter_upwards [b.eventually_programSeedStorage header,
    eventually_ranges S s (fun _ => 0) (fun _ => 0)] with n stored ranges
  intro r d copies T w
  have hd : d+1 = CoverScale.initialDepth (Cube D) r n := by
    have h : 1 ≤ CoverScale.initialDepth (Cube D) r n := Nat.succ_pos _
    dsimp only [d]; omega
  constructor
  · rw [hd]
    exact WidthRanges.of_ranges S ((ranges r (stretch_one ..)).2)
  · have h : 7*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies header) < 2^w := stored.2.2.1
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSignedSeedSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)

/-- The complete initial payload on this same physical grid fits the
half-power budget used to bound all scalar multiplicities in the reader. -/
theorem JointSchedule.eventually_signed_seed_mass {S : SiteSchedule G} {a extra E deg Q A B j : ℕ}
    {scales : EpochScales S a extra} (b : JointSchedule scales E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      1+initialMass (D:=D) n r (CoverScale.initialDepth (Cube D) r n-1) (width n scales.α) header ≤
        TeamScales.width n (1/2:ℝ) := by
  filter_upwards [b.eventually_programSeedStorage header,eventually_ge_atTop 1] with n paid hn
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let mass := initialMass (D:=D) n r d (width n scales.α) header
  let T := epochs scales.τ n
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity)
  have old : mass ≤ S.publicProgramFactor^T*mass := Nat.le_mul_of_pos_left _ pos
  have fit : 7*(S.publicProgramFactor^T*mass) ≤ TeamScales.width n (1/5:ℝ) := paid.2.1
  have nonzero : 0 < mass := by
    have base (a b c : ℕ) : 0 < a+12+b+c := by omega
    exact base _ _ _
  have widen : TeamScales.width n (1/5:ℝ) ≤ TeamScales.width n (1/2:ℝ) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  change 1+mass ≤ TeamScales.width n (1/2:ℝ)
  omega

/-- Select the shortening, actual sparse interpreter and two stretch exponents
once. At every subsequent reader charge, one length threshold supplies the wired
seed, measured public compiler, sparse private clock, all numerical tally fields,
and the checked signed startup for every chart in the stated characteristic. -/
theorem reductionHelper3e040cea7594 (φ : K →+* F) (q : ℕ) (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost : ℕ, ∃ A₀ a₀ B₀ b₀ J₀ j₀ : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      ∀ (cut : ℕ) (f : ℕ → ℕ), PolynomiallyBounded f → ∀ c t : ℕ, ∀ᶠ n : ℕ in atTop,
        let r := stretch b.ρ n
        let time := scales.signedWindows phaseDegree routeK fixed finishCost readerCost n r
        LengthBudget b cut n ∧ selectedReceiptAt.{0,1} S scales C p n r ∧
        SignedSeedAt G scales hm header Q A₀ a₀ B₀ b₀ J₀ j₀ n r ∧ PrivateCellBudgetAt A T B j H R k n r ∧
        SparseExterior.PrivateCallsAt A T B j H R k n r ∧
        ReaderTallyInputsAt cube b n ∧ SignedSitesAt G cube b φ q f c t n ∧
        time.core+time.before+time.argumentsCalls+time.finish+time.reader ≤ ticks ((scales.τ:ℝ)/5) r n := by
  obtain ⟨cube,width,S,physical,choose⟩ := exists_selected_physical_schedule K G hm minimum
  refine ⟨cube,width,S,physical,?_⟩
  intro extra
  obtain ⟨scales,C,p,batches⟩ := choose extra
  refine ⟨scales,C,p,?_⟩
  intro header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost
  obtain ⟨A₀,a₀,B₀,b₀,J₀,j₀,v,hv,seeds⟩ := eventually_native_seed S hm scales physical header Q
  refine ⟨A₀,a₀,B₀,b₀,J₀,j₀,?_⟩
  intro limit pos
  obtain ⟨z,hz,hooks⟩ := eventually_calibrated_hook_word_room S scales (Nat.succ_pos _) header
  obtain ⟨y,hy,phases⟩ := scales.signed_clock_range phaseDegree routeK fixed finishCost readerCost (Nat.succ_pos _)
  obtain ⟨u,hu,calls⟩ := SparseExterior.eventually_private_cell A T B j H R k
  have hp : AdmissibleRange u (SparseExterior.PrivateCallsAt A T B j H R k) := by
    filter_upwards [calls] with n all
    intro r hr small M E w p U
    exact all r M E w p U hr small
  obtain ⟨b,cap,_,_,lengths⟩ := batches E d Q A T B j H R k (min limit (min u (min v (min z y))))
    (lt_min pos (lt_min hu (lt_min hv (lt_min hz hy))))
  have bounds : b.ω ≤ limit ∧ b.ω ≤ u ∧ b.ω ≤ v ∧ b.ω ≤ z ∧ b.ω ≤ y := by
    simpa only [le_min_iff] using cap
  obtain ⟨lim,process,seed,hookFit,phaseFit⟩ := bounds
  refine ⟨b,lim,?_⟩
  intro cut f hf c t
  have call := (hp.shrink process).stretched b.rho_omega.le
  have windows := (phases.shrink phaseFit).stretched b.rho_omega.le
  obtain ⟨N,native⟩ := eventually_atTop.1 (b.eventually_fixed_signed_sites G cube φ q f hf c t)
  filter_upwards [lengths cut,seeds,hooks,b.eventually_inheritedWidthInputs header,b.eventually_signed_seed_mass G header,call,
    b.eventually_reader_tally_inputs cube,windows,eventually_ge_atTop (N+1)] with n measured init hook widths mass driver digits times hn
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let r := stretch b.ρ (l+1)
  have grow (a : ℝ) (ha : b.ω ≤ a) : (r : ℝ) ≤ 2^(((l+1 : ℕ):ℝ)^a) := by
    apply (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ)^(((l+1 : ℕ):ℝ)^b.ρ))).trans
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos l) (b.rho_omega.le.trans ha))
  obtain ⟨plan,wr,localSize,tape⟩ := init r (stretch_one ..) (grow v seed)
  let depth := CoverScale.initialDepth (Cube D) r (l+1)-1
  have hd : depth+1 = CoverScale.initialDepth (Fin (Fintype.card (Cube D))) r (l+1) := by
    simp [depth,CoverScale.initialDepth,CoverScale.factor,CoverScale.sites]
  have address := hook r (stretch_one ..) (grow z hookFit) depth hd
  exact ⟨measured.1,measured.2.1,⟨plan,wr,localSize,tape,widths.2,(fun t ht i => (address t ht i).1),mass⟩,
    measured.2.2,driver,digits,native l (by omega),times⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
set_option linter.all false
set_option autoImplicit false
open OAI
open OAI.Computability
open OAI.Computability.BorderVNP
open OAI.Computability.BorderVNP.Diagonal
open Filter Crossing Cover Epoch Packing TeamScales RoutingISA PackedHistoryCircuit.Normalized
open PackedHistoryCircuit.Normalized.SelectedSchedule VPVNP
variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] (G : PaidIdentity F D m)
theorem solution (φ : K →+* F) (q : ℕ) (hm : 0 < m) (minimum : ℕ) :
    ∃ cube : FixedCube K, minimum ≤ cube.h*cube.b ∧
    ∃ S : SiteSchedule G, (∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{1} z) ∧
    ∀ extra : ℕ, ∃ scales : EpochScales S (cube.pred+1) extra, ∃ C p : ℕ,
    ∀ header E d Q A T B j H R k phaseDegree routeK fixed finishCost readerCost : ℕ, ∃ A₀ a₀ B₀ b₀ J₀ j₀ : ℕ, ∀ limit : ℝ, 0 < limit →
    ∃ b : JointSchedule.{0} scales (E+1) (max d p) Q A B j, b.ω ≤ limit ∧
      ∀ (cut : ℕ) (f : ℕ → ℕ), PolynomiallyBounded f → ∀ c t : ℕ, ∀ᶠ n : ℕ in atTop,
        let r := stretch b.ρ n
        let time := scales.signedWindows phaseDegree routeK fixed finishCost readerCost n r
        LengthBudget b cut n ∧ selectedReceiptAt.{0,1} S scales C p n r ∧
        SignedSeedAt G scales hm header Q A₀ a₀ B₀ b₀ J₀ j₀ n r ∧ PrivateCellBudgetAt A T B j H R k n r ∧
        SparseExterior.PrivateCallsAt A T B j H R k n r ∧
        ReaderTallyInputsAt cube b n ∧ SignedSitesAt G cube b φ q f c t n ∧
        time.core+time.before+time.argumentsCalls+time.finish+time.reader ≤ ticks ((scales.τ:ℝ)/5) r n := by
  first
  | exact @OAI.Computability.BorderVNP.Diagonal.reductionHelper3e040cea7594
  | apply OAI.Computability.BorderVNP.Diagonal.reductionHelper3e040cea7594 <;> assumption
end
