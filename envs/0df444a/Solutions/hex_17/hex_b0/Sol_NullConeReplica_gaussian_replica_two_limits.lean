-- Prove2me | solution 1 for NullConeReplica.gaussian_replica_two_limits
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:03:03.12595+00:00
-- url     : https://prove2.me/submissions/4f46ab08-d807-4d18-a49c-5b80eb126573

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace NullConeReplica

noncomputable section

def purity (one two : ℝ) : ℝ := two / one ^ 2
theorem exact_purity_bounds {Z T m : ℝ} (hZ : 0 < Z) (lo : m*Z ≤ T) (hi : T ≤ Z) :
    m / Z ≤ purity Z T ∧ purity Z T ≤ 1 / Z := by
  unfold purity
  constructor
  · exact (div_le_div_iff₀ hZ (sq_pos_of_pos hZ)).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right lo hZ.le])
  · exact (div_le_div_iff₀ (sq_pos_of_pos hZ) hZ).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right hi hZ.le])
def leading (u : ℝ) := Real.exp (-u)
def gap (u : ℝ) := Real.exp (-u - u^2/2)
def oneCopy (N : ℕ) (u : ℝ) := leading u + N * (leading u * gap u)
def twoCopy (N : ℕ) (u : ℝ) := (leading u)^2 + N * (leading u * gap u)^2
theorem relative_moments (N : ℕ) (u : ℝ) :
    oneCopy N u / leading u = 1 + N * gap u ∧
    twoCopy N u / (leading u)^2 = 1 + N * (gap u)^2 ∧
    purity (oneCopy N u) (twoCopy N u) =
      (1 + N*(gap u)^2) / (1 + N*gap u)^2 := by
  have ha : 0 < leading u := Real.exp_pos _
  have hx : 0 < gap u := Real.exp_pos _
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hden : 0 < 1 + N*gap u := by positivity
  have h₁ : oneCopy N u = leading u * (1 + N * gap u) := by unfold oneCopy; ring
  have h₂ : twoCopy N u = (leading u)^2 * (1 + N*(gap u)^2) := by unfold twoCopy; ring
  rw [h₁, h₂]
  unfold purity
  constructor
  · field_simp
  constructor
  · field_simp
  · field_simp

theorem gap_le_exp (u : ℝ) : gap u ≤ Real.exp (-u) := by
  apply Real.exp_le_exp.mpr
  linarith [sq_nonneg u]
theorem purity_error (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 1-purity (oneCopy N u) (twoCopy N u) ∧
    1-purity (oneCopy N u) (twoCopy N u) ≤ 2*N*gap u := by
  have hx : 0 < gap u := Real.exp_pos _
  have hx1 := (gap_le_exp u).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  let y : ℝ := N * gap u
  let v : ℝ := N * (gap u)^2
  have hy : 0 ≤ y := mul_nonneg hn hx.le
  have hv : 0 ≤ v := mul_nonneg hn (sq_nonneg _)
  have hvy : v ≤ y := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx1)]) hn
  have hd : 0 < (1+y)^2 := by positivity
  rw [(relative_moments N u).2.2]
  change 0 ≤ 1-(1+v)/(1+y)^2 ∧ 1-(1+v)/(1+y)^2 ≤ 2*(N:ℝ)*gap u
  constructor
  · apply sub_nonneg.mpr
    apply (div_le_one hd).2
    nlinarith [sq_nonneg y]
  · have h : 1-2*y ≤ (1+v)/(1+y)^2 := (le_div_iff₀ hd).2 (by
      nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) hy])
    dsimp [y] at h
    linarith

private theorem flat_error {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (bound : ∀ u, 0 ≤ u → 0 ≤ f u ∧ f u ≤ C * gap u) (j : ℕ) :
    Tendsto (fun u => u^j * f u) atTop (𝓝 0) := by
  have small : Tendsto (fun u : ℝ => C * (u^j * Real.exp (-u))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).const_mul C
  apply squeeze_zero' _ _ small
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact mul_nonneg (pow_nonneg hu _) (bound u hu).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h := (bound u hu).2.trans (mul_le_mul_of_nonneg_left (gap_le_exp u) hC)
    calc u^j * f u ≤ u^j * (C * Real.exp (-u)) := mul_le_mul_of_nonneg_left h (pow_nonneg hu j)
         _ = _ := by ring

/-- Agreement is relative to the leading masses, including the leading
exponentials. The error is smaller than any inverse power at each fixed N. -/
theorem all_orders_at_fixed_cutoff (N j : ℕ) :
    Tendsto (fun u => u^j * (oneCopy N u / leading u - 1)) atTop (𝓝 0) ∧
    Tendsto (fun u => u^j * (twoCopy N u / (leading u)^2 - 1)) atTop (𝓝 0) ∧
    Tendsto (fun u => u^j * (1 - purity (oneCopy N u) (twoCopy N u))) atTop (𝓝 0) := by
  have hn : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  constructor
  · apply flat_error (C := (N : ℝ)) hn _ j
    intro u hu
    rw [(relative_moments N u).1, add_sub_cancel_left]
    exact ⟨mul_nonneg hn (Real.exp_pos _).le, le_rfl⟩
  constructor
  · apply flat_error (C := (N : ℝ)) hn _ j
    intro u hu
    rw [(relative_moments N u).2.1, add_sub_cancel_left]
    have h1 := (gap_le_exp u).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
    have h0 : 0 ≤ gap u := (Real.exp_pos _).le
    exact ⟨mul_nonneg hn (sq_nonneg _), mul_le_mul_of_nonneg_left (by simpa [sq] using
      (mul_le_mul_of_nonneg_left h1 h0)) hn⟩
  · exact flat_error (C := 2*N) (by positivity) (fun _ hu => purity_error N hu) j
theorem cutoff_at_fixed_coupling {u : ℝ} (hu : 0 < u) :
    Tendsto (fun N => oneCopy N u) atTop atTop ∧
    Tendsto (fun N => purity (oneCopy N u) (twoCopy N u)) atTop (𝓝 0) := by
  have ha : 0 < leading u := Real.exp_pos _
  have hx : 0 < gap u := Real.exp_pos _
  have hb := mul_pos ha hx
  have hlarge : Tendsto (fun N => oneCopy N u) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    have atN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [atN.eventually (eventually_ge_atTop ((B-leading u)/(leading u*gap u)))] with N hN
    have h := (div_le_iff₀ hb).mp hN
    unfold oneCopy
    linarith
  refine ⟨hlarge, ?_⟩
  have hle (N : ℕ) : twoCopy N u ≤ oneCopy N u := by
    have h1 : leading u ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
    have h2 : leading u * gap u ≤ 1 := by
      unfold leading gap
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg u]
    unfold twoCopy oneCopy
    exact add_le_add (by simpa [sq] using mul_le_mul_of_nonneg_left h1 ha.le)
      (mul_le_mul_of_nonneg_left (by simpa [sq] using mul_le_mul_of_nonneg_left h2 hb.le) (Nat.cast_nonneg N))
  have invLim : Tendsto (fun N => 1 / oneCopy N u) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlarge
  apply squeeze_zero _ _ invLim
  · intro N; unfold purity oneCopy twoCopy; positivity
  · intro N
    exact (exact_purity_bounds (m := 0) (show 0 < oneCopy N u by unfold oneCopy; positivity)
      (by simp only [zero_mul]; unfold twoCopy; positivity) (hle N)).2

end
end NullConeReplica

theorem solution :
    let leading : ℝ → ℝ := fun u => Real.exp (-u)
    let gap : ℝ → ℝ := fun u => Real.exp (-u - u^2/2)
    let one : ℕ → ℝ → ℝ := fun N u => leading u + N * (leading u * gap u)
    let two : ℕ → ℝ → ℝ := fun N u => (leading u)^2 + N * (leading u * gap u)^2
    (∀ N j : ℕ,
      Tendsto (fun u => u^j * (one N u / leading u - 1)) atTop (𝓝 0) ∧
      Tendsto (fun u => u^j * (two N u / (leading u)^2 - 1)) atTop (𝓝 0) ∧
      Tendsto (fun u => u^j * (1 - two N u / (one N u)^2)) atTop (𝓝 0)) ∧
    (∀ u : ℝ, 0 < u →
      Tendsto (fun N => one N u) atTop atTop ∧
      Tendsto (fun N => two N u / (one N u)^2) atTop (𝓝 0)) := by
  exact And.intro NullConeReplica.all_orders_at_fixed_cutoff
    (fun _ hu => NullConeReplica.cutoff_at_fixed_coupling hu)
