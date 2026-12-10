-- Prove2me | solution 1 for SingularityLab.Scalar.budget_focusing_first_zero
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-10T18:43:14.36369+00:00
-- url     : https://prove2.me/submissions/e90d52d7-3181-4261-8d05-e3dbc34e2647

import Mathlib
import Theorems.hex_d3.hex_72.Thm_SingularityLab_Scalar_budget_focusing
import Theorems.hex_fa.hex_d1.Thm_SingularityLab_Scalar_deriv_neg_of_pos


/-!
# SG-01: finite-interval budget focusing lemma (scalar layer)

Frozen contract (`notes/SG_00_01_CC.md` §2).  Let `W : ℝ → ℝ` be `C²`, with genuine derivatives
`W'`, `W''` supplied as `HasDerivAt` data and `W''` continuous, and let `a` be continuous and
nonnegative on `[0,T]`.  Assume

* `W 0 = 1`, `W' 0 = -κ`;
* `W'' t ≤ a t * W t` for every `t ∈ [0,T]` with `0 < W t`;
* `A := ∫₀ᵀ a < κ` and `1 ≤ (κ - A) * T`.

Then `W` vanishes somewhere in `(0,T]` (`budget_focusing`).

The proof does **not** assume that `W` is decreasing or bounded by `1`; this is established by a
bootstrap (`deriv_neg_of_pos`): on any `[0,τ] ⊆ [0,T]` where `W > 0`, the first time `t₁` at which
`W'` would lose its negative sign has `W ≤ 1` on `[0,t₁]`, hence `W'' ≤ a` there, and integrating
gives `W' t₁ ≤ -κ + A < 0`, a contradiction.

This is a statement about a single real function.  It is *not* a geodesic-incompleteness statement.
A geometric reading of a zero of `W` as a caustic of a congruence requires a bridge that is not yet
built (see `ThetaBridge`).
-/

namespace SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral

section Budget

variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}

/-- For `a ≥ 0` continuous on `[0,T]`, the partial budget `∫₀ᵗ a` is at most the total budget. -/
private 
theorem integral_le_budget
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0)..t, a s ≤ ∫ s in (0)..T, a s := by
  have h1 : IntervalIntegrable a volume 0 t :=
    (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have h2 : IntervalIntegrable a volume t T :=
    (ha_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  have h3 : 0 ≤ ∫ s in t..T, a s :=
    intervalIntegral.integral_nonneg ht.2 fun u hu => ha_nonneg u ⟨ht.1.trans hu.1, hu.2⟩
  rw [← integral_add_adjacent_intervals h1 h2]
  linarith

/-- Derivative estimate on the region `0 < W ≤ 1`: integrating `W'' ≤ a W ≤ a` over `[0,t]`. -/
private 
theorem deriv_le_of_pos_of_le_one
    (hW' : ∀ t, HasDerivAt W' (W'' t) t) (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hpos : ∀ s ∈ Icc 0 t, 0 < W s) (hle : ∀ s ∈ Icc 0 t, W s ≤ 1) :
    W' t ≤ W' 0 + ∫ s in (0)..t, a s := by
  have hFTC : ∫ s in (0)..t, W'' s = W' t - W' 0 :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hW' x) (hW''c.intervalIntegrable _ _)
  have hai : IntervalIntegrable a volume 0 t :=
    (ha_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hmono : ∫ s in (0)..t, W'' s ≤ ∫ s in (0)..t, a s := by
    refine integral_mono_on ht.1 (hW''c.intervalIntegrable _ _) hai fun s hs => ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    calc W'' s ≤ a s * W s := hcmp s hsT (hpos s hs)
      _ ≤ a s * 1 := mul_le_mul_of_nonneg_left (hle s hs) (ha_nonneg s hsT)
      _ = a s := mul_one _
  linarith

/-- If `W' ≤ 0` on `(0,τ)` then `W ≤ W 0` on `[0,τ]` (mean value theorem). -/
private 
theorem le_initial_of_deriv_nonpos
    (hW : ∀ t, HasDerivAt W (W' t) t) {τ : ℝ} (hneg : ∀ t ∈ Ioo 0 τ, W' t ≤ 0) :
    ∀ t ∈ Icc 0 τ, W t ≤ W 0 := by
  have hanti : AntitoneOn W (Icc 0 τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
    · exact (continuous_iff_continuousAt.2 fun t => (hW t).continuousAt).continuousOn
    · exact fun x _ => (hW x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hW x).deriv]
      exact hneg x hx
  intro t ht
  exact hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1



/-- On `[0,τ] ⊆ [0,T]` with `W > 0` we have `W ≤ 1` (consequence of the bootstrap). -/
private 
theorem le_one_of_pos
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ) (hbudget : ∫ t in (0)..T, a t < κ)
    {τ : ℝ} (hτ : τ ≤ T) (hpos : ∀ t ∈ Icc 0 τ, 0 < W t) :
    ∀ t ∈ Icc 0 τ, W t ≤ 1 := by
  have hneg := deriv_neg_of_pos hW hW' hW''c ha_cont ha_nonneg hcmp hW0 hW'0 hbudget hτ hpos
  intro t ht
  rw [← hW0]
  exact le_initial_of_deriv_nonpos hW (fun x hx => (hneg x ⟨hx.1.le, hx.2.le⟩).le) t ht

/-- Uniform derivative bound: on `[0,τ] ⊆ [0,T]` with `W > 0`, `W' ≤ -(κ - A)`. -/
private 
theorem deriv_le_budget
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ) (hbudget : ∫ t in (0)..T, a t < κ)
    {τ : ℝ} (hτ : τ ≤ T) (hpos : ∀ t ∈ Icc 0 τ, 0 < W t) :
    ∀ t ∈ Icc 0 τ, W' t ≤ -(κ - ∫ s in (0)..T, a s) := by
  intro t ht
  have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hτ⟩
  have hpos' : ∀ s ∈ Icc 0 t, 0 < W s := fun s hs => hpos s ⟨hs.1, hs.2.trans ht.2⟩
  have hle : ∀ s ∈ Icc 0 t, W s ≤ 1 :=
    le_one_of_pos hW hW' hW''c ha_cont ha_nonneg hcmp hW0 hW'0 hbudget (ht.2.trans hτ) hpos'
  have hd := deriv_le_of_pos_of_le_one hW' hW''c ha_cont ha_nonneg hcmp htT hpos' hle
  have hA := integral_le_budget ha_cont ha_nonneg htT
  linarith









end Budget

section ContDiff

variable {W a : ℝ → ℝ} {T κ : ℝ}





end ContDiff

end SingularityLab.Scalar

open Set Filter Topology MeasureTheory intervalIntegral
variable {W W' W'' a : ℝ → ℝ} {T κ : ℝ}
open SingularityLab.Scalar in
theorem solution
    (hW : ∀ t, HasDerivAt W (W' t) t) (hW' : ∀ t, HasDerivAt W' (W'' t) t)
    (hW''c : Continuous W'')
    (ha_cont : ContinuousOn a (Icc 0 T)) (ha_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (hW0 : W 0 = 1) (hW'0 : W' 0 = -κ)
    (hcmp : ∀ t ∈ Icc 0 T, 0 < W t → W'' t ≤ a t * W t)
    (hbudget : ∫ t in (0)..T, a t < κ) (hlen : 1 ≤ (κ - ∫ t in (0)..T, a t) * T) :
    ∃ t₀ ∈ Ioc 0 T, W t₀ = 0 ∧ (∀ s ∈ Ico 0 t₀, 0 < W s) ∧
      W' t₀ ≤ -(κ - ∫ s in (0)..T, a s) := by
  have hWc : Continuous W := continuous_iff_continuousAt.2 fun t => (hW t).continuousAt
  have hW'c : Continuous W' := continuous_iff_continuousAt.2 fun t => (hW' t).continuousAt
  obtain ⟨z, hz, hWz⟩ := budget_focusing hW hW' hW''c ha_cont ha_nonneg hW0 hW'0 hcmp hbudget hlen
  set Z : Set ℝ := Icc 0 T ∩ W ⁻¹' {0}
  have hZne : Z.Nonempty := ⟨z, ⟨hz.1.le, hz.2⟩, hWz⟩
  have hZc : IsClosed Z := isClosed_Icc.inter (isClosed_singleton.preimage hWc)
  have hZb : BddBelow Z := ⟨0, fun x hx => hx.1.1⟩
  set t₀ := sInf Z
  have ht₀Z : t₀ ∈ Z := hZc.csInf_mem hZne hZb
  have hWt₀ : W t₀ = 0 := ht₀Z.2
  have ht₀ne : t₀ ≠ 0 := by
    intro h
    rw [h, hW0] at hWt₀
    norm_num at hWt₀
  have ht₀pos : 0 < t₀ := lt_of_le_of_ne ht₀Z.1.1 (Ne.symm ht₀ne)
  have hposb : ∀ s ∈ Ico 0 t₀, 0 < W s := by
    intro s hs
    by_contra hle
    push Not at hle
    obtain ⟨c, hc, hWc0⟩ : (0 : ℝ) ∈ W '' Icc 0 s :=
      intermediate_value_Icc' hs.1 hWc.continuousOn ⟨hle, by rw [hW0]; norm_num⟩
    have hcZ : c ∈ Z := ⟨⟨hc.1, hc.2.trans (hs.2.le.trans ht₀Z.1.2)⟩, hWc0⟩
    have := csInf_le hZb hcZ
    linarith [hc.2, hs.2]
  refine ⟨t₀, ⟨ht₀pos, ht₀Z.1.2⟩, hWt₀, hposb, ?_⟩
  -- the uniform derivative bound holds on `[0,s]` for every `s < t₀`; pass to the limit
  have hev : ∀ᶠ s in 𝓝[<] t₀, W' s ≤ -(κ - ∫ s in (0)..T, a s) := by
    filter_upwards [Ioo_mem_nhdsLT ht₀pos] with s hs
    have hsT : s ≤ T := hs.2.le.trans ht₀Z.1.2
    have hpos_s : ∀ u ∈ Icc 0 s, 0 < W u := fun u hu => hposb u ⟨hu.1, hu.2.trans_lt hs.2⟩
    exact deriv_le_budget hW hW' hW''c ha_cont ha_nonneg hcmp hW0 hW'0 hbudget hsT hpos_s s
      ⟨hs.1.le, le_rfl⟩
  exact le_of_tendsto (hW'c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
