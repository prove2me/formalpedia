-- Prove2me | solution 1 for PerishableInventory.integer_demand_cost_affine
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:57.272919+00:00
-- url     : https://prove2.me/submissions/49822942-1076-4f79-9c5d-1ba9197b36c4

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_db.hex_41.Thm_PerishableInventory_base_stock_average_cost

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

set_option linter.unusedSectionVars false

/-! Prove2Me item `PerishableInventory.integer_demand_cost_affine`.
On an integer demand path, write `F_n(u) = P_n(k + u)` and `β_n = F_n(1) - F_n(0)`. By strong
induction on `n`, using `packing_recursion`, `F_n` is affine on `[0,1]` with integer value at `0`
and integer slope `β_n`, the slopes are nondecreasing in `n`, and `β_n ≤ β_i + 1` whenever
`n - m ≤ i ≤ n` (the forward form of the footnote's increments: the last `m - 1` increments have
total slope at most one). In the step, `F_n = max(F_{n-1}, F_{n-m} + k + u - Z)`; the two
slopes differ by zero or one and the intercepts by an integer, so the maximum is affine on
`[0,1]`. Hence `P_n(k + u) = (1 - u) P_n(k) + u P_n(k + 1)` almost surely, so `W` is affine
on `[k, k + 1]`; `g` is affine there because the demand is an integer almost surely; and
`base_stock_average_cost` gives `C = g + w W`. Helpers copied from the verified proof of
`onhand_count_savings` (prefix `p5y_` renamed `rb_`). -/

lemma rb_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

lemma rb_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (rb_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

lemma rb_int_mis (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (h p s : ℝ) :
    Integrable (fun x : ℝ => h * max 0 (s - x) + p * max 0 (x - s)) μ := by
  have h1 : Integrable (fun x : ℝ => max 0 (s - x)) μ := by
    have := ((integrable_const s).sub hint).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  have h2 : Integrable (fun x : ℝ => max 0 (x - s)) μ := by
    have := (hint.sub (integrable_const s)).pos_part
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [max_comm]
  exact (h1.const_mul h).add (h2.const_mul p)

lemma rb_mis_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) (s : ℝ) :
    0 ≤ mismatch μ h p s := by
  unfold mismatch
  exact integral_nonneg (fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _)))

lemma rb_pk_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

/-- If every window has nonpositive surplus, the packing value is at most zero. -/
lemma rb_pk_nonpos (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ)
    (hsur : ∀ i, windowSurplus m d y i ≤ 0) (n : ℕ) : packing m n d y ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact max_le (ih (n - 1) (by omega))
        (by linarith [ih (n - m) (by omega), hsur (n - m)])

lemma rb_pk_meas {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (S : Ω → ℝ) (hS : Measurable S) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => S ω))
            (packing m (n - m) (fun k => D k ω) (fun _ => S ω) +
              (S ω - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      refine (ih _ (by omega) (fun k hk => hD k (by omega))).max
        ((ih _ (by omega) (fun k hk => hD k (by omega))).add
          (hS.sub (Finset.measurable_sum _ (fun j hj => hD _ ?_))))
      rw [Finset.mem_range] at hj
      omega

lemma rb_pk_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    |packing m n d (fun _ => s) - packing m n d (fun _ => t)| ≤ n * |s - t| := by
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn, sub_self, abs_zero]; positivity
    · rw [h1 _ n hn, h1 _ n hn]
      have ha := ih (n - 1) (by omega)
      have hb := ih (n - m) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hc2 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by rw [Nat.cast_sub hn]; linarith
      have habs := abs_nonneg (s - t)
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · nlinarith
      · simp only [windowSurplus]
        rw [abs_le] at hb ⊢
        have h3 := neg_abs_le (s - t)
        have h4 := le_abs_self (s - t)
        have h5 : ((n - m : ℕ) : ℝ) * |s - t| + |s - t| ≤ n * |s - t| := by nlinarith
        constructor <;> linarith [hb.1, hb.2]

section rate
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ)

lemma rb_int_packing (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (σ : ℝ) :
    Integrable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) S.P := by
  have hmeas : Measurable (fun ω => packing m n (fun k => S.D k ω) (fun _ => σ)) :=
    rb_pk_meas m hm (fun k ω => S.D k ω) (fun _ => σ) measurable_const n
      (fun k _ => rb_D_meas S k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n * |σ|) ?_
  filter_upwards [rb_demand_nonneg hμ S] with ω hω
  have h0 : packing m n (fun k => S.D k ω) (fun _ => 0) = 0 := by
    refine le_antisymm (rb_pk_nonpos m hm _ _ (fun i => ?_) n) (rb_pk_nonneg m hm _ _ n)
    simp only [windowSurplus]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.range m) => hω (i + j))]
  have h1 := rb_pk_lip m hm (fun k => S.D k ω) σ 0 n
  rw [h0, sub_zero, sub_zero] at h1
  rw [Real.norm_eq_abs]; exact h1

end rate


/-! ## Integrality -/

/-- `t` is an integer. -/
def rb_isInt (t : ℝ) : Prop := ∃ z : ℤ, t = z

lemma rb_isInt_add {a b : ℝ} (ha : rb_isInt a) (hb : rb_isInt b) : rb_isInt (a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x + y, by push_cast; ring⟩

lemma rb_isInt_sub {a b : ℝ} (ha : rb_isInt a) (hb : rb_isInt b) : rb_isInt (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, by push_cast; ring⟩

lemma rb_isInt_max {a b : ℝ} (ha : rb_isInt a) (hb : rb_isInt b) : rb_isInt (max a b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨max x y, by push_cast; rfl⟩

lemma rb_isInt_sum (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i, rb_isInt (f i)) :
    rb_isInt (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact rb_isInt_add (hf a) ih

/-- The maximum of two affine functions whose intercepts differ by an integer and whose slopes
differ by zero or one is affine on `[0,1]`, with slope one of the two slopes. -/
lemma rb_max_affine (a1 b1 a2 b2 : ℝ) (hint : rb_isInt (a2 - a1))
    (hb : b2 = b1 ∨ b2 = b1 + 1) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1, max (a1 + b1 * u) (a2 + b2 * u) =
      max a1 a2 + (max (a1 + b1) (a2 + b2) - max a1 a2) * u) ∧
    (max (a1 + b1) (a2 + b2) - max a1 a2 = b1 ∨
      max (a1 + b1) (a2 + b2) - max a1 a2 = b2) := by
  obtain ⟨z, hz⟩ := hint
  rcases hb with hb | hb
  · subst b2
    have e : ∀ u : ℝ, max (a1 + b1 * u) (a2 + b1 * u) = max a1 a2 + b1 * u :=
      fun u => max_add_add_right a1 a2 (b1 * u)
    have e1 : max (a1 + b1) (a2 + b1) = max a1 a2 + b1 := by
      have := e 1
      rwa [mul_one] at this
    refine ⟨fun u _ => ?_, Or.inl ?_⟩
    · rw [e u, e1]; ring
    · rw [e1]; ring
  · subst b2
    rcases le_or_gt 0 z with hz0 | hz0
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz0
      have h1 : a1 ≤ a2 := by linarith
      have h2 : a1 + b1 ≤ a2 + (b1 + 1) := by linarith
      refine ⟨fun u hu => ?_, Or.inr ?_⟩
      · have e : a2 + (b1 + 1) * u - (a1 + b1 * u) = (a2 - a1) + u := by ring
        have h3 : a1 + b1 * u ≤ a2 + (b1 + 1) * u := by linarith [hu.1]
        rw [max_eq_right h3, max_eq_right h1, max_eq_right h2]; ring
      · rw [max_eq_right h1, max_eq_right h2]; ring
    · have hz1 : z ≤ -1 := by omega
      have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast hz1
      have h1 : a2 ≤ a1 := by linarith
      have h2 : a2 + (b1 + 1) ≤ a1 + b1 := by linarith
      refine ⟨fun u hu => ?_, Or.inl ?_⟩
      · have e : a2 + (b1 + 1) * u - (a1 + b1 * u) = (a2 - a1) + u := by ring
        have h3 : a2 + (b1 + 1) * u ≤ a1 + b1 * u := by linarith [hu.2]
        rw [max_eq_left h3, max_eq_left h1, max_eq_left h2]; ring
      · rw [max_eq_left h1, max_eq_left h2]; ring

/-! ## The pathwise claim -/

/-- `F_n(u) = P_n(k + u)`. -/
noncomputable def rb_F (m : ℕ) (d : ℕ → ℝ) (k : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  packing m n d (fun _ => k + u)

/-- The slope `β_n = F_n(1) - F_n(0)`. -/
noncomputable def rb_B (m : ℕ) (d : ℕ → ℝ) (k : ℝ) (n : ℕ) : ℝ :=
  rb_F m d k n 1 - rb_F m d k n 0

lemma rb_path (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, rb_isInt (d t)) (k : ℝ)
    (hk : rb_isInt k) (n : ℕ) :
    rb_isInt (rb_F m d k n 0) ∧ rb_isInt (rb_B m d k n) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, rb_F m d k n u = rb_F m d k n 0 + rb_B m d k n * u) ∧
      (∀ i ≤ n, rb_B m d k i ≤ rb_B m d k n) ∧
      (∀ i ≤ n, n ≤ i + m → rb_B m d k n ≤ rb_B m d k i + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
    have hz : ∀ j, j < m → ∀ u, rb_F m d k j u = 0 := fun j hj u => h0 _ j hj
    have hB : ∀ j, j < m → rb_B m d k j = 0 := fun j hj => by
      unfold rb_B; rw [hz j hj, hz j hj]; ring
    rcases lt_or_ge n m with hn | hn
    · refine ⟨⟨0, by rw [hz n hn]; simp⟩, ⟨0, by rw [hB n hn]; simp⟩,
        fun u _ => by rw [hz n hn, hz n hn, hB n hn]; ring,
        fun i hi => by rw [hB i (by omega), hB n hn],
        fun i hi _ => by rw [hB i (by omega), hB n hn]; norm_num⟩
    · have hrec : ∀ u, rb_F m d k n u = max (rb_F m d k (n - 1) u)
          (rb_F m d k (n - m) u + (k + u - ∑ j ∈ Finset.range m, d (n - m + j))) := by
        intro u; unfold rb_F; rw [h1 _ n hn]; rfl
      obtain ⟨a1i, b1i, a1aff, a1mono, a1sep⟩ := ih (n - 1) (by omega)
      obtain ⟨a2i, b2i, a2aff, -, -⟩ := ih (n - m) (by omega)
      have hZi : rb_isInt (∑ j ∈ Finset.range m, d (n - m + j)) :=
        rb_isInt_sum _ _ (fun j => hd _)
      -- the two affine pieces
      have hXY : ∀ u ∈ Set.Icc (0 : ℝ) 1, rb_F m d k n u =
          max (rb_F m d k (n - 1) 0 + rb_B m d k (n - 1) * u)
            ((rb_F m d k (n - m) 0 + k - ∑ j ∈ Finset.range m, d (n - m + j)) +
              (rb_B m d k (n - m) + 1) * u) := by
        intro u hu
        rw [hrec u, a1aff u hu, a2aff u hu]
        congr 1
        ring
      -- the slopes differ by zero or one
      have hmono2 : rb_B m d k (n - m) ≤ rb_B m d k (n - 1) := a1mono (n - m) (by omega)
      have hsep2 : rb_B m d k (n - 1) ≤ rb_B m d k (n - m) + 1 :=
        a1sep (n - m) (by omega) (by omega)
      have hb : rb_B m d k (n - m) + 1 = rb_B m d k (n - 1) ∨
          rb_B m d k (n - m) + 1 = rb_B m d k (n - 1) + 1 := by
        obtain ⟨z1, hz1⟩ := b1i
        obtain ⟨z2, hz2⟩ := b2i
        rw [hz1, hz2] at hmono2 hsep2 ⊢
        have i1 : z2 ≤ z1 := by exact_mod_cast hmono2
        have i2 : z1 ≤ z2 + 1 := by exact_mod_cast hsep2
        rcases (show z1 = z2 + 1 ∨ z1 = z2 by omega) with h | h
        · left; rw [h]; push_cast; ring
        · right; rw [h]
      have hint' : rb_isInt ((rb_F m d k (n - m) 0 + k - ∑ j ∈ Finset.range m, d (n - m + j)) -
          rb_F m d k (n - 1) 0) :=
        rb_isInt_sub (rb_isInt_sub (rb_isInt_add a2i hk) hZi) a1i
      obtain ⟨haff, hslope⟩ := rb_max_affine _ _ _ _ hint' hb
      have hF0 := hXY 0 ⟨le_rfl, zero_le_one⟩
      have hF1 := hXY 1 ⟨zero_le_one, le_rfl⟩
      simp only [mul_zero, add_zero, mul_one] at hF0 hF1
      have hBn : rb_B m d k n = max (rb_F m d k (n - 1) 0 + rb_B m d k (n - 1))
            ((rb_F m d k (n - m) 0 + k - ∑ j ∈ Finset.range m, d (n - m + j)) +
              (rb_B m d k (n - m) + 1)) -
          max (rb_F m d k (n - 1) 0)
            (rb_F m d k (n - m) 0 + k - ∑ j ∈ Finset.range m, d (n - m + j)) := by
        unfold rb_B
        rw [hF0, hF1]
        rfl
      rw [← hBn] at hslope haff
      have hBge : rb_B m d k (n - 1) ≤ rb_B m d k n := by
        rcases hslope with h | h
        · rw [h]
        · rw [h]; linarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hF0]
        exact rb_isInt_max a1i (rb_isInt_sub (rb_isInt_add a2i hk) hZi)
      · rcases hslope with h | h
        · rw [h]; exact b1i
        · rw [h]; exact rb_isInt_add b2i ⟨1, by simp⟩
      · intro u hu
        rw [hXY u hu, haff u hu, hF0]
      · intro i hi
        rcases Nat.lt_or_ge i n with hin | hin
        · exact (a1mono i (by omega)).trans hBge
        · rw [show i = n by omega]
      · intro i hi hni
        rcases Nat.lt_or_ge i n with hin | hin
        · rcases hslope with h | h
          · rw [h]; exact a1sep i (by omega) (by omega)
          · rw [h]
            have := ((ih i hin).2.2.2.1 (n - m) (by omega))
            linarith
        · rw [show i = n by omega]; linarith

/-- On an integer demand path, `P_n(k + u) = (1 - u) P_n(k) + u P_n(k + 1)` for `u ∈ [0,1]`. -/
lemma rb_path_affine (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, rb_isInt (d t)) (k : ℕ)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    packing m n d (fun _ => (k : ℝ) + u) = (1 - u) * packing m n d (fun _ => (k : ℝ)) +
      u * packing m n d (fun _ => (k : ℝ) + 1) := by
  obtain ⟨-, -, haff, -, -⟩ := rb_path m hm d hd (k : ℝ) ⟨k, by simp⟩ n
  have := haff u ⟨hu0, hu1⟩
  unfold rb_B rb_F at this
  simp only [add_zero] at this
  rw [this]
  ring

/-! ## Expectations -/

lemma rb_set_int : {x : ℝ | ¬ rb_isInt x} = (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
  ext x
  show ¬ rb_isInt x ↔ x ∉ Set.range (Int.cast : ℤ → ℝ)
  simp only [Set.mem_range, rb_isInt]
  constructor
  · rintro h ⟨z, hz⟩; exact h ⟨z, hz.symm⟩
  · rintro h ⟨z, hz⟩; exact h ⟨z, hz.symm⟩

lemma rb_demand_int {μ : Measure ℝ} (hZ : μ (Set.range (Int.cast : ℤ → ℝ))ᶜ = 0)
    (S : DemandEnv μ) : ∀ᵐ ω ∂S.P, ∀ t, rb_isInt (S.D t ω) := by
  rw [ae_all_iff]
  intro t
  have hmeas : MeasurableSet (Set.range (Int.cast : ℤ → ℝ))ᶜ :=
    (Set.countable_range _).measurableSet.compl
  have h1 : S.P (S.D t ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ) = 0 := by
    have := Measure.map_apply (μ := S.P) (rb_D_meas S t) hmeas
    rw [S.law t, hZ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ rb_isInt (S.D t ω)} = S.D t ⁻¹' (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
    rw [← rb_set_int]; rfl
  rw [hset]; exact h1

lemma rb_mis_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] (hint : Integrable id μ)
    (hZ : ∀ᵐ x ∂μ, rb_isInt x) (h p : ℝ) (k : ℕ) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    mismatch μ h p ((k : ℝ) + u) =
      (1 - u) * mismatch μ h p (k : ℝ) + u * mismatch μ h p ((k : ℝ) + 1) := by
  unfold mismatch
  have e : (fun x => h * max 0 ((k : ℝ) + u - x) + p * max 0 (x - ((k : ℝ) + u))) =ᵐ[μ]
      fun x => (1 - u) * (h * max 0 ((k : ℝ) - x) + p * max 0 (x - (k : ℝ))) +
        u * (h * max 0 ((k : ℝ) + 1 - x) + p * max 0 (x - ((k : ℝ) + 1))) := by
    filter_upwards [hZ] with x hx
    obtain ⟨z, rfl⟩ := hx
    rcases le_or_gt z (k : ℤ) with hz | hz
    · have hz' : (z : ℝ) ≤ k := by exact_mod_cast hz
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ k + u - z),
        max_eq_left (by linarith : (z : ℝ) - (k + u) ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ k - z), max_eq_left (by linarith : (z : ℝ) - k ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ k + 1 - z),
        max_eq_left (by linarith : (z : ℝ) - (k + 1) ≤ 0)]
      ring
    · have hz1 : (k : ℤ) + 1 ≤ z := hz
      have hz' : (k : ℝ) + 1 ≤ z := by exact_mod_cast hz1
      rw [max_eq_left (by linarith : (k : ℝ) + u - z ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ z - (k + u)),
        max_eq_left (by linarith : (k : ℝ) - z ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ z - k),
        max_eq_left (by linarith : (k : ℝ) + 1 - z ≤ 0),
        max_eq_right (by linarith : (0 : ℝ) ≤ z - (k + 1))]
      ring
  rw [integral_congr_ae e, integral_add ((rb_int_mis μ hint h p _).const_mul _)
    ((rb_int_mis μ hint h p _).const_mul _), integral_const_mul, integral_const_mul]

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ)
    (hZ : μ (Set.range (Int.cast : ℤ → ℝ))ᶜ = 0) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ)
    (hh : 0 < h) (hp : 0 < p) (hw : 0 ≤ w) (S : DemandEnv μ) (k : ℕ) (u : ℝ) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    (avgCost S m h p w (fun _ _ => (k : ℝ) + u)).toReal =
      (1 - u) * (avgCost S m h p w (fun _ _ => (k : ℝ))).toReal +
        u * (avgCost S m h p w (fun _ _ => (k : ℝ) + 1)).toReal := by
  -- pathwise affinity, integrated
  have hP : ∀ n : ℕ, ∫ ω, packing m n (fun t => S.D t ω) (fun _ => (k : ℝ) + u) ∂S.P =
      (1 - u) * ∫ ω, packing m n (fun t => S.D t ω) (fun _ => (k : ℝ)) ∂S.P +
      u * ∫ ω, packing m n (fun t => S.D t ω) (fun _ => (k : ℝ) + 1) ∂S.P := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((rb_int_packing S hμ m hm n _).const_mul _)
        ((rb_int_packing S hμ m hm n _).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [rb_demand_int hZ S] with ω hω
    exact rb_path_affine m hm (fun t => S.D t ω) hω k u hu0 hu1 n
  obtain ⟨W0, hW0l, hW0c⟩ :=
    base_stock_average_cost μ hμ hint m hm h p w hh hp hw S (k : ℝ) (Nat.cast_nonneg k)
  obtain ⟨Wu, hWul, hWuc⟩ :=
    base_stock_average_cost μ hμ hint m hm h p w hh hp hw S ((k : ℝ) + u) (by positivity)
  obtain ⟨W1, hW1l, hW1c⟩ :=
    base_stock_average_cost μ hμ hint m hm h p w hh hp hw S ((k : ℝ) + 1) (by positivity)
  have hWeq : Wu = (1 - u) * W0 + u * W1 := by
    have hlim : Tendsto (fun n : ℕ =>
        (∫ ω, packing m n (fun t => S.D t ω) (fun _ => (k : ℝ) + u) ∂S.P) / n) atTop
        (𝓝 ((1 - u) * W0 + u * W1)) := by
      refine ((hW0l.const_mul (1 - u)).add (hW1l.const_mul u)).congr (fun n => ?_)
      rw [hP n]
      ring
    exact tendsto_nhds_unique hWul hlim
  have hWnn : ∀ (s W : ℝ), Tendsto (fun n : ℕ =>
      (∫ ω, packing m n (fun t => S.D t ω) (fun _ => s) ∂S.P) / n) atTop (𝓝 W) → 0 ≤ W :=
    fun s W hW => ge_of_tendsto hW (Eventually.of_forall (fun n =>
      div_nonneg (integral_nonneg (fun ω => rb_pk_nonneg m hm _ _ n)) (Nat.cast_nonneg n)))
  have hμZ : ∀ᵐ x ∂μ, rb_isInt x := by
    rw [ae_iff, rb_set_int]
    exact hZ
  have hg := rb_mis_affine μ hint hμZ h p k u hu0 hu1
  rw [hWuc, hW0c, hW1c,
    ENNReal.toReal_ofReal (add_nonneg (rb_mis_nonneg μ h p hh.le hp.le _)
      (mul_nonneg hw (hWnn _ _ hWul))),
    ENNReal.toReal_ofReal (add_nonneg (rb_mis_nonneg μ h p hh.le hp.le _)
      (mul_nonneg hw (hWnn _ _ hW0l))),
    ENNReal.toReal_ofReal (add_nonneg (rb_mis_nonneg μ h p hh.le hp.le _)
      (mul_nonneg hw (hWnn _ _ hW1l))), hg, hWeq]
  ring
