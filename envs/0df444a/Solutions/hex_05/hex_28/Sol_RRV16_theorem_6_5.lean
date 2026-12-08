-- Prove2me | solution 1 for RRV16.theorem_6_5
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T20:18:07.598143+00:00
-- url     : https://prove2.me/submissions/1171f151-aafe-4ffd-abe3-4d1265f90096

import Theorems.hex_ea.hex_a9.Thm_RRV16_theorem_3_4
import Theorems.hex_da.hex_1b.Thm_RRV16_lemma_4_6
import Theorems.hex_6c.hex_a0.Thm_RRV16_stopped_canonical_moment
import Theorems.hex_86.hex_f5.Thm_RRV16_theorem_4_2
import Theorems.hex_68.hex_9f.Thm_RRV16_lemma_6_4

open RRV16 MeasureTheory
open scoped ENNReal

-- Basic composition at zero failure probability gives finite loss on every supported transcript.
private theorem rrv65_other_view_ne_zero {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (k : ℕ) {v : S × List Y} (hv : v ∈ (view seed G (fun _ => True) false k).support) :
    (view seed G (fun _ => True) true k) v ≠ 0 := by
  classical
  let p := view seed G (fun _ => True) false k
  let q := view seed G (fun _ => True) true k
  let cap (u : S × List Y) := (schedule (G u.1) u.2).sum
  let bad := {u : S × List Y | (cap u : WithTop ℝ) < absLoss p q u}
  have hbasic := (theorem_3_4 k 0 0 le_rfl le_rfl).1 S Y seed G
  have hzero : p.toOuterMeasure bad = 0 := by
    change p.toOuterMeasure bad ≤ ENNReal.ofReal 0 at hbasic
    rw [ENNReal.ofReal_zero] at hbasic
    exact le_antisymm hbasic bot_le
  have hcap : absLoss p q v ≤ (cap v : WithTop ℝ) :=
    le_of_not_gt (fun h => Set.disjoint_left.mp ((p.toOuterMeasure_apply_eq_zero_iff bad).mp hzero) hv h)
  have hp : p v ≠ 0 := (p.mem_support_iff v).mp hv
  intro hz
  change q v = 0 at hz
  simp [absLoss, hp, hz] at hcap

-- Bound the predictable compensator and the squared-parameter sum.
private theorem rrv_compensator_bounds {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) :
    0 ≤ stoppedCompensator G b h ∧ stoppedCompensator G b h ≤ drift (schedule G h) := by
  constructor
  · apply List.sum_nonneg
    intro y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
    exact le_max_left _ _
  · unfold stoppedCompensator drift schedule
    rw [List.map_map]
    apply List.sum_le_sum
    intro i _
    apply max_le
    · exact div_nonneg (mul_nonneg (G.eps_nonneg _)
        (sub_nonneg.mpr (Real.one_le_exp (G.eps_nonneg _)))) (by norm_num)
    · exact lemma_4_6 G b _

private theorem rrv_energy_nonneg (es : List ℝ) : 0 ≤ energy es := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  exact sq_nonneg _

-- Write the discrete exponential moment as an integral.
private theorem rrv_pmf_lintegral {T : Type} [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : PMF T) (f : T → ℝ≥0∞) :
    (∫⁻ v, f v ∂p.toMeasure) = ∑' v, p v * f v := by
  classical
  calc
    _ = ∫⁻ v in p.support, f v ∂p.toMeasure := by rw [p.restrict_toMeasure_support]
    _ = ∑' v : p.support, p v * f v := by
      rw [lintegral_countable f p.support_countable]
      congr 1 with v
      rw [p.toMeasure_apply_singleton v (measurableSet_singleton _), mul_comm]
    _ = _ := by
      apply tsum_subtype_eq_of_support_subset (f := fun v : T => p v * f v) (s := p.support)
      intro v hv
      by_contra hn
      exact hv (by simp [(p.apply_eq_zero_iff v).mpr hn])

-- At the boundary in Equation (11), the range tail has probability at most δ/2.
private theorem rrv65_constants (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hd : 0 < δ)
    (hd' : δ < 1 / Real.exp 1) :
    let s := Real.sqrt (2 * (Real.log (110 * Real.exp 1) + 2 * Real.log (Real.log (n : ℝ) / δ)))
    1 ≤ s ∧ 2 * Real.sqrt (Real.exp 1) * (1 + 2*s*Real.log (n : ℝ)) *
      Real.exp (-(s^2)/2) ≤ δ / 2 := by
  let L := Real.log (n : ℝ)
  let y := L / δ
  let A := Real.log (110 * Real.exp 1)
  let s := Real.sqrt (2 * (A + 2 * Real.log y))
  change 1 ≤ s ∧ 2 * Real.sqrt (Real.exp 1) * (1 + 2*s*L) * Real.exp (-(s^2)/2) ≤ δ / 2
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL : 1/2 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hLp : 0 < L := by linarith
  have hy : 1 ≤ y := by
    apply (le_div_iff₀ hd).mpr
    have hδ' := (lt_div_iff₀ (Real.exp_pos _)).mp hd'
    nlinarith [mul_le_mul_of_nonneg_left he hd.le]
  have hyp : 0 < y := by linarith
  have hA₁ : 1 ≤ A := by
    dsimp [A]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 110)]
  have hA₂ : A ≤ 8 := by
    have h := Real.log_le_log (show (0:ℝ) < 110 by norm_num) (show (110:ℝ) ≤ 2^7 by norm_num)
    rw [Real.log_pow] at h
    dsimp [A]
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have hly := Real.log_nonneg hy
  have hsq : s^2 = 2*(A+2*Real.log y) := Real.sq_sqrt (by linarith)
  have hs₁ : 1 ≤ s := by nlinarith [Real.sqrt_nonneg (2 * (A + 2 * Real.log y))]
  have hs₂ : s ≤ 5*y := by
    apply le_of_not_gt
    intro hcontra
    have hdiff := mul_self_lt_mul_self (by positivity : 0 ≤ 5*y) hcontra
    nlinarith [Real.log_le_sub_one_of_pos hyp, mul_le_mul_of_nonneg_right hy hyp.le]
  have hexp : Real.exp (-(s^2)/2) = 1 / ((110 * Real.exp 1)*y^2) := by
    rw [hsq, show -(2*(A+2*Real.log y))/2 = -(A+(Real.log y + Real.log y)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log hyp, Real.exp_log (by positivity : 0 < 110*Real.exp 1)]
    ring
  have heroot : Real.sqrt (Real.exp 1) ≤ Real.exp 1 := by
    nlinarith [Real.sq_sqrt (Real.exp_pos 1).le, Real.sqrt_nonneg (Real.exp 1),
      mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 2) he, sq_nonneg (Real.sqrt (Real.exp 1) - 1)]
  have hyt : y*δ = L := div_mul_cancel₀ _ hd.ne'
  have hyl : 1 ≤ 2*y*L := by nlinarith [mul_le_mul_of_nonneg_right hy hLp.le]
  have hsL := mul_le_mul_of_nonneg_right hs₂ hLp.le
  have hlin : 1 + 2*s*L ≤ 12*y*L := by linarith
  refine ⟨hs₁, ?_⟩
  rw [hexp, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  calc
    2 * Real.sqrt (Real.exp 1) * (1+2*s*L) ≤ 2 * Real.exp 1 * (12*y*L) := by
      gcongr
    _ ≤ (δ/2) * (110*Real.exp 1*y^2) := by
      rw [← hyt]
      nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 1).le hd.le) (sq_nonneg y)]

-- Use the canonical moment and Theorem 4.2 on the interval 1/n ≤ √V ≤ 1.
private theorem rrv65_range_pmf {T : Type} (p : PMF T) (A V : T → ℝ)
    (hV : ∀ v, 0 ≤ V v)
    (hm : ∀ u : ℝ, (∑' v, p v * ENNReal.ofReal (Real.exp (u*A v - u^2/2*V v))) ≤ 1)
    (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / Real.exp 1) :
    p.toOuterMeasure {v | 1 / (n : ℝ)^2 ≤ V v ∧ V v ≤ 1 ∧
      Real.sqrt (2 * V v * (Real.log (110 * Real.exp 1) +
        2 * Real.log (Real.log n / δ))) ≤ |A v|} ≤ ENNReal.ofReal (δ/2) := by
  classical
  let : MeasurableSpace T := ⊤
  let B (v : T) := if 0 < V v then Real.sqrt (V v) else 1
  have hpos (v) : 0 < B v := by
    dsimp [B]
    split_ifs with hv
    · exact Real.sqrt_pos.2 hv
    · norm_num
  have hlarge (v) : V v ≤ B v ^ 2 := by
    dsimp [B]
    split_ifs with hv
    · rw [Real.sq_sqrt (hV v)]
    · linarith [hV v]
  let F (u : ℝ) (v : T) := Real.exp (u * A v - u ^ 2 / 2 * B v ^ 2)
  have hlin (u : ℝ) : (∫⁻ v, ENNReal.ofReal (F u v) ∂p.toMeasure) ≤ 1 := by
    rw [rrv_pmf_lintegral]
    refine le_trans (ENNReal.tsum_le_tsum (fun v => ?_)) (hm u)
    apply mul_le_mul_right (a := p v)
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hlarge v) (by positivity)) _
  have hnonneg (u : ℝ) : 0 ≤ᵐ[p.toMeasure] F u :=
    Filter.Eventually.of_forall (fun v => (Real.exp_pos _).le)
  have hint (u : ℝ) : Integrable (F u) p.toMeasure :=
    ⟨Measurable.of_discrete.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hnonneg u)).2 ((hlin u).trans_lt (by simp))⟩
  have hcanon (u : ℝ) : (∫ v, F u v ∂p.toMeasure) ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hint u) (hnonneg u), ENNReal.ofReal_one]
    exact hlin u
  let L := Real.log (110 * Real.exp 1) + 2 * Real.log (Real.log n / δ)
  let s := Real.sqrt (2*L)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : (0:ℝ) < n := by linarith
  obtain ⟨hs, hconst⟩ := rrv65_constants n hn δ hδ hδ'
  have htail := theorem_4_2 p.toMeasure A B Measurable.of_discrete Measurable.of_discrete
    (Filter.Eventually.of_forall hpos) hint hcanon (1/(n:ℝ)) s n (by positivity) hs hn₁
  have hprob := htail.trans hconst
  apply le_trans (p.toOuterMeasure_apply_le_toMeasure_apply _)
  apply le_trans (measure_mono (t := {v | s * B v ≤ |A v| ∧ 1/(n:ℝ) ≤ B v ∧ B v ≤
    (n:ℝ) * (1/(n:ℝ))}) ?_)
  · simpa only [ofReal_measureReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal hprob
  · rintro v ⟨hvlo, hvhi, hr⟩
    have hv : 0 < V v := lt_of_lt_of_le (by positivity : 0 < 1 / (n:ℝ)^2) hvlo
    change s * B v ≤ |A v| ∧ 1 / (n:ℝ) ≤ B v ∧ B v ≤ (n:ℝ) * (1/(n:ℝ))
    rw [show B v = Real.sqrt (V v) from if_pos hv]
    refine ⟨?_, ?_, ?_⟩
    · change Real.sqrt (2*L) * Real.sqrt (V v) ≤ |A v|
      rw [← Real.sqrt_mul' _ hv.le]
      change Real.sqrt (2 * V v * L) ≤ |A v| at hr
      rwa [mul_right_comm]
    · apply Real.le_sqrt_of_sq_le
      simpa [div_pow] using hvlo
    · rw [mul_one_div_cancel hn₀.ne']
      simpa using Real.sqrt_le_sqrt hvhi

private theorem rrv65_range_tail {S Y : Type} (seed : PMF S) (G : S → PureGame Y)
    (k n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / Real.exp 1) :
    let p := view seed G (fun _ => True) false k
    let q := view seed G (fun _ => True) true k
    let V (v : S × List Y) := energy (schedule (G v.1) v.2)
    p.toOuterMeasure {v | 1 / (n : ℝ)^2 ≤ V v ∧ V v ≤ 1 ∧
      Real.sqrt (2 * V v * (Real.log (110 * Real.exp 1) +
        2 * Real.log (Real.log n / δ))) ≤ |centeredLoss p q G false v|} ≤ ENNReal.ofReal (δ/2) := by
  apply rrv65_range_pmf _ _ _ _ _ n hn δ hδ hδ'
  · intro v
    exact rrv_energy_nonneg _
  · exact stopped_canonical_moment seed G (fun _ => True) false k

-- The fixed-scale odometer controls Equation (12), including the case V = 0.
private theorem rrv65_outside (k n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) :
    IsOdometer k (δ / 2) (fun es => ↑(drift es + radius (energy es) (1 / (n : ℝ)^2)
      (Real.log (4 * (Real.log n / Real.log 2) / δ)))) := by
  let r := Real.log n / Real.log 2
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hr : 1 ≤ r := (one_le_div hl).2 (Real.log_le_log (by norm_num) hn')
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let d := δ / (2 * r)
  have hd : 0 < d := div_pos hδ (mul_pos (by norm_num) hr0)
  have hhalf : d ≤ δ / 2 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith : 2 ≤ 2*r)
  have hd' : d < 1 / Real.exp 1 := lt_of_le_of_lt hhalf (by linarith)
  have harg : 2 / d = 4 * r / δ := by dsimp [d]; field_simp; ring
  have hn0 : 0 < (n : ℝ) := by linarith
  have h := lemma_6_4 k (1 / (n : ℝ)^2) d (by positivity) hd hd'
  rw [harg] at h
  intro S Y seed G
  exact (h S Y seed G).trans (ENNReal.ofReal_le_ofReal hhalf)

-- Split according to the realized energy and combine the two failure probabilities.
theorem solution (k n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ)
    (hδ' : δ < 1 / Real.exp 1) :
    IsOdometer k δ (fun es => ↑(advancedOdometer n δ es)) := by
  classical
  intro S Y seed G
  let p := view seed G (fun _ => True) false k
  let q := view seed G (fun _ => True) true k
  let es (v : S × List Y) := schedule (G v.1) v.2
  let V (v : S × List Y) := energy (es v)
  let x : ℝ := 1 / (n : ℝ)^2
  let L := Real.log (110 * Real.exp 1) + 2 * Real.log (Real.log n / δ)
  let ℓ := Real.log (4 * (Real.log n / Real.log 2) / δ)
  let A := centeredLoss p q G false
  let inner := {v : S × List Y | x ≤ V v ∧ V v ≤ 1 ∧
    Real.sqrt (2 * V v * L) ≤ |A v|}
  let outer := {v : S × List Y | ((drift (es v) + radius (V v) x ℓ : ℝ) : WithTop ℝ) <
    absLoss p q v}
  let bad := {v : S × List Y | (advancedOdometer n δ (es v) : WithTop ℝ) < absLoss p q v}
  have hin : p.toOuterMeasure inner ≤ ENNReal.ofReal (δ/2) :=
    rrv65_range_tail seed G k n hn δ hδ hδ'
  have hout : p.toOuterMeasure outer ≤ ENNReal.ofReal (δ/2) :=
    rrv65_outside k n hn δ hδ hδ' S Y seed G
  change p.toOuterMeasure bad ≤ ENNReal.ofReal δ
  have hcover : bad ∩ p.support ⊆ inner ∪ outer := by
    rintro v ⟨hbad, hv⟩
    change (advancedOdometer n δ (es v) : WithTop ℝ) < absLoss p q v at hbad
    by_cases hinrange : x ≤ V v ∧ V v ≤ 1
    · apply Or.inl
      refine ⟨hinrange.1, hinrange.2, ?_⟩
      have hp : p v ≠ 0 := (p.mem_support_iff v).mp hv
      have hq : q v ≠ 0 := rrv65_other_view_ne_zero seed G k hv
      have habs : absLoss p q v = ↑|Real.log ((p v).toReal / (q v).toReal)| := by
        simp [absLoss, hp, hq]
      rw [habs] at hbad
      have hexcess := WithTop.coe_lt_coe.mp hbad
      change drift (es v) + (if x ≤ V v ∧ V v ≤ 1 then Real.sqrt (2 * V v * L)
        else radius (V v) x ℓ) < _ at hexcess
      rw [if_pos hinrange] at hexcess
      let D := stoppedCompensator (G v.1) false v.2
      obtain ⟨hD₀, hD⟩ := rrv_compensator_bounds (G v.1) false v.2
      change 0 ≤ D at hD₀
      change D ≤ drift (es v) at hD
      have hsplit : Real.log ((p v).toReal / (q v).toReal) = A v + D := by
        simp [A, D, centeredLoss]
      have htri := abs_add_le (A v) D
      rw [← hsplit, abs_of_nonneg hD₀] at htri
      change Real.sqrt (2 * V v * L) ≤ |A v|
      linarith
    · apply Or.inr
      change ((drift (es v) + (if x ≤ V v ∧ V v ≤ 1 then Real.sqrt (2 * V v * L)
        else radius (V v) x ℓ) : ℝ) : WithTop ℝ) < absLoss p q v at hbad
      rw [if_neg hinrange] at hbad
      exact hbad
  calc
    p.toOuterMeasure bad ≤ p.toOuterMeasure (inner ∪ outer) := p.toOuterMeasure_mono hcover
    _ ≤ p.toOuterMeasure inner + p.toOuterMeasure outer := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ/2) + ENNReal.ofReal (δ/2) := add_le_add hin hout
    _ = ENNReal.ofReal δ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
