-- Prove2me | solution 1 for SmallBufferQueues.bounded_drift_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:53:37.034537+00:00
-- url     : https://prove2.me/submissions/40062292-f5c0-4fa5-8671-1d690dcfb0f4

import Mathlib

open MeasureTheory ProbabilityTheory Real

/-- A first-moment bound for an adapted process with bounded jumps and negative drift. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (X : ℕ → Ω → ℝ) (had : StronglyAdapted ℱ X) (hnn : ∀ k ω, 0 ≤ X k ω)
    (A B α β : ℝ) (hB : 0 < B) (hα : 0 < α)
    (hbound : ∀ k ω, X k ω ≤ A + k * B)
    (hjump : ∀ k ω, |X (k+1) ω - X k ω| ≤ B)
    (hneg : ∀ k, ∀ᵐ ω ∂μ, β ≤ X k ω → (μ[fun v => X (k+1) v - X k v | ℱ k]) ω ≤ -α) :
    ∃ M : ℝ, ∀ k, ∫ ω, X k ω ∂μ ≤ M := by
  let c := min (1/B) (min (α/(2*B^2)) (1/α))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcB : c*B ≤ 1 := (le_div_iff₀ hB).mp (min_le_left ..)
  have hcα : c*α ≤ 1 := (le_div_iff₀ hα).mp ((min_le_right ..).trans (min_le_right ..))
  have hc2 : c*(2*B^2) ≤ α := (le_div_iff₀ (by positivity : 0 < 2*B^2)).mp
    ((min_le_right ..).trans (min_le_left ..))
  let F := fun k ω => exp (c * X k ω)
  let d := fun k ω => X (k+1) ω - X k ω
  have hf k : StronglyMeasurable[ℱ k] (F k) :=
    (measurable_const.mul (had k).measurable).exp.stronglyMeasurable
  have hx k : StronglyMeasurable (X k) := (had k).mono (ℱ.le k)
  have hd k : StronglyMeasurable (d k) := (hx _).sub (hx _)
  let H := fun k : ℕ => exp (c * (A + k*B))
  have hF k ω : F k ω ≤ H k := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbound k ω) hc.le)
  have fint k : Integrable (F k) μ := by
    apply Integrable.of_bound ((hf k).mono (ℱ.le k)).aestronglyMeasurable (H k)
    exact .of_forall fun ω => by simpa [Real.norm_eq_abs,F,abs_of_pos (exp_pos _)] using hF k ω
  have dint k : Integrable (d k) μ := Integrable.of_bound (hd k).aestronglyMeasurable B
    (.of_forall (hjump k))
  have fdint k : Integrable (F k * d k) μ := by
    apply Integrable.of_bound (((hf k).mono (ℱ.le k)).mul (hd k)).aestronglyMeasurable (H k*B)
    filter_upwards with ω
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,F,abs_of_pos (exp_pos _)] using
      mul_le_mul (hF k ω) (hjump k ω) (abs_nonneg _) (exp_pos _).le
  let L := 1 + (c*B)^2
  let K := exp (c*β)*(B+α)
  have recu (k : ℕ) :
      (∫ ω, F (k+1) ω ∂μ) ≤ (L-c*α)*(∫ ω, F k ω ∂μ) + c*K := by
    have point ω : F (k+1) ω ≤ L * F k ω + c * (F k * d k) ω := by
      have hab : |c*d k ω| ≤ c*B := by rw [abs_mul,abs_of_pos hc]; gcongr; exact hjump k ω
      have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hab.trans hcB))).2
      have hs : (c*d k ω)^2 ≤ (c*B)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
      have hf' : F (k+1) ω = F k ω * exp (c*d k ω) := by
        dsimp [F,d]; rw [← exp_add]; congr 1; ring
      rw [hf']
      dsimp only [Pi.mul_apply,L]
      nlinarith [mul_le_mul_of_nonneg_left (show exp (c*d k ω) ≤ 1 + c*d k ω + (c*B)^2 by linarith)
        (exp_pos (c*X k ω)).le, show 0 < F k ω from exp_pos _]
    have hu := integral_mono (fint _) (((fint k).const_mul L).add ((fdint k).const_mul c)) point
    simp only [Pi.add_apply] at hu
    rw [integral_add ((fint k).const_mul L) ((fdint k).const_mul c),integral_const_mul,integral_const_mul] at hu
    have hcon := condExp_mul_of_stronglyMeasurable_left (hf k) (fdint k) (dint k)
    have hcint : Integrable ((F k) * μ[d k | ℱ k]) μ := integrable_condExp.congr hcon
    have he : (∫ ω, (F k * d k) ω ∂μ) = ∫ ω, ((F k) * μ[d k | ℱ k]) ω ∂μ := by
      rw [← integral_congr_ae hcon,integral_condExp (ℱ.le k)]
    have hle : μ[d k | ℱ k] ≤ᵐ[μ] (fun _ => B) := by
      have h := condExp_mono (m := ℱ k) (dint k) (integrable_const B (μ := μ))
        (.of_forall fun ω => (le_abs_self (d k ω)).trans (hjump k ω))
      rwa [condExp_const (ℱ.le k)] at h
    have hweight : (F k * μ[d k | ℱ k]) ≤ᵐ[μ] (fun ω => -α * F k ω + K) := by
      filter_upwards [hle,hneg k] with ω hω hdω
      change F k ω * _ ≤ _
      have hpos : 0 ≤ F k ω := (exp_pos _).le
      by_cases hh : β ≤ X k ω
      · have hh' := mul_le_mul_of_nonneg_left (hdω hh) hpos
        have hK : 0 ≤ K := by dsimp [K]; positivity
        change F k ω * (μ[d k | ℱ k]) ω ≤ _ at hh'
        linarith
      · have hsmall : F k ω ≤ exp (c*β) := exp_le_exp.mpr (by gcongr; exact le_of_not_ge hh)
        nlinarith [mul_le_mul_of_nonneg_left hω hpos,
          mul_le_mul_of_nonneg_right hsmall (show 0 ≤ B+α by linarith),
          show K = exp (c*β)*(B+α) from rfl]
    have hw := integral_mono_ae hcint (((fint k).const_mul (-α)).add (integrable_const K)) hweight
    simp only [Pi.add_apply] at hw
    rw [integral_add ((fint k).const_mul (-α)) (integrable_const K),integral_const_mul, integral_const] at hw
    simp only [probReal_univ,one_smul] at hw
    rw [← he] at hw
    linarith [mul_le_mul_of_nonneg_left hw hc.le]
  let R := max (H 0) (2*K/α)
  have hR : 2*K ≤ R*α := (div_le_iff₀ hα).mp (le_max_right ..)
  have hRpos : 0 ≤ R := (exp_pos _).le.trans (le_max_left ..)
  have hl : 0 ≤ L-c*α := by dsimp [L]; nlinarith [sq_nonneg (c*B)]
  have hsl : (c*B)^2 ≤ c*α/2 := by nlinarith [mul_le_mul_of_nonneg_left hc2 hc.le]
  have hunif k : (∫ ω, F k ω ∂μ) ≤ R := by
    induction k with
    | zero =>
      have h := integral_mono (fint 0) (integrable_const (H 0) (μ := μ)) (hF 0)
      exact (by simpa using h : (∫ ω, F 0 ω ∂μ) ≤ H 0).trans (le_max_left ..)
    | succ k ih =>
      apply (recu k).trans
      dsimp only [L] at *
      nlinarith [mul_le_mul_of_nonneg_left ih hl, mul_le_mul_of_nonneg_right hsl hRpos,
        mul_le_mul_of_nonneg_left hR hc.le]
  refine ⟨R/c, fun k => (le_div_iff₀ hc).mpr ?_⟩
  have xi : Integrable (X k) μ := Integrable.of_bound (hx k).aestronglyMeasurable (A+k*B)
    (.of_forall fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (hnn k ω)] using hbound k ω)
  have h := integral_mono (xi.const_mul c) (fint k) (fun ω => (Real.add_one_le_exp (c*X k ω)).trans' (by linarith : c*X k ω ≤ c*X k ω+1))
  rw [integral_const_mul] at h
  simpa [mul_comm] using h.trans (hunif k)
