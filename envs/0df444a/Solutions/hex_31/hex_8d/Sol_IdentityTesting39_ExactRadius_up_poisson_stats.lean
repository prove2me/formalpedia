-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.up_poisson_stats
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:48:42.04469+00:00
-- url     : https://prove2.me/submissions/1f61b1d9-c943-451f-93ce-718e9556ce1c

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace UPPois

noncomputable def pm (r : ℝ≥0) (k : ℕ) : ℝ := Real.exp (-(r:ℝ)) * (r:ℝ)^k / (k)!

lemma pm_succ (r : ℝ≥0) (k : ℕ) : pm r (k+1) * ((k:ℝ)+1) = (r:ℝ) * pm r k := by
  unfold pm
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

lemma pm_nonneg (r : ℝ≥0) (k : ℕ) : 0 ≤ pm r k := by unfold pm; positivity

lemma hs_of {f g : ℕ → ℝ} {a b : ℝ} (h : HasSum f a) (hf : ∀ k, f k = g k) (ha : a = b) :
    HasSum g b := by
  have : f = g := funext hf
  subst this; subst ha; exact h

lemma shift {r : ℝ≥0} {g : ℕ → ℝ} {S : ℝ} (h : HasSum (fun k => pm r k * g (k+1)) S) :
    HasSum (fun k => pm r k * ((k:ℝ) * g k)) ((r:ℝ) * S) := by
  rw [← hasSum_nat_add_iff' 1]
  refine hs_of (h.mul_left (r:ℝ)) (fun k => ?_) (by simp)
  push_cast
  rw [← mul_assoc (pm r (k+1)), pm_succ]; ring

lemma m0 (r : ℝ≥0) : HasSum (fun k => pm r k) 1 := by
  have := ProbabilityTheory.hasSum_one_poissonMeasure r
  exact this

lemma m1 (r : ℝ≥0) : HasSum (fun k => pm r k * (k:ℝ)) (r:ℝ) := by
  have := shift (g := fun _ => (1:ℝ)) (by simpa using m0 r)
  simpa using this

lemma m2 (r : ℝ≥0) : HasSum (fun k => pm r k * (k:ℝ)^2) ((r:ℝ)^2 + r) := by
  have h : HasSum (fun k => pm r k * (((k+1 : ℕ) : ℝ))) ((r:ℝ) + 1) := by
    have := (m1 r).add (m0 r)
    convert this using 1; ext k; push_cast; ring
  have := shift (g := fun k => (k:ℝ)) h
  convert this using 1
  · ext k; ring
  · ring

lemma m3 (r : ℝ≥0) : HasSum (fun k => pm r k * (k:ℝ)^3) ((r:ℝ)^3 + 3*r^2 + r) := by
  have h : HasSum (fun k => pm r k * (((k+1 : ℕ) : ℝ))^2) (((r:ℝ)^2 + r) + 2*r + 1) := by
    have := ((m2 r).add ((m1 r).mul_left 2)).add (m0 r)
    convert this using 1; ext k; push_cast; ring
  have := shift (g := fun k => (k:ℝ)^2) h
  convert this using 1
  · ext k; ring
  · ring

lemma m4 (r : ℝ≥0) : HasSum (fun k => pm r k * (k:ℝ)^4)
    ((r:ℝ)^4 + 6*r^3 + 7*r^2 + r) := by
  have h : HasSum (fun k => pm r k * (((k+1 : ℕ) : ℝ))^3)
      (((r:ℝ)^3 + 3*r^2 + r) + 3*((r:ℝ)^2 + r) + 3*r + 1) := by
    have := (((m3 r).add ((m2 r).mul_left 3)).add ((m1 r).mul_left 3)).add (m0 r)
    convert this using 1; ext k; push_cast; ring
  have := shift (g := fun k => (k:ℝ)^3) h
  convert this using 1
  · ext k; ring
  · ring

/-- moments of a degree-4 polynomial -/
lemma poly4 (r : ℝ≥0) (c0 c1 c2 c3 c4 : ℝ) :
    HasSum (fun k => pm r k * (c0 + c1*k + c2*(k:ℝ)^2 + c3*(k:ℝ)^3 + c4*(k:ℝ)^4))
      (c0 + c1*r + c2*((r:ℝ)^2 + r) + c3*((r:ℝ)^3 + 3*r^2 + r) +
        c4*((r:ℝ)^4 + 6*r^3 + 7*r^2 + r)) := by
  have := (((((m0 r).mul_left c0).add ((m1 r).mul_left c1)).add ((m2 r).mul_left c2)).add
    ((m3 r).mul_left c3)).add ((m4 r).mul_left c4)
  exact hs_of this (fun k => by ring) (by ring)

lemma integral_eq (r : ℝ≥0) (f : ℕ → ℝ) : ∫ k, f k ∂(poissonMeasure r) = ∑' k, pm r k * f k := by
  rw [integral_poissonMeasure]; rfl

/-- Statistics of a quadratic function of a Poisson variable. -/
lemma quad_stats (r : ℝ≥0) (c0 c1 c2 : ℝ) :
    let f : ℕ → ℝ := fun k => c0 + c1*k + c2*(k:ℝ)^2
    MemLp f 2 (poissonMeasure r) ∧
    ∫ k, f k ∂(poissonMeasure r) = c0 + c1*r + c2*((r:ℝ)^2 + r) ∧
    variance f (poissonMeasure r) =
      c1^2*r + 2*c1*c2*(2*(r:ℝ)^2 + r) + c2^2*(4*(r:ℝ)^3 + 6*r^2 + r) := by
  intro f
  have hsq : HasSum (fun k => pm r k * (f k)^2)
      (c0^2 + (2*c0*c1)*r + (c1^2 + 2*c0*c2)*((r:ℝ)^2 + r) + (2*c1*c2)*((r:ℝ)^3 + 3*r^2 + r) +
        c2^2*((r:ℝ)^4 + 6*r^3 + 7*r^2 + r)) := by
    convert poly4 r (c0^2) (2*c0*c1) (c1^2 + 2*c0*c2) (2*c1*c2) (c2^2) using 1
    ext k; simp only [f]; ring
  have hf : HasSum (fun k => pm r k * f k) (c0 + c1*r + c2*((r:ℝ)^2 + r)) := by
    convert poly4 r c0 c1 c2 0 0 using 1
    · ext k; simp only [f]; ring
    · ring
  have hint2 : Integrable (fun k => (f k)^2) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hsq.summable.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; rfl
  have hmem : MemLp f 2 (poissonMeasure r) :=
    (memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)).mpr hint2
  have hI : ∫ k, f k ∂(poissonMeasure r) = c0 + c1*r + c2*((r:ℝ)^2 + r) := by
    rw [integral_eq]; exact hf.tsum_eq
  have hI2 : ∫ k, (f ^ 2) k ∂(poissonMeasure r) = c0^2 + (2*c0*c1)*r + (c1^2 + 2*c0*c2)*((r:ℝ)^2 + r) +
      (2*c1*c2)*((r:ℝ)^3 + 3*r^2 + r) + c2^2*((r:ℝ)^4 + 6*r^3 + 7*r^2 + r) := by
    rw [integral_eq]; exact hsq.tsum_eq
  refine ⟨hmem, hI, ?_⟩
  rw [variance_eq_sub hmem, hI2, hI]
  ring

end UPPois


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace UPPois

lemma pi_stat {ι : Type} [Fintype ι] (lam : ι → ℝ≥0) (f : ι → ℕ → ℝ)
    (hf : ∀ i, MemLp (f i) 2 (poissonMeasure (lam i))) :
    MemLp (fun X : ι → ℕ => ∑ i, f i (X i)) 2 (Measure.pi fun i => poissonMeasure (lam i)) ∧
    ∫ X, ∑ i, f i (X i) ∂(Measure.pi fun i => poissonMeasure (lam i)) =
      ∑ i, ∫ k, f i k ∂(poissonMeasure (lam i)) ∧
    variance (fun X : ι → ℕ => ∑ i, f i (X i)) (Measure.pi fun i => poissonMeasure (lam i)) =
      ∑ i, variance (f i) (poissonMeasure (lam i)) := by
  set P := Measure.pi fun i => poissonMeasure (lam i)
  have hmp : ∀ i, MeasurePreserving (fun X : ι → ℕ => X i) P (poissonMeasure (lam i)) :=
    fun i => measurePreserving_eval _ i
  have hF : ∀ i, MemLp (fun X : ι → ℕ => f i (X i)) 2 P := fun i => (hf i).comp_measurePreserving (hmp i)
  have hfun : (fun X : ι → ℕ => ∑ i, f i (X i)) = ∑ i, (fun X : ι → ℕ => f i (X i)) := by
    ext X; simp [Finset.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact memLp_finsetSum' _ fun i _ => hF i
  · rw [integral_finsetSum _ fun i _ => (hF i).integrable one_le_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_comp_eval (Measurable.of_discrete.aestronglyMeasurable)
  · rw [hfun, IndepFun.variance_sum (fun i _ => hF i)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [variance_eq_integral (hF i).aemeasurable,
        variance_eq_integral Measurable.of_discrete.aemeasurable]
      have h1 : P[fun X : ι → ℕ => f i (X i)] = ∫ k, f i k ∂(poissonMeasure (lam i)) :=
        integral_comp_eval (Measurable.of_discrete.aestronglyMeasurable)
      rw [h1]
      exact integral_comp_eval (μ := fun i => poissonMeasure (lam i)) (i := i) (f := fun k : ℕ => (f i k - ∫ m, f i m ∂(poissonMeasure (lam i)))^2)
        (Measurable.of_discrete.aestronglyMeasurable)
    · intro i _ j _ hij
      have hind : iIndepFun (fun i (X : ι → ℕ) => f i (X i)) P :=
        iIndepFun_pi (X := f) (fun i => Measurable.of_discrete.aemeasurable)
      exact hind.indepFun hij

end UPPois


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat
open IdentityTesting39.ExactRadius

theorem solution {ι : Type} [Fintype ι] (n : ℝ) (p q a b : ι → ℝ)
    (hn : 0 ≤ n) (hp : ∀ i, 0 ≤ p i) :
    MemLp (linearStatistic q a n) 2 (poissonExperiment n p) ∧
    MemLp (quadraticStatistic q b n) 2 (poissonExperiment n p) ∧
    MemLp (varianceStatistic a) 2 (poissonExperiment n p) ∧
    (∫ X, linearStatistic q a n X ∂poissonExperiment n p) = n * ∑ i, a i * (p i - q i) ∧
    variance (linearStatistic q a n) (poissonExperiment n p) = n * ∑ i, (a i)^2 * p i ∧
    (∫ X, quadraticStatistic q b n X ∂poissonExperiment n p) =
      n^2 * ∑ i, b i * (p i - q i)^2 ∧
    variance (quadraticStatistic q b n) (poissonExperiment n p) =
      2*n^2*(∑ i, (b i)^2*(p i)^2) + 4*n^3*(∑ i, (b i)^2*p i*(p i-q i)^2) ∧
    (∫ X, varianceStatistic a X ∂poissonExperiment n p) = n * ∑ i, (a i)^2 * p i ∧
    variance (varianceStatistic a) (poissonExperiment n p) = n * ∑ i, (a i)^4 * p i := by
  set lam : ι → ℝ≥0 := fun i => Real.toNNReal (n * p i) with hlam
  have hl : ∀ i, ((lam i : ℝ≥0) : ℝ) = n * p i := fun i =>
    Real.coe_toNNReal _ (mul_nonneg hn (hp i))
  have hP : poissonExperiment n p = Measure.pi fun i => poissonMeasure (lam i) := rfl
  -- linear
  let fL : ι → ℕ → ℝ := fun i k => (-(a i * n * q i)) + a i * k + 0 * (k:ℝ)^2
  have eL : linearStatistic q a n = fun X => ∑ i, fL i (X i) := by
    funext X; unfold linearStatistic; exact Finset.sum_congr rfl fun i _ => by simp only [fL]; ring
  let fQ : ι → ℕ → ℝ := fun i k => b i * (n * q i)^2 + (-(b i * (2 * n * q i + 1))) * k +
    b i * (k:ℝ)^2
  have eQ : quadraticStatistic q b n = fun X => ∑ i, fQ i (X i) := by
    funext X; unfold quadraticStatistic; exact Finset.sum_congr rfl fun i _ => by simp only [fQ]; ring
  let fV : ι → ℕ → ℝ := fun i k => 0 + (a i)^2 * k + 0 * (k:ℝ)^2
  have eV : varianceStatistic a = fun X => ∑ i, fV i (X i) := by
    funext X; unfold varianceStatistic; exact Finset.sum_congr rfl fun i _ => by simp only [fV]; ring
  have SL := fun i => UPPois.quad_stats (lam i) (-(a i * n * q i)) (a i) 0
  have SQ := fun i => UPPois.quad_stats (lam i) (b i * (n * q i)^2) (-(b i * (2 * n * q i + 1))) (b i)
  have SV := fun i => UPPois.quad_stats (lam i) 0 ((a i)^2) 0
  obtain ⟨mL, iL, vL⟩ := UPPois.pi_stat lam fL (fun i => (SL i).1)
  obtain ⟨mQ, iQ, vQ⟩ := UPPois.pi_stat lam fQ (fun i => (SQ i).1)
  obtain ⟨mV, iV, vV⟩ := UPPois.pi_stat lam fV (fun i => (SV i).1)
  rw [hP, eL, eQ, eV]
  refine ⟨mL, mQ, mV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iL, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(SL i).2.1, hl]; ring
  · rw [vL, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(SL i).2.2, hl]; ring
  · rw [iQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(SQ i).2.1, hl]; ring
  · rw [vQ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(SQ i).2.2, hl]; ring
  · rw [iV, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(SV i).2.1, hl]; ring
  · rw [vV, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [(SV i).2.2, hl]; ring
