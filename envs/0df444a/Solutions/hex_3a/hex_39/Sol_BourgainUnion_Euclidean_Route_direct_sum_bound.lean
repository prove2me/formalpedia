-- Prove2me | solution 1 for BourgainUnion.Euclidean.Route.direct_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:42:23.946897+00:00
-- url     : https://prove2.me/submissions/b201ae65-57e8-4fa2-96d5-f8d2481f603d

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Theorems.hex_c7.hex_cf.Thm_HilbertEmbedding_exists_linearIsometry_l2

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

/-- `ℓ²(ℕ)` is separable: it is the closure of the span of the unit vectors. -/
lemma td_separable_H2 : TopologicalSpace.SeparableSpace H2 := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  let s : Set H2 := Set.range (fun i : ℕ => lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ))
  have hs : TopologicalSpace.IsSeparable s := (Set.countable_range _).isSeparable
  have hspan := (hs.span (R := ℝ)).closure
  refine hspan.mono ?_
  intro f _
  have hsum := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) f
  apply mem_closure_of_tendsto hsum
  refine Filter.Eventually.of_forall (fun F => ?_)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  have : lp.single 2 i (f i : ℝ) = (f i : ℝ) • lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
    rw [← lp.single_smul]; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Separability of an `L²` product. -/
lemma td_separable_prod (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace (WithLp 2 (E × F)) := by
  rw [← TopologicalSpace.isSeparable_univ_iff]
  have h := TopologicalSpace.isSeparable_range
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous
  have hr : Set.range (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm = Set.univ :=
    Set.range_eq_univ.2 (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.surjective
  rw [hr] at h
  exact h

/-- Pairing a map into `ℓ²` with a map into a separable Hilbert space, adding squared distances. -/
lemma td_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] {X : Type*} (A : X → H2) (B : X → E) :
    ∃ G : X → H2, ∀ x y, dist (G x) (G y) ^ 2 = dist (A x) (A y) ^ 2 + dist (B x) (B y) ^ 2 := by
  have := td_separable_H2
  have := td_separable_prod H2 E
  obtain ⟨T⟩ := HilbertEmbedding.exists_linearIsometry_l2 (WithLp 2 (H2 × E))
  refine ⟨fun x => T (WithLp.toLp 2 (A x, B x)), fun x y => ?_⟩
  rw [T.isometry.dist_eq, WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity)]
  rfl

/-- `(infDist x s - infDist y s)^2 ≤ dist x y ^ 2`. -/
lemma td_infDist_sq {X : Type*} [PseudoMetricSpace X] (S : Set X) (x y : X) :
    (Metric.infDist x S - Metric.infDist y S) ^ 2 ≤ dist x y ^ 2 := by
  have h1 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := S)
  have h2 := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := S)
  rw [dist_comm y x] at h2
  have : |Metric.infDist x S - Metric.infDist y S| ≤ dist x y :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  calc (Metric.infDist x S - Metric.infDist y S) ^ 2
      = |Metric.infDist x S - Metric.infDist y S| ^ 2 := (sq_abs _).symm
    _ ≤ dist x y ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

/-- The one-variable minimization in Lemma B.1. -/
lemma td_quad (C v d p r : ℝ) (hC : 0 < C) (hv : 0 < v) (hr : 0 ≤ r) (hp : 0 ≤ p)
    (hpd : d - C * r ≤ p) (hd : 0 ≤ d) : v * d ^ 2 ≤ (C ^ 2 + v) * (p ^ 2 + v * r ^ 2) := by
  by_cases h : d - C * r ≤ 0
  · have h1 : d ^ 2 ≤ C ^ 2 * r ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hv.le
    nlinarith [mul_nonneg hv.le (sq_nonneg p), mul_nonneg (sq_nonneg C) (sq_nonneg p),
      mul_nonneg (mul_nonneg hv.le hv.le) (sq_nonneg r)]
  · push Not at h
    have h1 : (d - C * r) ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ h.le hpd 2
    nlinarith [sq_nonneg (C * d - (C ^ 2 + v) * r)]

/-- Crossing lower bound: `d(a,b) ≤ ‖F a - F b‖ + (s+1) d(b, A)` when `F` is isometric on `A` and
`s`-Lipschitz across. -/
lemma td_cross_lower {X : Type*} [PseudoMetricSpace X] (A : Set X) (hA : A.Nonempty)
    (F : X → H2) (s : ℝ) (hs : 1 ≤ s)
    (hiso : ∀ x ∈ A, ∀ y ∈ A, dist (F x) (F y) = dist x y)
    (x y : X) (hx : x ∈ A) (hcross : ∀ a ∈ A, dist (F a) (F y) ≤ s * dist a y) :
    dist x y ≤ dist (F x) (F y) + (s + 1) * Metric.infDist y A := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε / (s + 1) := by positivity
  obtain ⟨a, ha, hya⟩ := (Metric.infDist_lt_iff hA).1
    (show Metric.infDist y A < Metric.infDist y A + ε / (s + 1) by linarith)
  have h1 : dist x y ≤ dist x a + dist a y := dist_triangle _ _ _
  have h2 : dist x a = dist (F x) (F a) := (hiso x hx a ha).symm
  have h3 : dist (F x) (F a) ≤ dist (F x) (F y) + dist (F a) (F y) := by
    have := dist_triangle (F x) (F y) (F a); rw [dist_comm (F y) (F a)] at this; exact this
  have h4 := hcross a ha
  have h5 : dist a y < Metric.infDist y A + ε / (s + 1) := by rwa [dist_comm]
  have h6 : (s + 1) * (ε / (s + 1)) = ε := by field_simp
  have h7 : 0 ≤ dist a y := dist_nonneg
  nlinarith

theorem solution {X : Type*} [PseudoMetricSpace X] (A B : Set X)
    (hAB : Disjoint A B) (hcov : A ∪ B = Set.univ) (hA : A.Nonempty) (hB : B.Nonempty)
    (fA fB FA FB : X → H2)
    (hisoA : ∀ x ∈ A, ∀ y ∈ A, dist (fA x) (fA y) = dist x y)
    (hisoB : ∀ x ∈ B, ∀ y ∈ B, dist (fB x) (fB y) = dist x y)
    (hextA : Set.EqOn FA fA A) (hextB : Set.EqOn FB fB B)
    (t s v : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hv : 0 < v) (hvcap : v ≤ (s+1)^2)
    (hFA : LipOn t FA B) (hFB : LipOn t FB A)
    (hcrossA : ∀ a ∈ A, ∀ b ∈ B, dist (FA a) (FA b) ≤ s * dist a b)
    (hcrossB : ∀ a ∈ A, ∀ b ∈ B, dist (FB a) (FB b) ≤ s * dist a b) :
    Embeds (X := X)
      (Real.sqrt (max (1+t^2+v) (2*s^2+2*v) * ((s+1)^2+v) / (2*v))) := by
  set C : ℝ := s + 1 with hCdef
  set M : ℝ := max (1+t^2+v) (2*s^2+2*v) with hMdef
  have hC : 0 < C := by linarith
  have hM1 : 1 + t^2 + v ≤ M := le_max_left _ _
  have hM2 : 2*s^2 + 2*v ≤ M := le_max_right _ _
  set dA : X → ℝ := fun x => Metric.infDist x A
  set dB : X → ℝ := fun x => Metric.infDist x B
  have := td_separable_H2
  obtain ⟨G1, hG1⟩ := td_pair FA FB
  obtain ⟨G2, hG2⟩ := td_pair G1 (fun x => Real.sqrt v * dA x)
  obtain ⟨G3, hG3⟩ := td_pair G2 (fun x => Real.sqrt v * dB x)
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hreal : ∀ a b : ℝ, dist (Real.sqrt v * a) (Real.sqrt v * b) ^ 2 = v * (a - b) ^ 2 := by
    intro a b
    rw [Real.dist_eq, sq_abs, ← mul_sub, mul_pow, hsv]
  have hΔ : ∀ x y, dist (G3 x) (G3 y) ^ 2 = dist (FA x) (FA y) ^ 2 + dist (FB x) (FB y) ^ 2
      + v * (dA x - dA y) ^ 2 + v * (dB x - dB y) ^ 2 := by
    intro x y
    rw [hG3, hG2, hG1, hreal, hreal]
  have hmemA : ∀ x, x ∉ A → x ∈ B := by
    intro x hx
    have : x ∈ A ∪ B := by rw [hcov]; exact Set.mem_univ _
    rcases this with h | h
    · exact absurd h hx
    · exact h
  have hdA0 : ∀ x ∈ A, dA x = 0 := fun x hx => Metric.infDist_zero_of_mem hx
  have hdB0 : ∀ x ∈ B, dB x = 0 := fun x hx => Metric.infDist_zero_of_mem hx
  have hdAsq := td_infDist_sq A
  have hdBsq := td_infDist_sq B
  -- squared upper bound
  have hup : ∀ x y, dist (G3 x) (G3 y) ^ 2 ≤ M * dist x y ^ 2 := by
    intro x y
    rw [hΔ]
    have hd0 : 0 ≤ dist x y := dist_nonneg
    have e1 := hdAsq x y
    have e2 := hdBsq x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have a1 : dist (FA x) (FA y) = dist x y := by rw [hextA hx, hextA hy]; exact hisoA x hx y hy
      have a2 : dist (FB x) (FB y) ≤ t * dist x y := hFB x hx y hy
      rw [hdA0 x hx, hdA0 y hy, a1]
      have : dist (FB x) (FB y) ^ 2 ≤ t ^ 2 * dist x y ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg a2 2
      nlinarith
    · have hyB := hmemA y hy
      have a1 := hcrossA x hx y hyB
      have a2 := hcrossB x hx y hyB
      have b1 : dist (FA x) (FA y) ^ 2 ≤ s ^ 2 * dist x y ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg a1 2
      have b2 : dist (FB x) (FB y) ^ 2 ≤ s ^ 2 * dist x y ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg a2 2
      nlinarith
    · have hxB := hmemA x hx
      have a1 := hcrossA y hy x hxB
      have a2 := hcrossB y hy x hxB
      rw [dist_comm y x, dist_comm (FA y), dist_comm (FB y)] at *
      have b1 : dist (FA x) (FA y) ^ 2 ≤ s ^ 2 * dist x y ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg a1 2
      have b2 : dist (FB x) (FB y) ^ 2 ≤ s ^ 2 * dist x y ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg a2 2
      nlinarith
    · have hxB := hmemA x hx
      have hyB := hmemA y hy
      have a1 : dist (FB x) (FB y) = dist x y := by rw [hextB hxB, hextB hyB]; exact hisoB x hxB y hyB
      have a2 : dist (FA x) (FA y) ≤ t * dist x y := hFA x hxB y hyB
      rw [hdB0 x hxB, hdB0 y hyB, a1]
      have : dist (FA x) (FA y) ^ 2 ≤ t ^ 2 * dist x y ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ dist_nonneg a2 2
      nlinarith
  -- squared lower bound
  have hisoFA : ∀ x ∈ A, ∀ y ∈ A, dist (FA x) (FA y) = dist x y := by
    intro x hx y hy; rw [hextA hx, hextA hy]; exact hisoA x hx y hy
  have hisoFB : ∀ x ∈ B, ∀ y ∈ B, dist (FB x) (FB y) = dist x y := by
    intro x hx y hy; rw [hextB hx, hextB hy]; exact hisoB x hx y hy
  have hcrossdir : ∀ x ∈ A, ∀ y ∈ B,
      2 * v * dist x y ^ 2 ≤ (C ^ 2 + v) * dist (G3 x) (G3 y) ^ 2 := by
    intro x hx y hy
    rw [hΔ, hdA0 x hx, hdB0 y hy]
    have l1 := td_cross_lower A hA FA s hs hisoFA x y hx (fun a ha => hcrossA a ha y hy)
    have l2 := td_cross_lower B hB FB s hs hisoFB y x hy
      (fun b hb => by rw [dist_comm (FB b), dist_comm b]; exact hcrossB x hx b hb)
    rw [dist_comm y x, dist_comm (FB y)] at l2
    have q1 := td_quad C v (dist x y) (dist (FA x) (FA y)) (dA y) hC hv Metric.infDist_nonneg
      dist_nonneg (by linarith) dist_nonneg
    have q2 := td_quad C v (dist x y) (dist (FB x) (FB y)) (dB x) hC hv Metric.infDist_nonneg
      dist_nonneg (by linarith) dist_nonneg
    nlinarith
  have hlow : ∀ x y, 2 * v * dist x y ^ 2 ≤ (C ^ 2 + v) * dist (G3 x) (G3 y) ^ 2 := by
    intro x y
    have hvC : 2 * v ≤ C ^ 2 + v := by linarith
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · have : dist x y ^ 2 ≤ dist (G3 x) (G3 y) ^ 2 := by
        rw [hΔ, hisoFA x hx y hy]
        nlinarith [sq_nonneg (dist (FB x) (FB y)), sq_nonneg (dA x - dA y),
          sq_nonneg (dB x - dB y)]
      nlinarith [sq_nonneg (dist x y)]
    · exact hcrossdir x hx y (hmemA y hy)
    · have := hcrossdir y hy x (hmemA x hx)
      rwa [dist_comm y x, dist_comm (G3 y)] at this
    · have hxB := hmemA x hx
      have hyB := hmemA y hy
      have : dist x y ^ 2 ≤ dist (G3 x) (G3 y) ^ 2 := by
        rw [hΔ, hisoFB x hxB y hyB]
        nlinarith [sq_nonneg (dist (FA x) (FA y)), sq_nonneg (dA x - dA y),
          sq_nonneg (dB x - dB y)]
      nlinarith [sq_nonneg (dist x y)]
  -- normalize
  set lam : ℝ := Real.sqrt ((C ^ 2 + v) / (2 * v)) with hlam
  have hlam0 : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hlamsq : lam ^ 2 = (C ^ 2 + v) / (2 * v) := Real.sq_sqrt (by positivity)
  have hDeq : Real.sqrt (M * ((s+1)^2+v) / (2*v)) = Real.sqrt M * lam := by
    rw [hlam, ← Real.sqrt_mul (by linarith [sq_nonneg t]), mul_div_assoc]
  refine ⟨fun x => lam • G3 x, ?_, ?_⟩
  · rw [hDeq]
    have hM : 1 ≤ Real.sqrt M := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
    have hl1 : 1 ≤ lam := by
      rw [hlam, show (1:ℝ) = Real.sqrt 1 by simp]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  · intro x y
    have hd : dist (lam • G3 x) (lam • G3 y) = lam * dist (G3 x) (G3 y) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hlam0]
    rw [hd]
    have hΔ0 : 0 ≤ dist (G3 x) (G3 y) := dist_nonneg
    have hd0 : 0 ≤ dist x y := dist_nonneg
    constructor
    · have h1 := hlow x y
      have h2 : dist x y ^ 2 ≤ (lam * dist (G3 x) (G3 y)) ^ 2 := by
        rw [mul_pow, hlamsq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      exact (pow_le_pow_iff_left₀ hd0 (by positivity) (by norm_num)).1 h2
    · rw [hDeq]
      have h1 := hup x y
      have h2 : dist (G3 x) (G3 y) ≤ Real.sqrt M * dist x y := by
        have := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hΔ0, Real.sqrt_mul (by linarith [sq_nonneg t]), Real.sqrt_sq hd0]
          at this
      nlinarith
