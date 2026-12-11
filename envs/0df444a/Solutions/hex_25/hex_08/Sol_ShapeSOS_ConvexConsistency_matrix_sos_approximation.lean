-- Prove2me | solution 1 for ShapeSOS.ConvexConsistency.matrix_sos_approximation
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:45:17.756306+00:00
-- url     : https://prove2.me/submissions/13f99505-9701-4e06-8f80-ef6e07a52fce

import Definitions.hex_ce.hex_b4.Def_ShapeSOS_ConvexConsistency_Algebra

set_option autoImplicit false

namespace ShapeSOS.ConvexConsistency

open MvPolynomial Filter
open scoped BigOperators Topology

noncomputable section

/-- A nonnegative log-convex finite sequence is bounded by its endpoint values. -/
private theorem logConvex_endpoint_bound (a : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hnonneg : ∀ k ≤ n, 0 ≤ a k)
    (hlog : ∀ k, k + 2 ≤ n → a (k + 1) ^ 2 ≤ a k * a (k + 2))
    (hleft : a 0 ≤ B) (hright : a n ≤ B) : ∀ k ≤ n, a k ≤ B := by
  classical
  obtain ⟨m, hm, hmax⟩ := (Finset.range (n + 1)).exists_max_image a ⟨0, by simp⟩
  have hm_le : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  by_cases hB : a m ≤ B
  · exact fun k hk => (hmax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hB
  have hexists : ∃ j, j ≤ n ∧ a j = a m := ⟨m, hm_le, rfl⟩
  obtain ⟨hn, heq⟩ := Nat.find_spec hexists
  have hpos : 0 < a m := lt_of_le_of_lt ((hnonneg 0 (Nat.zero_le n)).trans hleft)
    (lt_of_not_ge hB)
  rcases h : Nat.find hexists with _ | j
  · exact (hB (heq.symm.le.trans (h ▸ hleft))).elim
  have hj : j + 2 ≤ n := by
    have hne : Nat.find hexists ≠ n := fun h => hB (heq.symm.le.trans (h.symm ▸ hright))
    omega
  have hlt : a j < a m := by
    refine lt_of_le_of_ne (hmax j (Finset.mem_range.mpr (by omega))) ?_
    intro hjm
    exact Nat.find_min hexists (by omega : j < Nat.find hexists) ⟨by omega, hjm⟩
  have hle : a (j + 2) ≤ a m := hmax _ (Finset.mem_range.mpr (by omega))
  have hmul : a j * a (j + 2) < a m * a m :=
    (mul_le_mul_of_nonneg_left hle (hnonneg j (by omega))).trans_lt
      (mul_lt_mul_of_pos_right hlt hpos)
  have hsq := hlog j hj
  rw [← h, heq, pow_two] at hsq
  exact (not_lt_of_ge hsq hmul).elim

/-- Positivity of each quadratic in one real parameter gives a moment bound. -/
private theorem moment_cauchy_schwarz (a b c : ℝ) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * b * t + c) : b ^ 2 ≤ a * c := by
  by_contra! hbad
  by_cases ha0 : a = 0
  · have hb : b ≠ 0 := by
      intro hb0
      simp [ha0, hb0] at hbad
    have hmul : b * ((c + 1) / (2 * b)) = (c + 1) / 2 := by
      field_simp
    have hh := h ((c + 1) / (2 * b))
    rw [ha0, zero_mul, mul_assoc, hmul] at hh
    linarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hh := mul_nonneg ha (h (b / a))
  have hid : a * (a * (b / a) ^ 2 - 2 * b * (b / a) + c) = a * c - b ^ 2 := by
    field_simp
    ring
  rw [hid] at hh
  linarith

private theorem sum_update_sub_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) (i j : ι) (hij : i ≠ j) (k : ℕ) (hk : k ≤ a i + a j) :
    (∑ s, Function.update (Function.update a i k) j (a i + a j - k) s) = ∑ s, a s := by
  let t := (Finset.univ.erase j).erase i
  have hi : i ∈ (Finset.univ : Finset ι).erase j := by simp [hij]
  rw [Finset.sum_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
    Finset.sum_update_of_mem hi, Finset.sdiff_singleton_eq_erase]
  have hsum : (∑ s ∈ t, a s) + a i + a j = ∑ s, a s := by
    dsimp [t]
    rw [Finset.sum_erase_add _ a hi, Finset.sum_erase_add _ a (Finset.mem_univ j)]
  dsimp [t] at hsum
  omega

private def shiftExponent {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (i j : ι) (k : ℕ) : ι → ℕ :=
  Function.update (Function.update a i k) j (a i + a j - k)

private def activeExponents {ι : Type*} [Fintype ι] (a : ι → ℕ) : Finset ι :=
  Finset.univ.filter fun i => a i ≠ 0

private theorem activeExponents_zero_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) {i j : ι} (hij : i ≠ j) (hi : a i ≠ 0) (hj : a j ≠ 0) :
    activeExponents (shiftExponent a i j 0) = (activeExponents a).erase i := by
  ext s
  by_cases hsi : s = i
  · subst s
    simp [activeExponents, shiftExponent, hij]
  by_cases hsj : s = j
  · subst s
    simp [activeExponents, shiftExponent, hij.symm, hj, Nat.add_eq_zero_iff, hi]
  simp [activeExponents, shiftExponent, hsi, hsj]

private theorem activeExponents_zero_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℕ) {i j : ι} (hij : i ≠ j) (hi : a i ≠ 0) :
    activeExponents (shiftExponent a i j (a i + a j)) = (activeExponents a).erase j := by
  ext s
  by_cases hsj : s = j
  · subst s
    simp [activeExponents, shiftExponent]
  by_cases hsi : s = i
  · subst s
    simp [activeExponents, shiftExponent, hij, hi, Nat.add_eq_zero_iff]
  simp [activeExponents, shiftExponent, hsi, hsj]

/-- Applying the one-dimensional moment bound on each coordinate transfer reduces
    a homogeneous moment estimate to the single-coordinate exponents. -/
private theorem exponent_vertex_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℕ) → ℝ) (d : ℕ) (B : ℝ)
    (hpos : ∀ a, (∑ s, a s) = d → 0 ≤ f a)
    (hlog : ∀ a, (∑ s, a s) = d → ∀ i j, i ≠ j → ∀ k, k + 2 ≤ a i + a j →
      f (shiftExponent a i j (k + 1)) ^ 2 ≤
        f (shiftExponent a i j k) * f (shiftExponent a i j (k + 2)))
    (hsmall : ∀ a, (∑ s, a s) = d → (activeExponents a).card ≤ 1 → f a ≤ B) :
    ∀ a, (∑ s, a s) = d → f a ≤ B := by
  intro a
  induction a using WellFounded.induction (measure (fun a : ι → ℕ => (activeExponents a).card)).wf with
  | h a ih =>
    intro ha
    by_cases h : (activeExponents a).card ≤ 1
    · exact hsmall a ha h
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeExponents a).card)
    have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2
    have haj : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have htotal : ∀ k ≤ a i + a j, (∑ s, shiftExponent a i j k s) = d :=
      fun k hk => (sum_update_sub_add a i j hij k hk).trans ha
    have hleft : f (shiftExponent a i j 0) ≤ B :=
      ih _ (by
        change (activeExponents (shiftExponent a i j 0)).card < (activeExponents a).card
        rw [activeExponents_zero_left a hij hai haj]
        exact Finset.card_erase_lt_of_mem hi) (htotal 0 (Nat.zero_le _))
    have hright : f (shiftExponent a i j (a i + a j)) ≤ B :=
      ih _ (by
        change (activeExponents (shiftExponent a i j (a i + a j))).card < (activeExponents a).card
        rw [activeExponents_zero_right a hij hai]
        exact Finset.card_erase_lt_of_mem hj) (htotal _ le_rfl)
    have hb := logConvex_endpoint_bound (fun k => f (shiftExponent a i j k)) (a i + a j) B
      (fun k hk => hpos _ (htotal k hk)) (hlog a ha i j hij) hleft hright (a i) (by omega)
    have heq : shiftExponent a i j (a i) = a := by
      funext s
      by_cases hsj : s = j
      · subst s
        simp [shiftExponent]
      by_cases hsi : s = i
      · subst s
        simp [shiftExponent, hij]
      simp [shiftExponent, hsj]
    simpa only [heq] using hb

/-- Bounded positive moments of powers cannot grow: discrete convexity would force
    a strictly positive first difference to persist. -/
private theorem bounded_logConvex_le (a : ℕ → ℝ) (B : ℝ) (hnonneg : ∀ k, 0 ≤ a k)
    (hbound : ∀ k, a k ≤ B) (hlog : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2)) :
    a 1 ≤ a 0 := by
  have hconv (k : ℕ) : 2 * a (k + 1) ≤ a k + a (k + 2) := by
    by_contra! h
    have hpos : 0 < 2 * a (k + 1) + (a k + a (k + 2)) := by
      linarith [hnonneg k, hnonneg (k + 2)]
    have hmul := mul_pos (sub_pos.mpr h) hpos
    nlinarith [sq_nonneg (a k - a (k + 2)), hlog k]
  by_contra! h
  have hdiff (k : ℕ) : a 1 - a 0 ≤ a (k + 1) - a k := by
    induction k with
    | zero => simp
    | succ k ih => linarith [hconv k]
  have hgrowth (k : ℕ) : a 0 + k * (a 1 - a 0) ≤ a k := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linarith [hdiff k]
  obtain ⟨k, hk⟩ := exists_nat_gt ((B - a 0) / (a 1 - a 0))
  have hlarge := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  linarith [hgrowth k, hbound k]

/-- Positivity on squares and bounded even moments give positivity after multiplying
    by a linear generator of the unit interval. -/
private theorem positive_on_interval_factor {A : Type*} [CommRing A] [Algebra ℝ A]
    (L : A →ₗ[ℝ] ℝ) (z p : A) (B : ℝ) (hpos : ∀ k : ℕ, 0 ≤ L ((z ^ k * p) ^ 2))
    (hbound : ∀ k : ℕ, L ((z ^ k * p) ^ 2) ≤ B)
    (hsq : ∀ k : ℕ, ∀ t : ℝ,
      0 ≤ L ((t • (z ^ k * p) - z ^ (k + 2) * p) ^ 2))
    (hsq₁ : ∀ t : ℝ, 0 ≤ L ((t • p - z * p) ^ 2)) :
    0 ≤ L ((1 - z) * p ^ 2) ∧ 0 ≤ L ((1 + z) * p ^ 2) := by
  have qbound (u v : A) (hu : 0 ≤ L (u ^ 2))
      (hq : ∀ t : ℝ, 0 ≤ L ((t • u - v) ^ 2)) : L (u * v) ^ 2 ≤ L (u ^ 2) * L (v ^ 2) := by
    apply moment_cauchy_schwarz _ _ _ hu
    intro t
    have he : (t • u - v) ^ 2 = t ^ 2 • u ^ 2 - (2 * t) • (u * v) + v ^ 2 := by
      simp only [Algebra.smul_def, map_pow, map_mul, map_ofNat]
      ring
    have hh := hq t
    rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
    linarith only [hh]
  have hlog (k : ℕ) : L ((z ^ (k + 1) * p) ^ 2) ^ 2 ≤
      L ((z ^ k * p) ^ 2) * L ((z ^ (k + 2) * p) ^ 2) := by
    have he : (z ^ (k + 1) * p) ^ 2 = (z ^ k * p) * (z ^ (k + 2) * p) := by
      simp only [pow_add]
      ring
    rw [he]
    exact qbound _ _ (hpos k) (hsq k)
  have hle := bounded_logConvex_le _ B hpos hbound hlog
  have hbase : 0 ≤ L (p ^ 2) := by simpa using hpos 0
  have hdiag : L ((z * p) ^ 2) ≤ L (p ^ 2) := by simpa using hle
  have hcross := (qbound p (z * p) hbase hsq₁).trans
    (mul_le_mul_of_nonneg_left hdiag hbase)
  have habs : |L (p * (z * p))| ≤ L (p ^ 2) := by
    rw [← abs_of_nonneg hbase, ← sq_le_sq, pow_two (L (p ^ 2))]
    exact hcross
  rw [abs_le] at habs
  have he : z * p ^ 2 = p * (z * p) := by ring
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, he]
  exact ⟨sub_nonneg.mpr habs.2, by linarith only [habs.1]⟩

/-- A subsequence of eventually bounded sequences of polynomial moments converges
    against every fixed polynomial. -/
private theorem moment_subsequence {σ : Type*} [Finite σ]
    (L : ℕ → MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hb : ∀ a : σ →₀ ℕ, ∀ᶠ k in atTop, |L k (monomial a 1)| ≤ 1) :
    ∃ (φ : ℕ → ℕ) (Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ), StrictMono φ ∧
      (∀ p, Tendsto (fun k => L (φ k) p) atTop (𝓝 (Λ p))) ∧
      (∀ a : σ →₀ ℕ, |Λ (monomial a 1)| ≤ 1) := by
  classical
  let S : Set ((σ →₀ ℕ) → ℝ) := Set.univ.pi fun _ => Set.Icc (-1) 1
  have hc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  let m (k : ℕ) (a : σ →₀ ℕ) := max (-1 : ℝ) (min 1 (L k (monomial a 1)))
  have hm (k : ℕ) : m k ∈ S := by
    apply Set.mem_univ_pi.mpr
    intro a
    exact ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩
  obtain ⟨w, hw, φ, hφ, ht⟩ := hc.isSeqCompact hm
  let Λ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
    (Finsupp.linearCombination ℝ w).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap
  have hΛ (a : σ →₀ ℕ) (r : ℝ) : Λ (monomial a r) = r * w a := by
    change Finsupp.linearCombination ℝ w (Finsupp.single a r) = r * w a
    rw [Finsupp.linearCombination_single, smul_eq_mul]
  have ht' (a : σ →₀ ℕ) : Tendsto (fun k => L (φ k) (monomial a 1)) atTop (𝓝 (w a)) := by
    apply (tendsto_pi_nhds.mp ht a).congr'
    have he := hφ.tendsto_atTop.eventually (hb a)
    filter_upwards [he] with k hk
    change |L (φ k) (monomial a 1)| ≤ 1 at hk
    rw [abs_le] at hk
    change max (-1 : ℝ) (min 1 (L (φ k) (monomial a 1))) = _
    rw [min_eq_right hk.2, max_eq_right (by linarith only [hk.1])]
  refine ⟨φ, Λ, hφ, ?_, ?_⟩
  · intro p
    have hm (a : σ →₀ ℕ) (r : ℝ) : monomial a r = r • (monomial a 1 : MvPolynomial σ ℝ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    have hsum := tendsto_finsetSum p.support fun a _ => (ht' a).const_mul (coeff a p)
    conv_rhs at hsum => simp only [← hΛ]
    change Tendsto (fun k => ∑ a ∈ p.support, coeff a p * L (φ k) (monomial a 1))
      atTop (𝓝 (∑ a ∈ p.support, Λ (monomial a (coeff a p)))) at hsum
    simpa only [← @smul_eq_mul ℝ _, ← map_smul, ← hm, ← map_sum, ← p.as_sum] using hsum
  · intro a
    rw [hΛ, one_mul, abs_le]
    exact ⟨by linarith only [(Set.mem_univ_pi.mp hw a).1], (Set.mem_univ_pi.mp hw a).2⟩

/-- A convex cone in a finite-dimensional space has a supporting linear functional
    at each point outside the cone when the cone spans the space. -/
private theorem separate_spanning_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (hconv : Convex ℝ K) (hz : 0 ∈ K)
    (hscale : ∀ (t : ℝ), 0 ≤ t → ∀ y ∈ K, t • y ∈ K) (hspan : Submodule.span ℝ K = ⊤)
    (x : E) (hx : x ∉ K) :
    ∃ L : E →L[ℝ] ℝ, L ≠ 0 ∧ (∀ y ∈ K, 0 ≤ L y) ∧ L x ≤ 0 := by
  have hA : affineSpan ℝ K = ⊤ := by
    have h := affineSpan_insert_zero (k := ℝ) K
    rw [Set.insert_eq_of_mem hz, hspan] at h
    ext z
    change z ∈ (affineSpan ℝ K : Set E) ↔ z ∈ (⊤ : AffineSubspace ℝ E)
    rw [h]
    simp
  obtain ⟨f, hf, hfx⟩ := geometric_hahn_banach_of_nonempty_interior_point hconv
    (fun h => hx (interior_subset h)) (hconv.interior_nonempty_iff_affineSpan_eq_top.mpr hA)
  refine ⟨-f, by simpa using hf, ?_, ?_⟩
  · intro y hy
    change 0 ≤ - f y
    by_contra! hyneg
    have hypos : 0 < f y := by linarith only [hyneg]
    obtain ⟨k, hk⟩ := exists_nat_gt (f x / f y)
    have h1 := (div_lt_iff₀ hypos).mp hk
    have h2 := hfx ((k : ℝ) • y) (hscale _ (Nat.cast_nonneg k) y hy)
    rw [map_smul, smul_eq_mul] at h2
    linarith only [h1, h2]
  · simpa using hfx 0 hz

private def xMonomial {n : ℕ} (a : Fin n → ℕ) : JointPoly n :=
  ∏ j : Fin n, X (Sum.inl j) ^ a j

private def yVariable {n : ℕ} (i : Fin n) : JointPoly n := X (Sum.inr i)

private theorem xMonomial_add {n : ℕ} (a b : Fin n → ℕ) :
    xMonomial (a + b) = xMonomial a * xMonomial b := by
  simp only [xMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private theorem xMonomial_zero (n : ℕ) : xMonomial (0 : Fin n → ℕ) = 1 := by
  simp [xMonomial]

private theorem xMonomial_single {n : ℕ} (j : Fin n) (k : ℕ) :
    xMonomial (Pi.single j k) = (X (Sum.inl j) : JointPoly n) ^ k := by
  classical
  unfold xMonomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem shiftExponent_midpoint {n : ℕ} (a : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j)
    {k : ℕ} (hk : k + 2 ≤ a i + a j) :
    shiftExponent a i j (k + 1) + shiftExponent a i j (k + 1) =
      shiftExponent a i j k + shiftExponent a i j (k + 2) := by
  funext r
  by_cases hrj : r = j
  · subst r
    simp only [Pi.add_apply, shiftExponent, Function.update_self]
    omega
  by_cases hri : r = i
  · subst r
    simp [shiftExponent, hij]
    omega
  simp only [Pi.add_apply, shiftExponent, Function.update_of_ne hrj, Function.update_of_ne hri]

private def squareFactors (n d : ℕ) : Submodule ℝ (JointPoly n) :=
  Submodule.span ℝ {p | ∃ (a : Fin n → ℕ) (i : Fin n), (∑ j, a j) ≤ d ∧
    p = xMonomial a * yVariable i}

private theorem mul_y_mem_squareFactors {n d : ℕ} (a : Fin n → ℕ) (i : Fin n)
    (ha : (∑ j, a j) ≤ d) : xMonomial a * yVariable i ∈ squareFactors n d :=
  Submodule.subset_span ⟨a, i, ha, rfl⟩

private theorem sq_midpoint_bound {n d : ℕ} (L : JointPoly n →ₗ[ℝ] ℝ)
    (hL : ∀ p ∈ squareFactors n d, 0 ≤ L (p ^ 2)) {u v : JointPoly n}
    (hu : u ∈ squareFactors n d) (hv : v ∈ squareFactors n d) :
    L (u * v) ^ 2 ≤ L (u ^ 2) * L (v ^ 2) := by
  refine moment_cauchy_schwarz _ _ _ (hL u hu) fun t => ?_
  have h := hL (t • u - v) ((squareFactors n d).sub_mem ((squareFactors n d).smul_mem t hu) hv)
  have he : (t • u - v) ^ 2 = t ^ 2 • u ^ 2 - (2 * t) • (u * v) + v ^ 2 := by
    simp only [Algebra.smul_def, map_pow, map_mul, map_ofNat]
    ring
  rw [he, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  linarith only [h]

private theorem diag_moment_bound {n d : ℕ} (L : JointPoly n →ₗ[ℝ] ℝ)
    (hL : ∀ p ∈ squareFactors n d, 0 ≤ L (p ^ 2)) (B : ℝ) (i : Fin n)
    (hzero : L (yVariable i ^ 2) ≤ B)
    (hend : ∀ j : Fin n, L (((X (Sum.inl j) : JointPoly n) ^ d * yVariable i) ^ 2) ≤ B)
    (a : Fin n → ℕ) (ha : (∑ j, a j) ≤ d) :
    L ((xMonomial a * yVariable i) ^ 2) ≤ B := by
  classical
  let f (a : Fin n → ℕ) := L ((xMonomial a * yVariable i) ^ 2)
  suffices hv : ∀ b : Fin n → ℕ, (∑ j, b j) ≤ d → (activeExponents b).card ≤ 1 → f b ≤ B by
    apply exponent_vertex_bound f (∑ j, a j) B
    · intro b hb
      exact hL _ (mul_y_mem_squareFactors b i (hb ▸ ha))
    · intro b hb r s hrs k hk
      let u := shiftExponent b r s k
      let v := shiftExponent b r s (k + 2)
      let w := shiftExponent b r s (k + 1)
      have hu : (∑ j, u j) ≤ d := (sum_update_sub_add b r s hrs _ (by omega)).trans_le (hb ▸ ha)
      have hv' : (∑ j, v j) ≤ d := (sum_update_sub_add b r s hrs _ hk).trans_le (hb ▸ ha)
      have hw : (xMonomial w * yVariable i) ^ 2 =
          (xMonomial u * yVariable i) * (xMonomial v * yVariable i) := by
        have hmid := congrArg xMonomial (shiftExponent_midpoint b hrs hk)
        rw [xMonomial_add, xMonomial_add] at hmid
        calc
          _ = (xMonomial w * xMonomial w) * yVariable i ^ 2 := by ring
          _ = (xMonomial u * xMonomial v) * yVariable i ^ 2 := by rw [hmid]
          _ = _ := by ring
      change L ((xMonomial w * yVariable i) ^ 2) ^ 2 ≤ _
      rw [hw]
      exact sq_midpoint_bound L hL (mul_y_mem_squareFactors u i hu) (mul_y_mem_squareFactors v i hv')
    · intro b hb hsmall
      exact hv b (hb ▸ ha) hsmall
    · rfl
  intro b hb hsmall
  by_cases hempty : (activeExponents b).Nonempty
  · obtain ⟨j, hj⟩ := hempty
    have hsingle : b = Pi.single j (b j) := by
      ext k
      by_cases hkj : k = j
      · simp [hkj]
      rw [Pi.single_eq_of_ne hkj]
      by_contra hne
      have hk : k ∈ activeExponents b := by simp [activeExponents, hne]
      exact (not_lt_of_ge hsmall) (Finset.one_lt_card.mpr ⟨k, hk, j, hj, hkj⟩)
    have hbj : b j ≤ d := (Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hb
    rw [hsingle]
    apply logConvex_endpoint_bound (fun k => f (Pi.single j k)) d B _ _ _ _ (b j) hbj
    · intro k hk
      exact hL _ (mul_y_mem_squareFactors _ i (by simpa using hk))
    · intro k hk
      have he : (xMonomial (Pi.single j (k + 1)) * yVariable i) ^ 2 =
          (xMonomial (Pi.single j k) * yVariable i) * (xMonomial (Pi.single j (k + 2)) * yVariable i) := by
        simp only [xMonomial_single, pow_add]
        ring
      change L ((xMonomial (Pi.single j (k + 1)) * yVariable i) ^ 2) ^ 2 ≤ _
      rw [he]
      exact sq_midpoint_bound L hL
        (mul_y_mem_squareFactors _ i (by simpa using (show k ≤ d by omega)))
        (mul_y_mem_squareFactors _ i (by simpa using hk))
    · simpa [f, xMonomial_single, xMonomial_zero] using hzero
    · simpa [f, xMonomial_single] using hend j
  · have hb0 : b = 0 := by
      ext j
      by_contra hj
      exact hempty ⟨j, by simpa [activeExponents] using hj⟩
    simpa [f, hb0, xMonomial_zero] using hzero

private def quadraticSpace (n d : ℕ) : Submodule ℝ (JointPoly n) :=
  Submodule.span ℝ {p | ∃ (a : Fin n → ℕ) (i j : Fin n), (∑ k, a k) ≤ d ∧
    p = xMonomial a * yVariable i * yVariable j}

private theorem mem_quadraticSpace {n d : ℕ} (a : Fin n → ℕ) (i j : Fin n)
    (ha : (∑ k, a k) ≤ d) : xMonomial a * yVariable i * yVariable j ∈ quadraticSpace n d :=
  Submodule.subset_span ⟨a, i, j, ha, rfl⟩

private theorem quadraticSpace_finite (n d : ℕ) : FiniteDimensional ℝ (quadraticSpace n d) := by
  classical
  unfold quadraticSpace
  apply FiniteDimensional.span_of_finite
  let S := (Fintype.piFinset (fun _ : Fin n => Finset.range (d + 1))).product
    ((Finset.univ : Finset (Fin n)).product (Finset.univ : Finset (Fin n)))
  let f (q : (Fin n → ℕ) × Fin n × Fin n) := xMonomial q.1 * yVariable q.2.1 * yVariable q.2.2
  apply (S.finite_toSet.image f).subset
  rintro p ⟨a, i, j, ha, rfl⟩
  refine ⟨(a, i, j), ?_, rfl⟩
  change (a, i, j) ∈ S
  apply Finset.mem_product.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
  intro k
  apply Finset.mem_range.mpr
  exact Nat.lt_succ_of_le ((Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans ha)

private theorem mul_mem_quadraticSpace {n d : ℕ} {u v : JointPoly n}
    (hu : u ∈ squareFactors n d) (hv : v ∈ squareFactors n d) :
    u * v ∈ quadraticSpace n (2 * d) := by
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (LinearMap.mul ℝ (JointPoly n))
    _ u v hu hv
  rintro _ ⟨a, i, ha, rfl⟩ _ ⟨b, j, hb, rfl⟩
  change (xMonomial a * yVariable i) * (xMonomial b * yVariable j) ∈ _
  rw [show (xMonomial a * yVariable i) * (xMonomial b * yVariable j) =
    xMonomial (a + b) * yVariable i * yVariable j by rw [xMonomial_add]; ring]
  apply mem_quadraticSpace
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  omega

private theorem exponent_split {n : ℕ} (a : Fin n → ℕ) (d : ℕ) (ha : (∑ k, a k) ≤ 2 * d) :
    ∃ b c : Fin n → ℕ, b + c = a ∧ (∑ k, b k) ≤ d ∧ (∑ k, c k) ≤ d := by
  classical
  have split : ∀ (s : Finset (Fin n)) (m : ℕ), m ≤ (∑ k ∈ s, a k) →
      ∃ b : Fin n → ℕ, (∀ k, b k ≤ a k) ∧ (∀ k ∉ s, b k = 0) ∧ (∑ k ∈ s, b k) = m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro m hm
      refine ⟨0, fun _ => Nat.zero_le _, by simp, ?_⟩
      simpa using (Nat.eq_zero_of_le_zero (by simpa using hm)).symm
    | @insert j s hj ih =>
      intro m hm
      have hrest : m - a j ≤ ∑ k ∈ s, a k := by
        rw [Finset.sum_insert hj] at hm
        omega
      obtain ⟨b, hb, hbz, hbs⟩ := ih _ hrest
      refine ⟨Function.update b j (min m (a j)), ?_, ?_, ?_⟩
      · intro k
        by_cases h : k = j
        · subst k
          simp
        · simpa [Function.update_of_ne h] using hb k
      · intro k hk
        have hkj : k ≠ j := fun h => hk (h ▸ Finset.mem_insert_self j s)
        rw [Function.update_of_ne hkj]
        exact hbz k fun h => hk (Finset.mem_insert_of_mem h)
      · rw [Finset.sum_insert hj, Function.update_self]
        have he : (∑ k ∈ s, Function.update b j (min m (a j)) k) = ∑ k ∈ s, b k :=
          Finset.sum_congr rfl fun k hk => by
            have hkj : k ≠ j := fun h => hj (h ▸ hk)
            exact Function.update_of_ne hkj _ _
        rw [he, hbs]
        omega
  obtain ⟨b, hb, _, hbs⟩ := split Finset.univ (min (∑ k, a k) d) (min_le_left _ _)
  refine ⟨b, a - b, ?_, hbs.le.trans (min_le_right _ _), ?_⟩
  · funext k
    simp only [Pi.add_apply, Pi.sub_apply]
    have := hb k
    omega
  · have hsum : ∑ k, (a - b) k = (∑ k, a k) - ∑ k, b k := by
      simp only [Pi.sub_apply]
      exact Finset.sum_tsub_distrib _ (fun k _ => hb k)
    rw [hsum, hbs]
    omega

private theorem mul_span_squares {n d : ℕ} {u v : JointPoly n}
    (hu : u ∈ squareFactors n d) (hv : v ∈ squareFactors n d) :
    u * v ∈ Submodule.span ℝ {p | ∃ q ∈ squareFactors n d, p = q ^ 2} := by
  let S := Submodule.span ℝ {p | ∃ q ∈ squareFactors n d, p = q ^ 2}
  have h1 : (u + v) ^ 2 ∈ S := Submodule.subset_span ⟨u + v, (squareFactors n d).add_mem hu hv, rfl⟩
  have h2 : u ^ 2 ∈ S := Submodule.subset_span ⟨u, hu, rfl⟩
  have h3 : v ^ 2 ∈ S := Submodule.subset_span ⟨v, hv, rfl⟩
  have he : u * v = (1 / 2 : ℝ) • ((u + v) ^ 2 - u ^ 2 - v ^ 2) := by
    rw [Algebra.smul_def]
    change _ = C (1 / 2 : ℝ) * _
    have hhalf : (C (1 / 2 : ℝ) : JointPoly n) * 2 = 1 := by
      rw [← map_ofNat C, ← map_mul]
      norm_num
    calc
      _ = (C (1 / 2 : ℝ) * 2) * (u * v) := by rw [hhalf, one_mul]
      _ = _ := by ring
  rw [he]
  exact S.smul_mem _ (S.sub_mem (S.sub_mem h1 h2) h3)

private theorem quadraticSpace_eq_span_squares (n d : ℕ) :
    quadraticSpace n (2 * d) = Submodule.span ℝ {p | ∃ q ∈ squareFactors n d, p = q ^ 2} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, i, j, ha, rfl⟩
    obtain ⟨b, c, he, hb, hc⟩ := exponent_split a d ha
    rw [← he, xMonomial_add]
    rw [show xMonomial b * xMonomial c * yVariable i * yVariable j =
      (xMonomial b * yVariable i) * (xMonomial c * yVariable j) by ring]
    exact mul_span_squares (mul_y_mem_squareFactors b i hb) (mul_y_mem_squareFactors c j hc)
  · apply Submodule.span_le.mpr
    rintro _ ⟨q, hq, rfl⟩
    rw [pow_two]
    exact mul_mem_quadraticSpace hq hq

private def truncatedSOS (n d : ℕ) : Set (JointPoly n) :=
  {p | ∃ (l : ℕ) (g : Fin l → JointPoly n),
    (∀ i, g i ∈ squareFactors n d) ∧ p = ∑ i, g i ^ 2}

private theorem truncatedSOS_zero (n d : ℕ) : 0 ∈ truncatedSOS n d :=
  ⟨0, Fin.elim0, fun i => i.elim0, by simp⟩

private theorem truncatedSOS_add {n d : ℕ} {p q : JointPoly n}
    (hp : p ∈ truncatedSOS n d) (hq : q ∈ truncatedSOS n d) : p + q ∈ truncatedSOS n d := by
  obtain ⟨k, f, hf, rfl⟩ := hp
  obtain ⟨l, g, hg, rfl⟩ := hq
  refine ⟨k + l, Fin.addCases f g, ?_, by simp [Fin.sum_univ_add]⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simpa using hf j
  · intro j
    simpa using hg j

private theorem truncatedSOS_smul {n d : ℕ} {p : JointPoly n} (hp : p ∈ truncatedSOS n d)
    (t : ℝ) (ht : 0 ≤ t) : t • p ∈ truncatedSOS n d := by
  obtain ⟨k, f, hf, rfl⟩ := hp
  refine ⟨k, fun i => Real.sqrt t • f i, fun i => (squareFactors n d).smul_mem _ (hf i), ?_⟩
  simp [Algebra.smul_def, Finset.mul_sum, mul_pow, ← map_pow, Real.sq_sqrt ht]

private theorem truncatedSOS_in_space {n d : ℕ} {p : JointPoly n} (hp : p ∈ truncatedSOS n d) :
    p ∈ quadraticSpace n (2 * d) := by
  obtain ⟨l, g, hg, rfl⟩ := hp
  apply Submodule.sum_mem
  intro i _
  rw [pow_two]
  exact mul_mem_quadraticSpace (hg i) (hg i)

private theorem sq_mem_truncatedSOS {n d : ℕ} {p : JointPoly n} (hp : p ∈ squareFactors n d) :
    p ^ 2 ∈ truncatedSOS n d := ⟨1, fun _ => p, fun _ => hp, by simp⟩

private theorem separate_truncatedSOS {n d : ℕ} {p : JointPoly n} (hp : p ∈ quadraticSpace n (2*d))
    (hx : ¬ RobustPMI.Hierarchy.IsSOSPoly p) :
    ∃ L : JointPoly n →ₗ[ℝ] ℝ, (∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2)) ∧
      L p ≤ 0 ∧ ∃ q ∈ quadraticSpace n (2 * d), L q ≠ 0 := by
  let V := quadraticSpace n (2 * d)
  let K : Set V := {v | v.val ∈ truncatedSOS n d}
  let : FiniteDimensional ℝ V := quadraticSpace_finite n (2*d)
  let e := (Module.finBasis ℝ V).equivFun
  let T := e '' K
  have hz : (0 : _) ∈ T := ⟨0, truncatedSOS_zero n d, map_zero e⟩
  have hkadd {v w : V} (hv : v ∈ K) (hw : w ∈ K) : v + w ∈ K := truncatedSOS_add hv hw
  have hkscale (t : ℝ) (ht : 0 ≤ t) {v : V} (hv : v ∈ K) : t • v ∈ K := truncatedSOS_smul hv t ht
  have hTadd {v w} (hv : v ∈ T) (hw : w ∈ T) : v + w ∈ T := by
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, rfl⟩ := hw
    exact ⟨a + b, hkadd ha hb, map_add e _ _⟩
  have hTscale (t : ℝ) (ht : 0 ≤ t) (v) (hv : v ∈ T) : t • v ∈ T := by
    obtain ⟨a, ha, rfl⟩ := hv
    exact ⟨t • a, hkscale t ht ha, map_smul e _ _⟩
  have hTconv : Convex ℝ T := by
    intro v hv w hw a b ha hb _
    exact hTadd (hTscale a ha v hv) (hTscale b hb w hw)
  have hTspan : Submodule.span ℝ T = ⊤ := by
    let S := ((Submodule.span ℝ T).comap e.toLinearMap).map V.subtype
    have hvs : V ≤ S := by
      change quadraticSpace n (2 * d) ≤ S
      rw [quadraticSpace_eq_span_squares]
      apply Submodule.span_le.mpr
      rintro q ⟨g, hg, rfl⟩
      have hmem := sq_mem_truncatedSOS hg
      let v : V := ⟨g ^ 2, truncatedSOS_in_space hmem⟩
      exact ⟨v, Submodule.subset_span ⟨v, hmem, rfl⟩, rfl⟩
    apply eq_top_iff.mpr
    intro a _
    have h := hvs (e.symm a).property
    obtain ⟨v, hv, heq⟩ := h
    have he : v = e.symm a := Subtype.ext heq
    change e v ∈ Submodule.span ℝ T at hv
    rwa [he, e.apply_symm_apply] at hv
  let v : V := ⟨p, hp⟩
  have hv : e v ∉ T := by
    rintro ⟨w, hw, he⟩
    have heq : w = v := e.injective he
    subst w
    obtain ⟨l, g, _, hg⟩ := hw
    exact hx ⟨l, g, hg⟩
  obtain ⟨ℓ, hn, hℓ, hℓv⟩ := separate_spanning_cone T hTconv hz hTscale hTspan _ hv
  let l : V →ₗ[ℝ] ℝ := ℓ.toLinearMap.comp e.toLinearMap
  obtain ⟨L, hL⟩ := l.exists_extend
  have heval (w : V) : L w.val = ℓ (e w) := by
    exact DFunLike.congr_fun hL w
  refine ⟨L, ?_, ?_, ?_⟩
  · intro q hq
    have hmem := sq_mem_truncatedSOS hq
    let w : V := ⟨q ^ 2, truncatedSOS_in_space hmem⟩
    rw [show L (q ^ 2) = ℓ (e w) from heval w]
    exact hℓ _ ⟨w, hmem, rfl⟩
  · exact (heval v).trans_le hℓv
  · by_contra! hzL
    apply hn
    ext a
    have hw := heval (e.symm a)
    rw [e.apply_symm_apply, hzL _ (e.symm a).property] at hw
    simpa using hw.symm

private theorem normalized_separator {n d : ℕ} {p : JointPoly n} {ε : ℝ}
    (hp : p + C ε * phi n d ∈ quadraticSpace n (2 * d))
    (hx : ¬ RobustPMI.Hierarchy.IsSOSPoly (p + C ε * phi n d)) :
    ∃ L : JointPoly n →ₗ[ℝ] ℝ, (∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2)) ∧
      L p ≤ -ε ∧
      ∀ (a : Fin n → ℕ) (i j : Fin n), (∑ k, a k) ≤ 2*d →
        |L (xMonomial a * yVariable i * yVariable j)| ≤ 1 := by
  obtain ⟨L, hL, hineq, q, hq, hqn⟩ := separate_truncatedSOS hp hx
  let B := L (phi n d)
  have hz (i : Fin n) : yVariable i ∈ squareFactors n d := by
    simpa [xMonomial_zero] using mul_y_mem_squareFactors (0 : Fin n → ℕ) i (by simp)
  have hend (i j : Fin n) : (X (Sum.inl j) : JointPoly n) ^ d * yVariable i ∈ squareFactors n d := by
    simpa [xMonomial_single] using mul_y_mem_squareFactors (Pi.single j d) i (by simp)
  have hphi : phi n d = ∑ i : Fin n,
      (yVariable i ^ 2 + ∑ j : Fin n, ((X (Sum.inl j) : JointPoly n) ^ d * yVariable i) ^ 2) := by
    unfold phi yVariable
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, ← pow_mul, Nat.mul_comm d 2, mul_comm]
  have hBsum : B = ∑ i : Fin n, (L (yVariable i ^ 2) +
      ∑ j : Fin n, L (((X (Sum.inl j) : JointPoly n) ^ d * yVariable i) ^ 2)) := by
    simp only [B, hphi, map_sum, map_add]
  have hgroup (i : Fin n) : 0 ≤ L (yVariable i ^ 2) +
      ∑ j : Fin n, L (((X (Sum.inl j) : JointPoly n) ^ d * yVariable i) ^ 2) :=
    add_nonneg (hL _ (hz i)) (Finset.sum_nonneg fun j _ => hL _ (hend i j))
  have hB : 0 ≤ B := hBsum ▸ Finset.sum_nonneg (fun i _ => hgroup i)
  have hgroup_le (i : Fin n) : L (yVariable i ^ 2) +
      ∑ j : Fin n, L (((X (Sum.inl j) : JointPoly n) ^ d * yVariable i) ^ 2) ≤ B :=
    hBsum ▸ Finset.single_le_sum (fun j _ => hgroup j) (Finset.mem_univ i)
  have hdiag (a : Fin n → ℕ) (i : Fin n) (ha : (∑ k, a k) ≤ d) :
      L ((xMonomial a * yVariable i) ^ 2) ≤ B := by
    apply diag_moment_bound L hL B i _ _ a ha
    · have hnon : 0 ≤ ∑ j : Fin n, L (((X (Sum.inl j) : JointPoly n) ^ d * yVariable i) ^ 2) :=
        Finset.sum_nonneg fun j _ => hL _ (hend i j)
      linarith only [hgroup_le i, hnon]
    · intro j
      have hle := Finset.single_le_sum (fun k _ => hL _ (hend i k)) (Finset.mem_univ j)
      linarith only [hgroup_le i, hle, hL _ (hz i)]
  have habs (a : Fin n → ℕ) (i j : Fin n) (ha : (∑ k, a k) ≤ 2 * d) :
      |L (xMonomial a * yVariable i * yVariable j)| ≤ B := by
    obtain ⟨b, c, he, hb, hc⟩ := exponent_split a d ha
    let u := xMonomial b * yVariable i
    let v := xMonomial c * yVariable j
    have hu := mul_y_mem_squareFactors b i hb
    have hv := mul_y_mem_squareFactors c j hc
    have hpair := sq_midpoint_bound L hL hu hv
    change L (u * v) ^ 2 ≤ L (u ^ 2) * L (v ^ 2) at hpair
    have hprod : L (u ^ 2) * L (v ^ 2) ≤ B * B :=
      mul_le_mul (hdiag b i hb) (hdiag c j hc) (hL _ hv) hB
    have hfinal := hpair.trans hprod
    rw [← he, xMonomial_add, show xMonomial b * xMonomial c * yVariable i * yVariable j =
      u * v by dsimp [u, v]; ring, ← abs_of_nonneg hB, ← sq_le_sq, pow_two B]
    exact hfinal
  have hBp : 0 < B := by
    by_contra! h
    have hzero : B = 0 := le_antisymm h hB
    apply hqn
    clear hqn
    change q ∈ Submodule.span ℝ _ at hq
    induction hq using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨a, i, j, ha, rfl⟩ := hu
      have hh := habs a i j ha
      rw [hzero, abs_nonpos_iff] at hh
      exact hh
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul t u _ hu => simp [hu]
  refine ⟨B⁻¹ • L, ?_, ?_, ?_⟩
  · intro r hr
    exact mul_nonneg (inv_nonneg.mpr hB) (hL r hr)
  · rw [map_add, show C ε * phi n d = ε • phi n d from (Algebra.smul_def _ _).symm,
      map_smul, smul_eq_mul] at hineq
    have hh : L p ≤ -ε * B := by
      change L p + ε * B ≤ 0 at hineq
      linarith only [hineq]
    change B⁻¹ * L p ≤ -ε
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hBp).mpr hh
  · intro a i j ha
    change |B⁻¹ * L (xMonomial a * yVariable i * yVariable j)| ≤ 1
    rw [← div_eq_inv_mul, abs_div, abs_of_nonneg hB, div_le_iff₀ hBp, one_mul]
    exact habs a i j ha

private theorem xMonomial_eq {n : ℕ} (a : Fin n →₀ ℕ) :
    rename Sum.inl (monomial a 1 : Poly n) = xMonomial a := by
  simp only [monomial_eq, map_one, one_mul, Finsupp.prod, map_prod, map_pow, rename_X, xMonomial]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

private theorem quadratic_mem_some_space {n : ℕ} (M : PMat n) :
    ∃ D, ∀ d ≥ D, jointQuadratic M ∈ quadraticSpace n (2*d) := by
  classical
  let D : ℕ := (Finset.univ : Finset (Fin n × Fin n)).sup fun ij =>
    (M ij.1 ij.2).support.sup fun a => ∑ k, a k
  refine ⟨D, fun d hd => ?_⟩
  unfold jointQuadratic
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  rw [(M i j).as_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  apply Submodule.sum_mem
  intro a ha
  have hD : (∑ k, a k) ≤ D :=
    (Finset.le_sup (f := fun a : Fin n →₀ ℕ => ∑ k, a k) ha).trans
      (Finset.le_sup (f := fun ij : Fin n × Fin n => (M ij.1 ij.2).support.sup fun a => ∑ k, a k)
        (Finset.mem_univ (i,j)))
  have hmono : monomial a (coeff a (M i j)) = coeff a (M i j) • (monomial a 1 : Poly n) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmono, map_smul, mul_smul_comm, smul_mul_assoc, xMonomial_eq]
  apply Submodule.smul_mem
  rw [mul_comm (X (Sum.inr i))]
  exact mem_quadraticSpace a i j (by omega)

private theorem phi_mem_quadraticSpace (n d : ℕ) : phi n d ∈ quadraticSpace n (2*d) := by
  classical
  unfold phi
  apply Submodule.sum_mem
  intro i _
  rw [mul_add, mul_one, Finset.mul_sum]
  apply Submodule.add_mem
  · simpa [xMonomial_zero, yVariable, pow_two] using
      mem_quadraticSpace (0 : Fin n → ℕ) i i (show (∑ _ : Fin n, (0 : ℕ)) ≤ 2 * d by simp)
  · apply Submodule.sum_mem
    intro j _
    have h := mem_quadraticSpace (d := 2*d) (Pi.single j (2*d)) i i (by simp)
    simpa [yVariable, xMonomial_single, pow_two, mul_comm, mul_left_comm, mul_assoc] using h

private def restrictYDegree (n : ℕ) : JointPoly n →ₗ[ℝ] JointPoly n :=
  let w := fun a : (Fin n ⊕ Fin n) →₀ ℕ =>
    if (∑ i : Fin n, a (Sum.inr i)) = 2 then (monomial a 1 : JointPoly n) else 0
  (Finsupp.linearCombination ℝ w).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private theorem restrictYDegree_monomial {n : ℕ} (a : (Fin n ⊕ Fin n) →₀ ℕ) :
    restrictYDegree n (monomial a 1) =
      if (∑ i : Fin n, a (Sum.inr i)) = 2 then (monomial a 1 : JointPoly n) else 0 := by
  unfold restrictYDegree
  rw [LinearMap.comp_apply]
  change (Finsupp.linearCombination ℝ _) (Finsupp.single a 1) = _
  simp only [Finsupp.linearCombination_single, one_smul]

private theorem monomial_as_product_of_powers {σ : Type*} [Fintype σ] (a : σ →₀ ℕ) :
    (monomial a 1 : MvPolynomial σ ℝ) = ∏ j : σ, X j ^ a j := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ hj
  rw [Finsupp.notMem_support_iff.mp hj, pow_zero]

private theorem yExponent_split {n : ℕ} (a : Fin n → ℕ) (ha : (∑ i, a i) = 2) :
    ∃ i j : Fin n, a = Pi.single i 1 + Pi.single j 1 := by
  obtain ⟨b,c,h,hb,hc⟩ := exponent_split a 1 (by omega)
  have hb1 : (∑ j, b j) = 1 := by
    have he := congrArg (fun a : Fin n → ℕ => ∑ k, a k) h
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha] at he
    omega
  have hc1 : (∑ j, c j) = 1 := by
    have he := congrArg (fun a : Fin n → ℕ => ∑ k, a k) h
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha, hb1] at he
    omega
  have one_single (b : Fin n → ℕ) (hb : (∑ j, b j) = 1) : ∃ i : Fin n, b = Pi.single i 1 := by
    classical
    by_contra! hbad
    have hz (i : Fin n) : b i = 0 := by
      by_contra hne
      have hle := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hi : b i = 1 := by omega
      apply hbad i
      funext j
      by_cases hj : j = i
      · simp [hj, hi]
      rw [Pi.single_eq_of_ne hj]
      have hsum := Finset.sum_erase_add _ b (Finset.mem_univ i)
      have hle' := Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      omega
    simp [hz] at hb
  obtain ⟨i, hi⟩ := one_single b hb1
  obtain ⟨j, hj⟩ := one_single c hc1
  exact ⟨i, j, by rw [← hi, ← hj, h]⟩

private theorem joint_monomial_eq {n : ℕ} (a : (Fin n ⊕ Fin n) →₀ ℕ)
    (ha : (∑ i : Fin n, a (Sum.inr i)) = 2) :
    ∃ i j : Fin n, (monomial a 1 : JointPoly n) =
      xMonomial (fun k => a (Sum.inl k)) * yVariable i * yVariable j := by
  obtain ⟨i, j, he⟩ := yExponent_split (fun i : Fin n => a (Sum.inr i)) ha
  refine ⟨i,j,?_⟩
  rw [monomial_as_product_of_powers, Fintype.prod_sum_type]
  change xMonomial (fun k => a (Sum.inl k)) *
    (∏ k : Fin n, (X (Sum.inr k) : JointPoly n) ^ a (Sum.inr k)) = _
  have hprod (i : Fin n) : (∏ k : Fin n, (X (Sum.inr k) : JointPoly n) ^ Pi.single i 1 k) = yVariable i := by
    classical
    rw [Finset.prod_eq_single i]
    · simp [yVariable]
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  rw [show (∏ k : Fin n, (X (Sum.inr k) : JointPoly n) ^ a (Sum.inr k)) =
    ∏ k : Fin n, X (Sum.inr k) ^ (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) k by rw [← he]]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hprod, mul_assoc]

private theorem restrictYDegree_generator {n : ℕ} (b : Fin n → ℕ) (i j : Fin n) :
    restrictYDegree n (xMonomial b * yVariable i * yVariable j) =
      xMonomial b * yVariable i * yVariable j := by
  classical
  let a : (Fin n ⊕ Fin n) →₀ ℕ := Finsupp.equivFunOnFinite.symm
    (Sum.elim b (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ))
  have hval (k) : a k = Sum.elim b (Pi.single i 1 + Pi.single j 1 : Fin n → ℕ) k :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply _) k
  have hmon : (monomial a 1 : JointPoly n) = xMonomial b * yVariable i * yVariable j := by
    rw [monomial_as_product_of_powers, Fintype.prod_sum_type]
    simp only [hval, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    have hprod (i : Fin n) : (∏ k : Fin n, (X (Sum.inr k) : JointPoly n) ^ Pi.single i 1 k) = yVariable i := by
      rw [Finset.prod_eq_single i]
      · simp [yVariable]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · simp
    rw [hprod, hprod, mul_assoc]
    rfl
  rw [← hmon, restrictYDegree_monomial, if_pos]
  simp [hval, Pi.add_apply, Finset.sum_add_distrib]

private theorem restrictYDegree_fixed {n d : ℕ} {p : JointPoly n} (hp : p ∈ quadraticSpace n d) :
    restrictYDegree n p = p := by
  change p ∈ Submodule.span ℝ _ at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨b, i, j, _, rfl⟩ := hq
    exact restrictYDegree_generator b i j
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul t u _ hu => simp [hu]

private theorem limit_separator {n : ℕ} (M : PMat n) (ε : ℝ)
    (hbad : ∀ D : ℕ, ∃ d ≥ D, ¬ RobustPMI.Hierarchy.IsSOSPoly (jointQuadratic M + C ε * phi n d)) :
    ∃ L : JointPoly n →ₗ[ℝ] ℝ,
      (∀ d, ∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2)) ∧
      L (jointQuadratic M) ≤ -ε ∧
      ∀ a : (Fin n ⊕ Fin n) →₀ ℕ, |L (monomial a 1)| ≤ 1 := by
  classical
  obtain ⟨D, hD⟩ := quadratic_mem_some_space M
  choose d hd hn using fun k : ℕ => hbad (max D k)
  have hL (k : ℕ) := normalized_separator
    ((quadraticSpace n (2*d k)).add_mem (hD (d k) ((le_max_left D k).trans (hd k)))
      (by
        rw [show C ε * phi n (d k) = ε • phi n (d k) from (Algebra.smul_def _ _).symm]
        exact (quadraticSpace n (2*d k)).smul_mem ε (phi_mem_quadraticSpace n (d k)))) (hn k)
  choose L hpos hineq hbound using hL
  let L' (k : ℕ) : JointPoly n →ₗ[ℝ] ℝ := (L k).comp (restrictYDegree n)
  have hLt (k) {m : ℕ} {p : JointPoly n} (hp : p ∈ quadraticSpace n m) : L' k p = L k p := by
    change L k (restrictYDegree n p) = L k p
    rw [restrictYDegree_fixed hp]
  have hmon (a : (Fin n ⊕ Fin n) →₀ ℕ) :
      ∀ᶠ k in atTop, |L' k (monomial a 1)| ≤ 1 := by
    by_cases h : (∑ i : Fin n, a (Sum.inr i)) = 2
    · obtain ⟨i, j, he⟩ := joint_monomial_eq a h
      filter_upwards [eventually_ge_atTop (∑ i : Fin n, a (Sum.inl i))] with k hk
      have hle : (∑ i : Fin n, a (Sum.inl i)) ≤ 2*d k := by
        have hkd := (le_max_right D k).trans (hd k)
        omega
      rw [he, hLt k (mem_quadraticSpace _ _ _ hle)]
      exact hbound k _ _ _ hle
    · filter_upwards [] with k
      simp [L', restrictYDegree_monomial, h]
  obtain ⟨φ, Λ, hφ, hlim, hmoment⟩ := moment_subsequence L' hmon
  refine ⟨Λ, ?_, ?_, hmoment⟩
  · intro m q hq
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (hlim (q ^ 2))
    have he := hφ.tendsto_atTop.eventually (eventually_ge_atTop m)
    filter_upwards [he] with k hk
    have hle : m ≤ d (φ k) := hk.trans ((le_max_right D (φ k)).trans (hd (φ k)))
    have hq' : q ∈ squareFactors n (d (φ k)) := by
      apply Submodule.span_mono _ hq
      rintro r ⟨a, i, ha, rfl⟩
      exact ⟨a, i, ha.trans hle, rfl⟩
    have hsq : q ^ 2 ∈ quadraticSpace n (2 * d (φ k)) := by
      rw [pow_two]
      exact mul_mem_quadraticSpace hq' hq'
    rw [hLt _ hsq]
    exact hpos _ _ hq'
  · apply le_of_tendsto (hlim (jointQuadratic M))
    filter_upwards [] with k
    rw [hLt _ (hD _ ((le_max_left D (φ k)).trans (hd (φ k))))]
    exact hineq _


private def bernBasis {A : Type*} [CommRing A] [Algebra ℝ A] (N k : ℕ) (z : A) : A :=
  algebraMap ℝ A (N.choose k) * z ^ k * (1 - z) ^ (N-k)

private theorem bernBasis_sum {A : Type*} [CommRing A] [Algebra ℝ A] (N : ℕ) (z : A) :
    ∑ k ∈ Finset.range (N+1), bernBasis N k z = 1 := by
  have h := congrArg (Polynomial.aeval z) (bernsteinPolynomial.sum ℝ N)
  simpa [bernsteinPolynomial, bernBasis, Polynomial.aeval_def] using h

private theorem bernBasis_choose {A : Type*} [CommRing A] [Algebra ℝ A]
    (N s : ℕ) (z : A) (hs : s ≤ N) :
    ∑ k ∈ Finset.range (N+1), algebraMap ℝ A (k.choose s) * bernBasis N k z =
      algebraMap ℝ A (N.choose s) * z ^ s := by
  have hspl : N + 1 = s + (N-s+1) := by omega
  conv_lhs => rw [hspl, Finset.sum_range_add]
  have hz : ∑ k ∈ Finset.range s, algebraMap ℝ A (k.choose s) * bernBasis N k z = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  rw [hz, zero_add, ← mul_one (algebraMap ℝ A (N.choose s) * z ^ s),
    ← bernBasis_sum (N-s) z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hchoose := Nat.choose_mul (n := N) (Nat.le_add_right s k : s ≤ s + k)
  rw [Nat.add_sub_cancel_left] at hchoose
  have hpow : N - (s + k) = N - s - k := by omega
  simp only [bernBasis, pow_add, hpow]
  have hm : algebraMap ℝ A ((s + k).choose s) * algebraMap ℝ A (N.choose (s+k)) =
      algebraMap ℝ A (N.choose s) * algebraMap ℝ A ((N-s).choose k) := by
    rw [← map_mul, ← map_mul, ← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm ((s+k).choose s), hchoose]
  calc
    _ = (algebraMap ℝ A ((s+k).choose s) * algebraMap ℝ A (N.choose (s+k))) *
        (z^s * z^k * (1-z)^(N-s-k)) := by ring
    _ = _ := by rw [hm]; ring

private def falling (s : ℕ) (t : ℝ) : ℝ := ∏ j ∈ Finset.range s, (t - (j : ℝ))

private theorem falling_succ (s : ℕ) (t : ℝ) : falling (s+1) t = falling s t * (t - s) :=
  Finset.prod_range_succ _ _

private theorem falling_nat (s k : ℕ) : falling s (k : ℝ) = (k.descFactorial s : ℝ) := by
  induction s with
  | zero => simp [falling]
  | succ s ih =>
    rw [falling_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : s ≤ k
    · rw [Nat.cast_sub h, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : k < s)]
      simp

private theorem exists_falling_span (k : ℕ) :
    ∃ (s : Finset ℕ) (a : ℕ → ℝ), (∀ j ∈ s, j ≤ k) ∧ a k = 1 ∧ k ∈ s ∧
       ∀ x : ℝ, x ^ k = ∑ j ∈ s, a j * falling j x := by
  induction k with
  | zero =>
    refine ⟨{0}, fun _ => 1, by simp, rfl, by simp, ?_⟩
    intro x
    simp [falling]
  | succ k ih =>
    obtain ⟨s, a, hle, ha, hmem, he⟩ := ih
    let b (j : ℕ) := if j = 0 then 0 else if j-1 ∈ s then a (j-1) else 0
    let c (j : ℕ) := if j ∈ s then (j : ℝ) * a j else 0
    let t := s ∪ s.image Nat.succ
    have htop : k+1 ∉ s := fun h => by have := hle _ h; omega
    have ht : k+1 ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)
    refine ⟨t, fun j => b j + c j, ?_, ?_, ht, ?_⟩
    · intro j hj
      rcases Finset.mem_union.mp hj with hs | hs
      · exact (hle _ hs).trans (Nat.le_succ k)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
        exact Nat.succ_le_succ (hle _ hr)
    · simp [b, c, htop, hmem, ha]
    · intro x
      have hbs : (∑ j ∈ t, b j * falling j x) = ∑ j ∈ s, a j * falling (j+1) x := by
        rw [← Finset.sum_subset (show s.image Nat.succ ⊆ t from Finset.subset_union_right) (f := fun j => b j * falling j x)]
        · rw [Finset.sum_image (fun i _ j _ h => Nat.succ.inj h)]
          apply Finset.sum_congr rfl
          intro j hj
          simp [b, hj]
        · intro j _ hj
          cases j with
          | zero => simp [b]
          | succ j =>
            have hjs : j ∉ s := fun h => hj (Finset.mem_image_of_mem _ h)
            simp [b, hjs]
      have hcs : (∑ j ∈ t, c j * falling j x) = ∑ j ∈ s, ((j : ℝ) * a j) * falling j x := by
        rw [← Finset.sum_subset (show s ⊆ t from Finset.subset_union_left) (f := fun j => c j * falling j x)]
        · exact Finset.sum_congr rfl fun j hj => by simp [c, hj]
        · intro j _ hj
          simp [c, hj]
      calc
        x ^ (k+1) = x ^ k * x := pow_succ _ _
        _ = ∑ j ∈ s, a j * falling j x * x := by rw [he, Finset.sum_mul]
        _ = (∑ j ∈ s, a j * falling (j+1) x) + ∑ j ∈ s, ((j : ℝ) * a j) * falling j x := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [falling_succ]
          ring
        _ = _ := by simp only [add_mul, Finset.sum_add_distrib, hbs, hcs]

private def fallingNorm (N s k : ℕ) : ℝ := (N.descFactorial s : ℝ) / (N : ℝ)^k

private theorem fallingNorm_tendsto {s k : ℕ} (hs : s ≤ k) :
    Tendsto (fun N => fallingNorm N s k) atTop (𝓝 (if s = k then 1 else 0)) := by
  have hprod : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range s, (1 - (i : ℝ) * (N : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have ht := tendsto_finsetProd (Finset.range s) (a := fun _ => (1 : ℝ)) fun i _ => by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (i : ℝ))
    simpa using ht
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)^(k-s)) atTop
      (𝓝 (if s = k then 1 else 0)) := by
    have ht := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (k-s)
    by_cases he : s = k
    · simp [he]
    · simpa [he, zero_pow (show k-s ≠ 0 by omega)] using ht
  have ht := hprod.mul hlim
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hfactor (i : ℕ) : 1 - (i : ℝ) * (N : ℝ)⁻¹ = ((N : ℝ) - i) * (N : ℝ)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hN0]
  change (∏ i ∈ Finset.range s, (1 - (i : ℝ) * (N : ℝ)⁻¹)) * ((N : ℝ)⁻¹)^(k-s) = _
  simp only [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  change (falling s (N : ℝ) * ((N : ℝ)⁻¹)^s) * ((N : ℝ)⁻¹)^(k-s) = _
  rw [mul_assoc, ← pow_add, show s + (k-s) = k by omega, falling_nat, inv_pow, ← div_eq_mul_inv]
  rfl

private theorem bernBasis_pow_expansion {A : Type*} [CommRing A] [Algebra ℝ A] (k : ℕ) (z : A) :
    ∃ (s : Finset ℕ) (a : ℕ → ℝ), (∀ j ∈ s, j ≤ k) ∧ a k = 1 ∧ k ∈ s ∧
      ∀ N ≥ max 1 k,
        (∑ r ∈ Finset.range (N+1), ((r : ℝ) / N)^k • bernBasis N r z) =
          ∑ j ∈ s, (a j * fallingNorm N j k) • z ^ j := by
  obtain ⟨s, a, hle, ha, hmem, he⟩ := exists_falling_span k
  refine ⟨s,a,hle,ha,hmem,fun N hN => ?_⟩
  have hweights (r : ℕ) : ((r : ℝ) / N)^k =
      ∑ j ∈ s, (a j / (N : ℝ)^k * (j.factorial : ℝ)) * (r.choose j : ℝ) := by
    rw [div_pow, he, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [falling_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  simp_rw [hweights, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mul_smul, ← Finset.smul_sum]
  have hsum : (∑ r ∈ Finset.range (N+1), (r.choose j : ℝ) • bernBasis N r z) =
      (N.choose j : ℝ) • z ^ j := by
    simpa only [Algebra.smul_def] using bernBasis_choose N j z ((hle _ hj).trans (le_max_right _ _ |>.trans hN))
  rw [hsum]
  simp only [smul_smul]
  congr 1
  simp only [fallingNorm, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

/-- A polynomial-valued family is finitely supported in fixed generators with convergent
    coefficients. This is sufficient for convergence under every linear functional. -/
private def CoeffConverges {A : Type*} [AddCommMonoid A] [Module ℝ A]
    (f : ℕ → A) (p : A) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (b : ι → A) (a : ℕ → ι → ℝ) (l : ι → ℝ),
    (∀ᶠ N in atTop, f N = ∑ i ∈ s, a N i • b i) ∧
    (∀ i ∈ s, Tendsto (fun N => a N i) atTop (𝓝 (l i))) ∧ p = ∑ i ∈ s, l i • b i

private theorem bernBasis_pow_converges {A : Type*} [CommRing A] [Algebra ℝ A] (k : ℕ) (z : A) :
    CoeffConverges (fun N => ∑ r ∈ Finset.range (N+1), ((r : ℝ) / N)^k • bernBasis N r z) (z ^ k) := by
  obtain ⟨s,a,hle,ha,hmem,he⟩ := bernBasis_pow_expansion k z
  refine ⟨ℕ, s, fun j => z ^ j, fun N j => a j * fallingNorm N j k,
    fun j => if j = k then 1 else 0, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max 1 k)] with N hN using he N hN
  · intro j hj
    have h := (fallingNorm_tendsto (hle j hj)).const_mul (a j)
    by_cases heq : j = k <;> simpa [heq, ha] using h
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h => (h hmem).elim

private theorem CoeffConverges.const {A : Type*} [AddCommMonoid A] [Module ℝ A] (p : A) :
    CoeffConverges (fun _ => p) p :=
  ⟨Unit, {()}, fun _ => p, fun _ _ => 1, fun _ => 1, by simp, fun _ _ => tendsto_const_nhds, by simp⟩

private theorem CoeffConverges.mul {A : Type*} [CommRing A] [Algebra ℝ A]
    {f g : ℕ → A} {p q : A} (hf : CoeffConverges f p) (hg : CoeffConverges g q) :
    CoeffConverges (fun N => f N * g N) (p*q) := by
  obtain ⟨ι,s,b,a,l,he,ht,rfl⟩ := hf
  obtain ⟨κ,t,c,d,m,hf,hu,rfl⟩ := hg
  refine ⟨ι × κ, s.product t, fun i => b i.1 * c i.2, fun N i => a N i.1 * d N i.2,
    fun i => l i.1 * m i.2, ?_, ?_, ?_⟩
  · filter_upwards [he, hf] with N h1 h2
    rw [h1, h2, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
    exact (Finset.sum_product s t (fun i : ι × κ => (a N i.1 * d N i.2) • (b i.1 * c i.2))).symm
  · intro i hi
    exact (ht i.1 (Finset.mem_product.mp hi).1).mul (hu i.2 (Finset.mem_product.mp hi).2)
  · rw [Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
    exact (Finset.sum_product s t (fun i : ι × κ => (l i.1 * m i.2) • (b i.1 * c i.2))).symm

private theorem CoeffConverges.prod {A ι : Type*} [CommRing A] [Algebra ℝ A]
    (s : Finset ι) (f : ι → ℕ → A) (p : ι → A) (h : ∀ i ∈ s, CoeffConverges (f i) (p i)) :
    CoeffConverges (fun N => ∏ i ∈ s, f i N) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CoeffConverges.const (1 : A)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem CoeffConverges.apply {A : Type*} [AddCommMonoid A] [Module ℝ A] {f : ℕ → A} {p : A}
    (hf : CoeffConverges f p) (L : A →ₗ[ℝ] ℝ) :
    Tendsto (fun N => L (f N)) atTop (𝓝 (L p)) := by
  obtain ⟨ι,s,b,a,l,h,ht,rfl⟩ := hf
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  apply (tendsto_finsetSum s fun i hi => (ht i hi).mul_const (L (b i))).congr'
  filter_upwards [h] with N hN
  rw [hN, map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem bounded_moment_sum {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL : ∀ a : σ →₀ ℕ, |L (monomial a 1)| ≤ 1) (p : MvPolynomial σ ℝ) (a : σ →₀ ℕ) :
    |L (monomial a 1 * p)| ≤ ∑ b ∈ p.support, |coeff b p| := by
  have he : monomial a 1 * p = monomial a 1 * ∑ b ∈ p.support, monomial b (coeff b p) :=
    congrArg (fun x => monomial a 1 * x) p.as_sum
  rw [he]
  rw [Finset.mul_sum, map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [monomial_mul, one_mul, show monomial (a+b) (coeff b p) = coeff b p • (monomial (a+b) 1 : MvPolynomial σ ℝ)
    by rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hL _)

private theorem x_pow_mul {n : ℕ} (r : Fin n) (k : ℕ) (p : JointPoly n) :
    (X (Sum.inl r) : JointPoly n)^k * p = monomial (Finsupp.single (Sum.inl r) k) 1 * p := by
  rw [X_pow_eq_monomial]

private theorem x_mul_mem_squareFactors {n d : ℕ} (a : Fin n → ℕ) (p : JointPoly n)
    (hp : p ∈ squareFactors n d) : xMonomial a * p ∈ squareFactors n (d + ∑ k, a k) := by
  change p ∈ Submodule.span ℝ _ at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨b,i,hb,rfl⟩ := hq
    rw [← mul_assoc, ← xMonomial_add]
    apply mul_y_mem_squareFactors
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    omega
  | zero => simp
  | add p q _ _ hp hq => simpa only [mul_add] using Submodule.add_mem _ hp hq
  | smul t p _ hp => simpa only [mul_smul_comm] using Submodule.smul_mem _ t hp

private def xPolynomialSpace (n : ℕ) : Submodule ℝ (JointPoly n) :=
  Submodule.span ℝ (Set.range (xMonomial (n := n)))

private theorem xPolynomial_mul {n : ℕ} {p q : JointPoly n}
    (hp : p ∈ xPolynomialSpace n) (hq : q ∈ xPolynomialSpace n) : p*q ∈ xPolynomialSpace n := by
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (LinearMap.mul ℝ (JointPoly n))
    _ p q hp hq
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact Submodule.subset_span ⟨a+b, xMonomial_add a b⟩

private theorem xPolynomial_one (n : ℕ) : 1 ∈ xPolynomialSpace n :=
  Submodule.subset_span ⟨0, xMonomial_zero n⟩

private theorem xPolynomial_X {n : ℕ} (i : Fin n) : X (Sum.inl i) ∈ xPolynomialSpace n :=
  Submodule.subset_span ⟨Pi.single i 1, by rw [xMonomial_single, pow_one]⟩

private theorem xPolynomial_pow {n : ℕ} {q : JointPoly n} (hq : q ∈ xPolynomialSpace n) (k : ℕ) :
    q^k ∈ xPolynomialSpace n := by
  induction k with
  | zero => simpa using xPolynomial_one n
  | succ k ih => rw [pow_succ]; exact xPolynomial_mul ih hq

private theorem xPolynomial_mul_factor {n : ℕ} (q p : JointPoly n) (hq : q ∈ xPolynomialSpace n)
    (hp : ∃ d, p ∈ squareFactors n d) : ∃ D, q * p ∈ squareFactors n D := by
  obtain ⟨d, hd⟩ := hp
  change q ∈ Submodule.span ℝ _ at hq
  have hmono {a b : ℕ} (hab : a ≤ b) : squareFactors n a ≤ squareFactors n b := by
    apply Submodule.span_mono
    rintro r ⟨f,i,hf,rfl⟩
    exact ⟨f,i,hf.trans hab,rfl⟩
  induction hq using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨a,rfl⟩ := hr
    exact ⟨_, x_mul_mem_squareFactors a p hd⟩
  | zero => exact ⟨0, by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨a,ha⟩ := hr
    obtain ⟨b,hb⟩ := hs
    refine ⟨max a b, ?_⟩
    rw [add_mul]
    exact Submodule.add_mem _ (hmono (le_max_left a b) ha) (hmono (le_max_right a b) hb)
  | smul t r _ hr =>
    obtain ⟨a,ha⟩ := hr
    exact ⟨a, by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha⟩


/-- The bounded limit functional is nonnegative on a square times any finite product
    of the linear factors of the box. -/
private theorem box_product_nonneg {n : ℕ} (L : JointPoly n →ₗ[ℝ] ℝ)
    (hpos : ∀ d, ∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2))
    (hbound : ∀ a : (Fin n ⊕ Fin n) →₀ ℕ, |L (monomial a 1)| ≤ 1)
    (factors : List (Fin n × Bool)) :
    ∀ p : JointPoly n, (∃ d, p ∈ squareFactors n d) →
      0 ≤ L ((factors.map (fun r => if r.2 then 1 + X (Sum.inl r.1) else 1 - X (Sum.inl r.1))).prod * p ^ 2) := by
  induction factors with
  | nil =>
    rintro p ⟨d,hd⟩
    simpa using hpos d p hd
  | cons r rs ih =>
    let q : JointPoly n := (rs.map (fun r => if r.2 then 1 + X (Sum.inl r.1) else 1 - X (Sum.inl r.1))).prod
    let L' := L.comp (LinearMap.mulLeft ℝ q)
    let z : JointPoly n := X (Sum.inl r.1)
    intro p hp
    have hp' (k : ℕ) : ∃ D, z ^ k * p ∈ squareFactors n D :=
      xPolynomial_mul_factor _ _ (xPolynomial_pow (xPolynomial_X r.1) k) hp
    have hLin (u v : JointPoly n) (hu : ∃ D, u ∈ squareFactors n D)
        (hv : ∃ D, v ∈ squareFactors n D) (t : ℝ) : ∃ D, t • u - v ∈ squareFactors n D := by
      obtain ⟨a,ha⟩ := hu
      obtain ⟨b,hb⟩ := hv
      have mono {d d'} (hle : d ≤ d') : squareFactors n d ≤ squareFactors n d' := by
        apply Submodule.span_mono
        rintro w ⟨f,i,hf,rfl⟩
        exact ⟨f,i,hf.trans hle,rfl⟩
      exact ⟨max a b, Submodule.sub_mem _ (Submodule.smul_mem _ t (mono (le_max_left _ _) ha))
        (mono (le_max_right _ _) hb)⟩
    have hL' (w : JointPoly n) (hw : ∃ D, w ∈ squareFactors n D) : 0 ≤ L' (w ^ 2) := ih w hw
    let B := ∑ a ∈ (q * p ^ 2).support, |coeff a (q * p ^ 2)|
    have hb (k : ℕ) : L' ((z ^ k * p) ^ 2) ≤ B := by
      have h := bounded_moment_sum L hbound (q * p ^ 2) (Finsupp.single (Sum.inl r.1) (k*2))
      rw [← x_pow_mul] at h
      have he : q * (z ^ k * p) ^ 2 = z ^ (k*2) * (q * p ^ 2) := by rw [pow_mul]; ring
      change L (q * (z ^ k * p)^2) ≤ B
      rw [he]
      exact (le_abs_self _).trans h
    have h1 := positive_on_interval_factor L' z p B (fun k => hL' _ (hp' k)) hb
      (fun k t => hL' _ (hLin _ _ (hp' k) (hp' (k+2)) t))
      (fun t => hL' _ (hLin _ _ hp (by simpa using hp' 1) t))
    have hgoal : 0 ≤ L' ((if r.2 then 1 + z else 1 - z) * p ^ 2) := by
      cases r.2 <;> simp [h1.1, h1.2]
    change 0 ≤ L (q * ((if r.2 then 1 + z else 1 - z) * p ^ 2)) at hgoal
    simp only [List.map_cons, List.prod_cons]
    change 0 ≤ L (((if r.2 then 1 + z else 1 - z) * q) * p ^ 2)
    rwa [mul_comm _ q, mul_assoc]

private def unitCoordinate {n : ℕ} (i : Fin n) : JointPoly n := (1 / 2 : ℝ) • (1 + X (Sum.inl i))

private theorem unitCoordinate_sub {n : ℕ} (i : Fin n) :
    1 - unitCoordinate i = (1 / 2 : ℝ) • (1 - X (Sum.inl i)) := by
  have h : (1 / 2 : ℝ) • (1 : JointPoly n) + (1 / 2 : ℝ) • 1 = 1 := by
    rw [← add_smul]
    norm_num
  unfold unitCoordinate
  rw [smul_add, smul_sub]
  calc
    (1 : JointPoly n) - ((1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • X (Sum.inl i)) =
        (1 : JointPoly n) - (1 / 2 : ℝ) • 1 - (1 / 2 : ℝ) • X (Sum.inl i) := by abel
    _ = _ := by nth_rw 1 [← h]; abel

private theorem grid_basis_square_nonneg {n : ℕ} (L : JointPoly n →ₗ[ℝ] ℝ)
    (hpos : ∀ d, ∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2))
    (hbound : ∀ a : (Fin n ⊕ Fin n) →₀ ℕ, |L (monomial a 1)| ≤ 1)
    (N : ℕ) (r : Fin n → Fin (N+1)) (p : JointPoly n) (hp : ∃ d, p ∈ squareFactors n d) :
    0 ≤ L ((∏ i, bernBasis N (r i) (unitCoordinate i)) * p ^ 2) := by
  classical
  let f (r : Fin n × Bool) : JointPoly n :=
    if r.2 then 1 + X (Sum.inl r.1) else 1 - X (Sum.inl r.1)
  let g (i : Fin n) : JointPoly n := (f (i, true)) ^ (r i : ℕ) * (f (i, false)) ^ (N-r i)
  let c (i : Fin n) : ℝ := (N.choose (r i) : ℝ) * ((1/2 : ℝ) ^ (r i : ℕ) * (1/2 : ℝ) ^ (N-r i))
  have hcf (i : Fin n) : bernBasis N (r i) (unitCoordinate i) = algebraMap ℝ (JointPoly n) (c i) * g i := by
    unfold bernBasis c g
    rw [unitCoordinate_sub]
    have hf : (false : Bool) ≠ true := by decide
    simp only [unitCoordinate, f, if_pos rfl, if_neg hf,
      Algebra.smul_def, mul_pow, map_mul, map_pow]
    ring
  have hlist (s : Finset (Fin n)) : ∃ l : List (Fin n × Bool), (l.map f).prod = ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      refine ⟨(List.replicate (r i) (i,true) ++ List.replicate (N-r i) (i,false)) ++ l, ?_⟩
      simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, hl,
        Finset.prod_insert hi, g]
  obtain ⟨l,hl⟩ := hlist Finset.univ
  have h := box_product_nonneg L hpos hbound l p hp
  change 0 ≤ L ((l.map f).prod * p ^ 2) at h
  rw [hl] at h
  simp only [hcf, Finset.prod_mul_distrib, ← map_prod, mul_assoc]
  rw [show algebraMap ℝ (JointPoly n) (∏ i, c i) * ((∏ i, g i) * p ^ 2) =
      (∏ i, c i) • ((∏ i, g i) * p ^ 2) from (Algebra.smul_def _ _).symm, map_smul, smul_eq_mul]
  exact mul_nonneg (Finset.prod_nonneg fun i _ => by change 0 ≤ c i; dsimp [c]; positivity) h

private theorem grid_basis_quadratic_nonneg {n : ℕ} (L : JointPoly n →ₗ[ℝ] ℝ)
    (hpos : ∀ d, ∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2))
    (hbound : ∀ a : (Fin n ⊕ Fin n) →₀ ℕ, |L (monomial a 1)| ≤ 1)
    (N : ℕ) (r : Fin n → Fin (N+1)) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosSemidef) :
    0 ≤ L ((∏ i, bernBasis N (r i) (unitCoordinate i)) *
      ∑ i : Fin n, ∑ j : Fin n, (A i j) • (yVariable i * yVariable j)) := by
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  have he (i j : Fin n) : A i j = ∑ t : Fin m, v t i * v t j := by
    rw [hv, Matrix.sum_apply]
    simp only [Matrix.vecMulVec_apply, star_trivial]
  let p (t : Fin m) := ∑ i : Fin n, v t i • yVariable i
  have hp (t : Fin m) : p t ∈ squareFactors n 0 := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    simpa [xMonomial_zero] using mul_y_mem_squareFactors (d := 0) (0 : Fin n → ℕ) i (by simp)
  have hsum : (∑ i : Fin n, ∑ j : Fin n, A i j • (yVariable i * yVariable j)) =
      ∑ t : Fin m, p t ^ 2 := by
    simp only [he, Finset.sum_smul]
    conv_lhs =>
      arg 2
      intro i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    dsimp [p]
    rw [pow_two, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm]
  rw [hsum, Finset.mul_sum, map_sum]
  exact Finset.sum_nonneg fun t _ => grid_basis_square_nonneg L hpos hbound N r _ ⟨0,hp t⟩


private def gridPoint {n N : ℕ} (r : Fin n → Fin (N+1)) : Fin n → ℝ :=
  fun i => (r i : ℕ) / (N : ℝ)

private def gridPoly {n : ℕ} (N : ℕ) (q : Poly n) : JointPoly n :=
  ∑ r : Fin n → Fin (N+1), eval (gridPoint r) q • ∏ i, bernBasis N (r i) (unitCoordinate i)

private theorem gridPoly_monomial {n : ℕ} (a : Fin n →₀ ℕ) (N : ℕ) :
    gridPoly N (monomial a 1) =
      ∏ i : Fin n, ∑ k ∈ Finset.range (N+1), ((k : ℝ) / N)^(a i) • bernBasis N k (unitCoordinate i) := by
  classical
  unfold gridPoly
  simp only [monomial_as_product_of_powers, map_prod, map_pow, eval_X, gridPoint]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Algebra.smul_def, map_prod, Finset.prod_mul_distrib]

private theorem gridPoly_converges_monomial {n : ℕ} (a : Fin n →₀ ℕ) :
    CoeffConverges (fun N => gridPoly N (monomial a 1)) (aeval unitCoordinate (monomial a 1 : Poly n)) := by
  simp only [gridPoly_monomial]
  simp only [monomial_as_product_of_powers, map_prod, map_pow, aeval_X]
  exact CoeffConverges.prod Finset.univ _ _ fun i _ => bernBasis_pow_converges (a i) (unitCoordinate i)

private theorem gridPoly_tendsto {n : ℕ} (q : Poly n) (L : JointPoly n →ₗ[ℝ] ℝ) :
    Tendsto (fun N => L (gridPoly N q)) atTop (𝓝 (L (aeval unitCoordinate q))) := by
  classical
  have hdecomp (N : ℕ) : gridPoly N q = ∑ a ∈ q.support, coeff a q • gridPoly N (monomial a 1) := by
    conv_lhs => arg 2; rw [q.as_sum]
    unfold gridPoly
    simp only [map_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    have he : eval (gridPoint r) (monomial a (coeff a q)) =
        coeff a q * eval (gridPoint r) (monomial a 1) := by
      change aeval (gridPoint r) (monomial a (coeff a q)) =
        coeff a q * aeval (gridPoint r) (monomial a 1)
      rw [show monomial a (coeff a q) = coeff a q • (monomial a 1 : Poly n) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    rw [he]
  have htarget : L (aeval unitCoordinate q) =
      ∑ a ∈ q.support, coeff a q * L (aeval unitCoordinate (monomial a 1 : Poly n)) := by
    conv_lhs => arg 2; arg 2; rw [q.as_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [show monomial a (coeff a q) = coeff a q • (monomial a 1 : Poly n) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul]
  rw [htarget]
  apply (tendsto_finsetSum q.support fun a _ =>
    ((gridPoly_converges_monomial a).apply L).const_mul (coeff a q)).congr
  intro N
  rw [hdecomp, map_sum]
  simp only [map_smul, smul_eq_mul]

private def stretch {n : ℕ} : Poly n →ₐ[ℝ] Poly n :=
  aeval fun i => 2 * X i - 1

private theorem expand_stretch {n : ℕ} (q : Poly n) :
    aeval unitCoordinate (stretch q) = rename Sum.inl q := by
  have he : (aeval unitCoordinate).comp (stretch (n := n)) = (rename Sum.inl : Poly n →ₐ[ℝ] JointPoly n) := by
    ext i
    simp only [AlgHom.comp_apply, stretch, aeval_X, map_sub, map_mul, map_ofNat, map_one, rename_X]
    have h : (2 : ℝ) • unitCoordinate i = 1 + X (Sum.inl i) := by
      unfold unitCoordinate
      rw [smul_smul]
      norm_num
    rw [show (2 : JointPoly n) * unitCoordinate i = (2 : ℝ) • unitCoordinate i by
      rw [Algebra.smul_def, map_ofNat], h]
    rw [add_sub_cancel_left]
  exact DFunLike.congr_fun he q

private theorem eval_stretch {n : ℕ} (t : Fin n → ℝ) (q : Poly n) :
    eval t (stretch q) = eval (fun i => 2*t i-1) q := by
  have he : (aeval t).comp (stretch (n := n)) = aeval (fun i => 2*t i-1) := by
    ext i
    simp [stretch]
  exact DFunLike.congr_fun he q

private theorem gridPoint_cube {n N : ℕ} (r : Fin n → Fin (N+1)) (hN : 0 < N) :
    (fun i => 2 * gridPoint r i - 1) ∈ cube n (-1) 1 := by
  intro i
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 ≤ gridPoint r i := by unfold gridPoint; positivity
  have h1 : gridPoint r i ≤ 1 := by
    unfold gridPoint
    apply (div_le_one hN').mpr
    exact_mod_cast (Nat.le_of_lt_succ (r i).isLt)
  exact ⟨by linarith, by linarith⟩

private theorem limit_nonneg_jointQuadratic {n : ℕ} (M : PMat n)
    (hM : ∀ x ∈ cube n (-1) 1, (M.map (eval x)).PosSemidef) (L : JointPoly n →ₗ[ℝ] ℝ)
    (hpos : ∀ d, ∀ q ∈ squareFactors n d, 0 ≤ L (q ^ 2))
    (hbound : ∀ a : (Fin n ⊕ Fin n) →₀ ℕ, |L (monomial a 1)| ≤ 1) :
    0 ≤ L (jointQuadratic M) := by
  classical
  let q (N : ℕ) : JointPoly n := ∑ i : Fin n, ∑ j : Fin n,
    gridPoly N (stretch (M i j)) * (yVariable i * yVariable j)
  have hlim : Tendsto (fun N => L (q N)) atTop (𝓝 (L (jointQuadratic M))) := by
    simp only [q, jointQuadratic, map_sum]
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        gridPoly_tendsto (stretch (M i j)) (L.comp (LinearMap.mulRight ℝ (yVariable i * yVariable j)))
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, expand_stretch] at h
    have he (i j : Fin n) : rename Sum.inl (M i j) * (yVariable i * yVariable j) =
        X (Sum.inr i) * rename Sum.inl (M i j) * X (Sum.inr j) := by
      unfold yVariable
      ring
    simpa only [he] using h
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  change 0 ≤ L (q N)
  have he : q N = ∑ r : Fin n → Fin (N+1),
      (∏ i, bernBasis N (r i) (unitCoordinate i)) * ∑ i : Fin n, ∑ j : Fin n,
        eval (fun k => 2*gridPoint r k-1) (M i j) • (yVariable i * yVariable j) := by
    simp only [q, gridPoly, Finset.sum_mul, eval_stretch]
    conv_lhs =>
      arg 2
      intro i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [he, map_sum]
  apply Finset.sum_nonneg
  intro r _
  let x : Fin n → ℝ := fun i => 2 * gridPoint r i - 1
  exact grid_basis_quadratic_nonneg L hpos hbound N r (M.map (eval x))
    (hM x (gridPoint_cube r (by omega)))

end
end ShapeSOS.ConvexConsistency

open ShapeSOS.ConvexConsistency

theorem solution (n : ℕ) (_hn : 0 < n) (M : PMat n)
    (hM : ∀ x ∈ cube n (-1) 1, (M.map (MvPolynomial.eval x)).PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, RobustPMI.Hierarchy.IsSOSPoly
      (jointQuadratic M + MvPolynomial.C ε * phi n d) := by
  by_contra! h
  obtain ⟨L, hpos, hneg, hbound⟩ := limit_separator M ε h
  have hnonneg := limit_nonneg_jointQuadratic M hM L hpos hbound
  linarith only [hε, hneg, hnonneg]
