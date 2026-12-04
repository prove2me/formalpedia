-- Prove2me | solution 1 for ClassNumberFormula.exists_algEquiv_adjoinRoot_of_discr_eq
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T18:50:03.652741+00:00
-- url     : https://prove2.me/submissions/60308885-91c9-4041-883d-dfb21134a48a

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
import Theorems.hex_f7.hex_67.Thm_ClassNumberFormula_quadratic_adjoinRoot_discr
import Theorems.hex_c4.hex_24.Thm_ClassNumberFormula_irreducible_X_sq_sub_C_of_squarefree
open NumberField NumberField.InfinitePlace

open Polynomial in
/-- A quadratic field contains a square root of a squarefree integer `n ≠ 1`. -/
theorem exists_sq_eq_squarefree (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    ∃ (n : ℤ) (β : K), Squarefree n ∧ n ≠ 1 ∧ β ^ 2 = (n : K) := by
  -- an irrational element
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ (algebraMap ℚ K).range := by
    by_contra h
    push Not at h
    have hbt : (⊥ : Subalgebra ℚ K) = ⊤ := by
      ext x
      simp only [Algebra.mem_bot, Algebra.mem_top, iff_true]
      exact h x
    have := Subalgebra.bot_eq_top_iff_finrank_eq_one.mp hbt
    omega
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hdeg : (minpoly ℚ α).natDegree = 2 := by
    have h1 : (minpoly ℚ α).natDegree ≤ 2 := hK ▸ minpoly.natDegree_le α
    have h2 : 0 < (minpoly ℚ α).natDegree := minpoly.natDegree_pos hint
    have h3 : (minpoly ℚ α).natDegree ≠ 1 := fun h => hα ((minpoly.natDegree_eq_one_iff).mp h)
    omega
  set b : ℚ := (minpoly ℚ α).coeff 1 with hb
  set c : ℚ := (minpoly ℚ α).coeff 0 with hc
  have hroot : α ^ 2 + algebraMap ℚ K b * α + algebraMap ℚ K c = 0 := by
    have h := minpoly.aeval ℚ α
    rw [Polynomial.aeval_eq_sum_range, hdeg] at h
    have hlead : (minpoly ℚ α).coeff 2 = 1 := by
      have := (minpoly.monic hint).coeff_natDegree
      rwa [hdeg] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hlead, Algebra.smul_def,
      pow_zero, pow_one, mul_one, map_one, one_mul, zero_add] at h
    rw [← h]; ring
  -- complete the square
  set q : ℚ := b ^ 2 - 4 * c with hq
  set γ : K := 2 * α + algebraMap ℚ K b with hγ
  have hγsq : γ ^ 2 = algebraMap ℚ K q := by
    simp only [hγ, hq, map_sub, map_mul, map_pow, map_ofNat]
    linear_combination 4 * hroot
  have hγrat : ∀ r : ℚ, γ ≠ algebraMap ℚ K r := by
    intro r hr
    apply hα
    refine ⟨(r - b) / 2, ?_⟩
    have : α = (γ - algebraMap ℚ K b) / 2 := by simp [hγ]
    rw [this, hr]
    simp
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hγsq
    exact hγrat 0 (by simpa using hγsq)
  -- clear denominators and extract the squarefree part
  set N : ℤ := q.num * q.den with hN
  have hN0 : N ≠ 0 := by
    simp only [hN]
    exact mul_ne_zero (Rat.num_ne_zero.mpr hq0) (by exact_mod_cast q.den_nz)
  have hqN : q * (q.den : ℚ) ^ 2 = (N : ℚ) := by
    have := Rat.mul_den_eq_num q
    simp only [hN]; push_cast
    rw [← this]; ring
  obtain ⟨a, k, hka, ha⟩ := Nat.sq_mul_squarefree N.natAbs
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hka
    exact hN0 (by omega)
  obtain ⟨n, hna, hnN⟩ : ∃ n : ℤ, n.natAbs = a ∧ N = (k : ℤ) ^ 2 * n := by
    rcases Int.natAbs_eq N with h | h
    · exact ⟨a, by simp, by rw [h, ← hka]; push_cast; ring⟩
    · exact ⟨-a, by simp, by rw [h, ← hka]; push_cast; ring⟩
  have hnsq : Squarefree n := Int.squarefree_natAbs.mp (hna ▸ ha)
  have hkK : (k : K) ≠ 0 := by exact_mod_cast hk0
  have hdK : (q.den : K) ≠ 0 := by exact_mod_cast q.den_nz
  have hβ : (γ * (q.den : K) / (k : K)) ^ 2 = (n : K) := by
    have h1 : algebraMap ℚ K q * (q.den : K) ^ 2 = (k : K) ^ 2 * (n : K) := by
      have h2 := congrArg (algebraMap ℚ K) hqN
      rw [hnN] at h2
      simpa using h2
    rw [div_pow, mul_pow, hγsq, h1]
    field_simp
  refine ⟨n, γ * (q.den : K) / (k : K), hnsq, ?_, hβ⟩
  rintro rfl
  have h1 : (γ * (q.den : K) / (k : K)) ^ 2 = 1 := by simpa using hβ
  have h2 : γ * (q.den : K) / (k : K) = 1 ∨ γ * (q.den : K) / (k : K) = -1 :=
    mul_self_eq_one_iff.mp (by rw [← sq]; exact h1)
  rcases h2 with h | h
  · apply hγrat ((k : ℚ) / q.den)
    have : γ = (k : K) / (q.den : K) := by
      rw [div_eq_iff hkK] at h
      rw [eq_div_iff hdK, h, one_mul]
    rw [this]; simp
  · apply hγrat (-(k : ℚ) / q.den)
    have : γ = -(k : K) / (q.den : K) := by
      rw [div_eq_iff hkK] at h
      rw [eq_div_iff hdK, h, neg_one_mul]
    rw [this]; simp

open Polynomial in
/-- A quadratic field containing a square root of `n` is `ℚ(√n)`. -/
theorem nonempty_algEquiv_of_sq (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (n : ℤ) [Fact (Irreducible (X ^ 2 - C (n : ℚ)))]
    (β : K) (hβ : β ^ 2 = (n : K)) :
    Nonempty (AdjoinRoot (X ^ 2 - C (n : ℚ)) ≃ₐ[ℚ] K) := by
  have hne : (X ^ 2 - C (n : ℚ)) ≠ 0 := (Fact.out : Irreducible (X ^ 2 - C (n : ℚ))).ne_zero
  have hev : aeval β (X ^ 2 - C (n : ℚ)) = 0 := by
    simp [hβ]
  let φ : AdjoinRoot (X ^ 2 - C (n : ℚ)) →ₐ[ℚ] K := AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ K) β hev
  have hfd : FiniteDimensional ℚ (AdjoinRoot (X ^ 2 - C (n : ℚ))) :=
    (AdjoinRoot.powerBasis hne).finite
  have hfr : Module.finrank ℚ (AdjoinRoot (X ^ 2 - C (n : ℚ))) = Module.finrank ℚ K := by
    rw [hK, (AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hfr).mp hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

open ClassNumberFormula in
theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (hdK : discr K = quadDisc m) :
    Nonempty (K ≃ₐ[ℚ] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by
  obtain ⟨n, β, hn, hn1, hβ⟩ := exists_sq_eq_squarefree K hK
  have hn0 : n ≠ 0 := hn.ne_zero
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (n : ℚ))) :=
    ⟨irreducible_X_sq_sub_C_of_squarefree n hn hn0 hn1⟩
  obtain ⟨e⟩ := nonempty_algEquiv_of_sq K hK n β hβ
  have hd : discr K = (if n % 4 = 1 then n else 4 * n) := by
    rw [← quadratic_adjoinRoot_discr n hn hn0 hn1]
    exact (NumberField.discr_eq_discr_of_algEquiv _ e).symm
  have hnm : n = m := by
    rw [hdK, quadDisc] at hd
    have hm4 : ¬ (4 : ℤ) ∣ m := fun ⟨t, ht⟩ => by
      have := hm 2 ⟨t, by rw [ht]; ring⟩
      exact absurd this (by decide)
    have hn4 : ¬ (4 : ℤ) ∣ n := fun ⟨t, ht⟩ => by
      have := hn 2 ⟨t, by rw [ht]; ring⟩
      exact absurd this (by decide)
    split_ifs at hd <;> omega
  subst hnm
  exact ⟨e.symm⟩
