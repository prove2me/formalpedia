-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_curveDvr
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:43:29.874307+00:00
-- url     : https://prove2.me/submissions/120d98d9-e2f0-4120-802d-0c5b777ce061

import Definitions.hex_73.hex_6d.Def_HodgeComputerFPT_PurityGlobal_CurveAlg

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham FptNormContactMap FptNormContactSeed FptPurityBadLocus

namespace FptPurityGlobal

private lemma derL_algebraMap_poly (p : Polynomial K) :
    derL (algebraMap (Polynomial K) LGamma p) = algebraMap (Polynomial K) LGamma p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c =>
    have hX : algebraMap (Polynomial K) LGamma Polynomial.X = tParamL := by
      rw [← algebraMap_tO0, IsScalarTower.algebraMap_apply (Polynomial K) O0Ring LGamma]
      rfl
    have hm : algebraMap (Polynomial K) LGamma (Polynomial.monomial n c) =
        algebraMap K LGamma c * tParamL ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) LGamma]
    rw [hm, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Derivation.leibniz_pow, derL_tParamL, Polynomial.derivative_monomial]
    simp only [smul_eq_mul, mul_one]
    cases n with
    | zero => simp
    | succ k =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hX, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) LGamma, map_mul, map_natCast,
        nsmul_eq_mul]
      ring

private lemma derL_ktField_mem_range (c : KtField) :
    ∃ c' : KtField, derL (algebraMap KtField LGamma c) = algebraMap KtField LGamma c' := by
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) c
  dsimp only
  have hb_ne : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hbK_ne : algebraMap (Polynomial K) KtField b.1 ≠ 0 := fun h0 =>
    hb_ne (IsFractionRing.injective (Polynomial K) KtField (h0.trans (map_zero _).symm))
  have hbL_ne : algebraMap (Polynomial K) LGamma b.1 ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma]
    exact fun h0 => hbK_ne (RingHom.injective (algebraMap KtField LGamma) (h0.trans (map_zero _).symm))
  let c' : KtField :=
    (algebraMap (Polynomial K) KtField (b.1 * a.derivative - a * b.1.derivative)) /
      (algebraMap (Polynomial K) KtField b.1) ^ 2
  refine ⟨c', ?_⟩
  have hspec := congrArg (algebraMap KtField LGamma) (IsLocalization.mk'_spec' KtField a b)
  rw [map_mul, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma,
    ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma] at hspec
  have hD := congrArg derL hspec
  rw [Derivation.leibniz, derL_algebraMap_poly, derL_algebraMap_poly, smul_eq_mul, smul_eq_mul] at hD
  have hc'L : algebraMap KtField LGamma c' =
      (algebraMap (Polynomial K) LGamma b.1 * algebraMap (Polynomial K) LGamma a.derivative -
        algebraMap (Polynomial K) LGamma a * algebraMap (Polynomial K) LGamma b.1.derivative) /
        (algebraMap (Polynomial K) LGamma b.1) ^ 2 := by
    simp only [c', map_div₀, map_pow, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma,
      map_sub, map_mul]
  rw [hc'L]
  apply mul_left_cancel₀ (pow_ne_zero 2 hbL_ne)
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hbL_ne)]
  linear_combination algebraMap (Polynomial K) LGamma b.1 * hD -
    algebraMap (Polynomial K) LGamma b.1.derivative * hspec

private lemma eq_C_of_derivative_eq_zero {p : Polynomial K} (hp : p.derivative = 0) :
    ∃ c : K, p = Polynomial.C c := by
  refine ⟨p.coeff 0, ?_⟩
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ]
    have hk : p.derivative.coeff k = 0 := by rw [hp]; rfl
    rw [Polynomial.coeff_derivative] at hk
    have hne : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp hk).resolve_right hne

private lemma ktField_mem_K_of_derL_eq_zero {c : KtField}
    (hc : derL (algebraMap KtField LGamma c) = 0) :
    ∃ k : K, c = algebraMap K KtField k := by
  classical
  have hex : ∃ n : ℕ, ∃ a b : Polynomial K, b ≠ 0 ∧ b.natDegree = n ∧
      algebraMap (Polynomial K) KtField b * c = algebraMap (Polynomial K) KtField a := by
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial K)) c
    exact ⟨b.1.natDegree, a, b.1, nonZeroDivisors.ne_zero b.2, rfl, IsLocalization.mk'_spec' KtField a b⟩
  let nMin := Nat.find hex
  obtain ⟨a, b, hb_ne, hb_deg, hbc⟩ := Nat.find_spec hex
  have hspecL := congrArg (algebraMap KtField LGamma) hbc
  rw [map_mul, ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma,
    ← IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma] at hspecL
  have hD := congrArg derL hspecL
  rw [Derivation.leibniz, hc, smul_zero, zero_add, smul_eq_mul,
    derL_algebraMap_poly, derL_algebraMap_poly] at hD
  have hba : b * a.derivative = a * b.derivative := by
    have hL : algebraMap (Polynomial K) LGamma (b * a.derivative) =
        algebraMap (Polynomial K) LGamma (a * b.derivative) := by
      rw [map_mul, map_mul]
      calc algebraMap (Polynomial K) LGamma b * algebraMap (Polynomial K) LGamma a.derivative
          = algebraMap (Polynomial K) LGamma b *
              (algebraMap KtField LGamma c * algebraMap (Polynomial K) LGamma b.derivative) := by
            rw [← hD]
        _ = (algebraMap (Polynomial K) LGamma b * algebraMap KtField LGamma c) *
              algebraMap (Polynomial K) LGamma b.derivative := by ring
        _ = algebraMap (Polynomial K) LGamma a * algebraMap (Polynomial K) LGamma b.derivative := by
            rw [hspecL]
    have hinj : Function.Injective (algebraMap (Polynomial K) LGamma) := by
      have hcomp : algebraMap (Polynomial K) LGamma =
          (algebraMap KtField LGamma).comp (algebraMap (Polynomial K) KtField) :=
        RingHom.ext fun p => IsScalarTower.algebraMap_apply (Polynomial K) KtField LGamma p
      rw [hcomp]
      exact (RingHom.injective (algebraMap KtField LGamma)).comp
        (IsFractionRing.injective (Polynomial K) KtField)
    exact hinj hL
  have hdeg0 : b.natDegree = 0 := by
    by_contra hpos
    have hb_nu : ¬ IsUnit b := fun hu => hpos (Polynomial.natDegree_eq_zero_of_isUnit hu)
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hb_nu hb_ne
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_deg_pos : 0 < q.natDegree := by
      by_contra h0
      have hq0 : q.natDegree = 0 := by omega
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hc0 : q.coeff 0 ≠ 0 := fun h => hq_irr.ne_zero (by rw [hqC, h, map_zero])
      exact hq_irr.not_isUnit (by rw [hqC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hq_ndvd_a : ¬ (q ∣ a) := by
      rintro ⟨a', ha'⟩
      obtain ⟨b', hb'⟩ := hq_dvd
      have hb'_ne : b' ≠ 0 := fun h => hb_ne (by rw [hb', h, mul_zero])
      have hlt : b'.natDegree < nMin := by
        change b'.natDegree < Nat.find hex
        rw [← hb_deg, hb', Polynomial.natDegree_mul hq_irr.ne_zero hb'_ne]
        omega
      have hbc' : algebraMap (Polynomial K) KtField b' * c = algebraMap (Polynomial K) KtField a' := by
        have hqK_ne : algebraMap (Polynomial K) KtField q ≠ 0 := fun h =>
          hq_irr.ne_zero (IsFractionRing.injective (Polynomial K) KtField (h.trans (map_zero _).symm))
        apply mul_left_cancel₀ hqK_ne
        rw [← mul_assoc, ← map_mul, ← hb', ← map_mul, ← ha']
        exact hbc
      exact Nat.find_min hex hlt ⟨a', b', hb'_ne, rfl, hbc'⟩
    have hpow_ex : ∃ m : ℕ, ¬ (q ^ (m + 1) ∣ b) := by
      refine ⟨b.natDegree, ?_⟩
      rintro ⟨w, hw⟩
      have hw_ne : w ≠ 0 := fun h => hb_ne (by rw [hw, h, mul_zero])
      have hd : b.natDegree = (q ^ (b.natDegree + 1)).natDegree + w.natDegree := by
        conv_lhs => rw [hw]
        rw [Polynomial.natDegree_mul (pow_ne_zero _ hq_irr.ne_zero) hw_ne]
      rw [Polynomial.natDegree_pow] at hd
      nlinarith
    let m := Nat.find hpow_ex
    have hm_ndvd : ¬ (q ^ (m + 1) ∣ b) := Nat.find_spec hpow_ex
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_add, pow_one] at hm_ndvd
      exact hm_ndvd hq_dvd
    have hm_dvd : q ^ m ∣ b := by
      have hlt : m - 1 < m := by omega
      have h := Nat.find_min hpow_ex hlt
      push Not at h
      rwa [show m - 1 + 1 = m by omega] at h
    obtain ⟨u, hu⟩ := hm_dvd
    have hq_ndvd_u : ¬ (q ∣ u) := by
      rintro ⟨v, rfl⟩
      exact hm_ndvd ⟨v, by rw [hu, pow_succ]; ring⟩
    have hq_ndvd_q' : ¬ (q ∣ q.derivative) := by
      have hq'_ne : q.derivative ≠ 0 := by
        intro h0
        obtain ⟨c₀, hc₀⟩ := eq_C_of_derivative_eq_zero h0
        rw [hc₀, Polynomial.natDegree_C] at hq_deg_pos
        omega
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hq'_ne
      have hlt := Polynomial.natDegree_derivative_lt (show q.natDegree ≠ 0 by omega)
      omega
    have hbd : b.derivative =
        q ^ (m - 1) * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative) := by
      rw [hu, Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hpow : q ^ m = q ^ (m - 1) * q := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      simp only [Polynomial.C_eq_natCast]
      ring
    have hdvd_rhs : q ^ m ∣ a * b.derivative := by
      rw [← hba, hu]; exact ⟨u * a.derivative, by ring⟩
    rw [hbd] at hdvd_rhs
    have hpow : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ]; congr 1; omega
    rw [hpow] at hdvd_rhs
    have hdvd_q : q ∣ a * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative) := by
      obtain ⟨w, hw⟩ := hdvd_rhs
      refine ⟨w, mul_left_cancel₀ (pow_ne_zero (m - 1) hq_irr.ne_zero) ?_⟩
      calc q ^ (m - 1) * (a * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative))
          = a * (q ^ (m - 1) * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative)) := by ring
        _ = q ^ (m - 1) * q * w := hw
        _ = q ^ (m - 1) * (q * w) := by ring
    have hdvd_term : q ∣ a * (Polynomial.C (m : K) * q.derivative * u) := by
      have h1 : a * (Polynomial.C (m : K) * q.derivative * u) =
          a * (Polynomial.C (m : K) * q.derivative * u + q * u.derivative) -
            q * (a * u.derivative) := by ring
      rw [h1]
      exact dvd_sub hdvd_q (dvd_mul_right q _)
    have hm_ne : (m : K) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hq_ndvd_m : ¬ (q ∣ Polynomial.C (m : K)) := fun hd =>
      hq_irr.not_isUnit (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr hm_ne).map Polynomial.C))
    rcases hq_prime.dvd_or_dvd hdvd_term with h1 | h2
    · exact hq_ndvd_a h1
    · rcases hq_prime.dvd_or_dvd h2 with h21 | h22
      · rcases hq_prime.dvd_or_dvd h21 with h31 | h32
        · exact hq_ndvd_m h31
        · exact hq_ndvd_q' h32
      · exact hq_ndvd_u h22
  have hbC : b = Polynomial.C (b.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hb0_ne : b.coeff 0 ≠ 0 := fun h => hb_ne (by rw [hbC, h, map_zero])
  have ha'0 : a.derivative = 0 := by
    rw [hbC, Polynomial.derivative_C, mul_zero] at hba
    exact (mul_eq_zero.mp hba).resolve_left (by rw [← hbC]; exact hb_ne)
  obtain ⟨a₀, haC⟩ := eq_C_of_derivative_eq_zero ha'0
  refine ⟨a₀ / b.coeff 0, ?_⟩
  have hbK_ne : algebraMap K KtField (b.coeff 0) ≠ 0 :=
    fun h => hb0_ne (RingHom.injective (algebraMap K KtField) (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hbK_ne
  have h1 : algebraMap K KtField (b.coeff 0) * c = algebraMap K KtField a₀ := by
    have hC1 : algebraMap (Polynomial K) KtField b = algebraMap K KtField (b.coeff 0) := by
      conv_lhs => rw [hbC]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) KtField]
    have hC2 : algebraMap (Polynomial K) KtField a = algebraMap K KtField a₀ := by
      conv_lhs => rw [haC]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) KtField]
    rwa [hC1, hC2] at hbc
  rw [h1, ← map_mul, mul_div_cancel₀ _ hb0_ne]

private lemma poly_sum_coeff {R : Type} [Semiring R] (n : ℕ) (f : ℕ → Polynomial R) (i : ℕ) :
    (∑ j ∈ Finset.range n, f j).coeff i = ∑ j ∈ Finset.range n, (f j).coeff i :=
  Polynomial.finsetSum_coeff (Finset.range n) f i

/-- Any `x : LGamma` with `derL x = 0` is integral (algebraic) over `K`. -/
lemma isIntegral_K_of_derL_eq_zero {x : LGamma} (hx : derL x = 0) :
    IsIntegral K x := by
  have : FiniteDimensional KtField LGamma := finiteDimensional_LGamma_over_Kt
  have hx_int : IsIntegral KtField x := Algebra.IsIntegral.isIntegral x
  let P : Polynomial KtField := minpoly KtField x
  have hP_monic : P.Monic := minpoly.monic hx_int
  have hP_aeval : Polynomial.aeval x P = 0 := minpoly.aeval KtField x
  choose derCoeff hderCoeff using fun i : ℕ => derL_ktField_mem_range (P.coeff i)
  let Q : Polynomial KtField :=
    ∑ i ∈ Finset.range P.natDegree, Polynomial.C (derCoeff i) * Polynomial.X ^ i
  have hQ_aeval : Polynomial.aeval x Q = 0 := by
    have hsum := Polynomial.aeval_eq_sum_range (p := P) x
    rw [hP_aeval] at hsum
    have hD := congrArg derL hsum.symm
    rw [map_zero, map_sum, Finset.sum_range_succ] at hD
    have htop : derL (P.coeff P.natDegree • x ^ P.natDegree) = 0 := by
      rw [show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff, one_smul,
        Derivation.leibniz_pow, hx, smul_eq_mul, mul_zero, nsmul_eq_mul, mul_zero]
    rw [htop, add_zero] at hD
    rw [map_sum, ← hD]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def,
      Derivation.leibniz, Derivation.leibniz_pow, hx, smul_eq_mul, smul_eq_mul, mul_zero,
      nsmul_eq_mul, mul_zero, mul_zero, zero_add, smul_eq_mul, hderCoeff i, mul_comm]
  have hQ_deg : Q.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe P.natDegree)).mpr
    intro i hi
    have hil : i < P.natDegree := Finset.mem_range.mp hi
    calc (Polynomial.C (derCoeff i) * Polynomial.X ^ i).degree
        ≤ (Polynomial.C (derCoeff i)).degree + (Polynomial.X ^ i).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + (i : WithBot ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · rw [Polynomial.degree_X_pow]
      _ < (P.natDegree : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hil
  have hQ0 : Q = 0 := by
    by_contra hne
    let Q₁ : Polynomial KtField := Polynomial.C Q.leadingCoeff⁻¹ * Q
    have hQ₁_monic : Q₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne)
    have hQ₁_ev : Polynomial.aeval x Q₁ = 0 := by
      rw [map_mul, hQ_aeval, mul_zero]
    have hQ₁_deg : Q₁.degree = Q.degree := by
      rw [Polynomial.degree_mul, Polynomial.degree_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hne)),
        zero_add]
    exact absurd (hQ₁_deg.trans_lt hQ_deg) (not_lt_of_ge (minpoly.min KtField x hQ₁_monic hQ₁_ev))
  have hcoeff_K : ∀ i : ℕ, ∃ k : K, P.coeff i = algebraMap K KtField k := by
    intro i
    by_cases hi : i < P.natDegree
    · have hci0 : derCoeff i = 0 := by
        have h := congrArg (fun f : Polynomial KtField => f.coeff i) hQ0
        dsimp only [Q] at h
        rw [Polynomial.coeff_zero, poly_sum_coeff, Finset.sum_eq_single i] at h
        · simpa using h
        · intro j _ hji
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hji.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
      have hd0 : derL (algebraMap KtField LGamma (P.coeff i)) = 0 := by
        rw [hderCoeff i, hci0, map_zero]
      exact ktField_mem_K_of_derL_eq_zero hd0
    · by_cases heq : i = P.natDegree
      · subst heq; exact ⟨1, by rw [map_one]; exact hP_monic.leadingCoeff⟩
      · exact ⟨0, by rw [map_zero]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)⟩
  choose cK hcK using hcoeff_K
  let PK : Polynomial K :=
    Polynomial.X ^ P.natDegree +
      ∑ i ∈ Finset.range P.natDegree, Polynomial.C (cK i) * Polynomial.X ^ i
  have hPK_top : PK.coeff P.natDegree = 1 := by
    simp only [PK, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte]
    rw [poly_sum_coeff]
    have h0 : ∑ j ∈ Finset.range P.natDegree,
        (Polynomial.C (cK j) * Polynomial.X ^ j).coeff P.natDegree = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hne : P.natDegree ≠ j := by have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
    rw [h0, add_zero]
  have hPK_map : PK.map (algebraMap K KtField) = P := by
    ext i
    rw [Polynomial.coeff_map]
    by_cases hi : i < P.natDegree
    · rw [hcK i]
      congr 1
      simp only [PK, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        show i ≠ P.natDegree by omega, ↓reduceIte, zero_add]
      rw [poly_sum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [Polynomial.coeff_C_mul_X_pow]; simp [hji.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
    · by_cases heq : i = P.natDegree
      · subst heq
        rw [hPK_top, map_one]
        exact (show P.coeff P.natDegree = 1 from hP_monic.leadingCoeff).symm
      · have hgt : P.natDegree < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        have h0 : PK.coeff i = 0 := by
          simp only [PK, Polynomial.coeff_add, Polynomial.coeff_X_pow, show i ≠ P.natDegree by omega,
            ↓reduceIte, zero_add]
          rw [poly_sum_coeff]
          apply Finset.sum_eq_zero
          intro j hj
          have hne : i ≠ j := by have := Finset.mem_range.mp hj; omega
          rw [Polynomial.coeff_C_mul_X_pow]; simp [hne]
        rw [h0, map_zero]
  refine ⟨PK, ?_, ?_⟩
  · have hdeg : PK.natDegree = P.natDegree := by
      have h1 := Polynomial.natDegree_map_eq_of_injective
        (RingHom.injective (algebraMap K KtField)) (p := PK)
      rw [hPK_map] at h1
      exact h1.symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hPK_top]
  · have h1 : Polynomial.aeval x PK = Polynomial.aeval x (PK.map (algebraMap K KtField)) := by
      rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval x PK = 0
    rw [h1, hPK_map]
    exact hP_aeval

lemma kaehler_D_eq_zero_of_isIntegral_K {A : Type} [CommRing A] [IsDomain A]
    [Algebra K A] {x : A} (hx : IsIntegral K x) :
    KaehlerDifferential.D K A x = 0 := by
  let P : Polynomial K := minpoly K x
  have hP_irr : Irreducible P := minpoly.irreducible hx
  have hP_aeval : Polynomial.aeval x P = 0 := minpoly.aeval K x
  have hP_deg : P.natDegree ≠ 0 := by
    intro h0
    have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 ≠ 0 := fun h => hP_irr.ne_zero (by rw [hC, h, map_zero])
    exact hP_irr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := eq_C_of_derivative_eq_zero h0
    have hc0 : c ≠ 0 := fun h => hP_irr.ne_zero (by rw [hc, h, map_zero])
    exact hP_irr.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
  have hndvd : ¬ (P ∣ P.derivative) := fun hd =>
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hd hP'_ne) (Polynomial.natDegree_derivative_lt hP_deg)
  have hcop : IsCoprime P P.derivative := hP_irr.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have hD_aeval : ∀ f : Polynomial K,
      KaehlerDifferential.D K A (Polynomial.aeval x f) =
        Polynomial.aeval x f.derivative • KaehlerDifferential.D K A x := by
    intro f
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_smul, hp, hq]
    | monomial n c =>
      rw [Polynomial.derivative_monomial]
      conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
        Derivation.leibniz_pow]
      cases n with
      | zero => simp
      | succ k =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul A (k + 1), smul_smul, smul_smul]
  have h0 := congrArg (KaehlerDifferential.D K A) hP_aeval
  rw [map_zero, hD_aeval P] at h0
  have hunit : Polynomial.aeval x v * Polynomial.aeval x P.derivative = 1 := by
    have h1 := congrArg (Polynomial.aeval x) huv
    rw [map_add, map_mul, map_mul, map_one, hP_aeval, mul_zero, zero_add] at h1
    exact h1
  calc KaehlerDifferential.D K A x
      = (1 : A) • KaehlerDifferential.D K A x := (one_smul A _).symm
    _ = (Polynomial.aeval x v * Polynomial.aeval x P.derivative) • KaehlerDifferential.D K A x := by
        rw [hunit]
    _ = Polynomial.aeval x v • (Polynomial.aeval x P.derivative • KaehlerDifferential.D K A x) :=
        mul_smul _ _ _
    _ = 0 := by rw [h0, smul_zero]

/-! ### 1.4: DVR Differential Regularity on Dedekind Domains Finite over `K[t]` -/

/-- For any `A` finite over `Polynomial K` and prime `p` of `A`,
`KaehlerDifferential K (Localization.AtPrime p)` is finitely generated over `Localization.AtPrime p`. -/
private lemma kaehler_atPrime_fg {A : Type} [CommRing A] [Algebra K A]
    [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A] (p : Ideal A) [p.IsPrime] :
    (⊤ : Submodule (Localization.AtPrime p) (KaehlerDifferential K (Localization.AtPrime p))).FG := by
  classical
  let Ov := Localization.AtPrime p
  have hfgA : (⊤ : Submodule (Polynomial K) A).FG := Module.Finite.fg_top
  obtain ⟨Bfin, hBfin⟩ := hfgA
  let tA : A := algebraMap (Polynomial K) A Polynomial.X
  let gen : Finset (KaehlerDifferential K Ov) :=
    insert (KaehlerDifferential.D K Ov (algebraMap A Ov tA))
      (Bfin.image fun b => KaehlerDifferential.D K Ov (algebraMap A Ov b))
  refine ⟨gen, ?_⟩
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  have hA : ∀ a : A, KaehlerDifferential.D K Ov (algebraMap A Ov a) ∈ Submodule.span Ov (gen : Set _) := by
    have hpoly : ∀ f : Polynomial K,
        KaehlerDifferential.D K Ov (algebraMap A Ov (algebraMap (Polynomial K) A f)) ∈
          Submodule.span Ov (gen : Set _) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ =>
        rw [map_add, map_add, map_add]
        exact Submodule.add_mem _ h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) A,
          ← IsScalarTower.algebraMap_apply K A Ov, Derivation.leibniz, Derivation.map_algebraMap,
          smul_zero, add_zero, Derivation.leibniz_pow]
        apply Submodule.smul_mem
        rw [← Nat.cast_smul_eq_nsmul Ov n]
        apply Submodule.smul_mem
        apply Submodule.smul_mem
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    intro a
    have ha : a ∈ Submodule.span (Polynomial K) (Bfin : Set A) := by rw [hBfin]; trivial
    rw [Submodule.mem_span_finset] at ha
    obtain ⟨f, _, hfa⟩ := ha
    rw [← hfa, map_sum, map_sum]
    apply Submodule.sum_mem
    intro b hb
    rw [Algebra.smul_def, map_mul, Derivation.leibniz]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (hpoly (f b)))
    exact Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)))
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  dsimp only
  have hspec := congrArg (KaehlerDifferential.D K Ov) (IsLocalization.mk'_spec' Ov a s)
  rw [Derivation.leibniz] at hspec
  have hus : IsUnit (algebraMap A Ov s.1) := IsLocalization.map_units Ov s
  have hD : KaehlerDifferential.D K Ov (IsLocalization.mk' Ov a s) =
      hus.unit⁻¹.1 • (KaehlerDifferential.D K Ov (algebraMap A Ov a) -
        IsLocalization.mk' Ov a s • KaehlerDifferential.D K Ov (algebraMap A Ov s.1)) := by
    have h1 : algebraMap A Ov s.1 • KaehlerDifferential.D K Ov (IsLocalization.mk' Ov a s) =
        KaehlerDifferential.D K Ov (algebraMap A Ov a) -
          IsLocalization.mk' Ov a s • KaehlerDifferential.D K Ov (algebraMap A Ov s.1) :=
      eq_sub_of_add_eq hspec
    rw [← h1, smul_smul, hus.val_inv_mul, one_smul]
  rw [hD]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hA a) (Submodule.smul_mem _ _ (hA s.1)))

/-- **DVR Cyclicity of `Ω¹_{O_v/K}` via Nakayama's Lemma:** For any Dedekind domain `A` finite
over `Polynomial K` and nonzero prime `p` of `A`, `KaehlerDifferential K (Localization.AtPrime p)`
is generated as a module over `O_v = Localization.AtPrime p` by `D ϖ` for any uniformizer `ϖ`. -/
lemma kaehler_atPrime_cyclic {A : Type} [CommRing A] [IsDedekindDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥)
    (ϖ : Localization.AtPrime p) (hϖ : Irreducible ϖ) :
    ∀ ω : KaehlerDifferential K (Localization.AtPrime p),
      ∃ c : Localization.AtPrime p, ω = c • KaehlerDifferential.D K (Localization.AtPrime p) ϖ := by
  have : p.IsPrime := hp
  have : p.IsMaximal := hp.isMaximal hp0
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  have : FiniteDimensional K (A ⧸ p) := finiteDimensional_quotient_of_finite_poly p hp hp0
  let Ov := Localization.AtPrime p
  have : IsDiscreteValuationRing Ov :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hp0 Ov
  have hmax : IsLocalRing.maximalIdeal Ov = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  let N : Submodule Ov (KaehlerDifferential K Ov) :=
    Submodule.span Ov {KaehlerDifferential.D K Ov ϖ}
  let mOv : Ideal Ov := IsLocalRing.maximalIdeal Ov
  have hle : (⊤ : Submodule Ov (KaehlerDifferential K Ov)) ≤ N ⊔ mOv • ⊤ := by
    conv_lhs => rw [← KaehlerDifferential.span_range_derivation]
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have huκ : ∀ y : p.primeCompl, IsUnit (Ideal.Quotient.mk p y.1) := fun y =>
      isUnit_iff_ne_zero.mpr fun h0 => y.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    let redRing : Ov →+* (A ⧸ p) := IsLocalization.lift huκ
    have hker : ∀ z : Ov, redRing z = 0 ↔ z ∈ mOv := by
      intro z
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
      dsimp only
      have hspec := congrArg redRing (IsLocalization.mk'_spec' Ov a s)
      rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hspec
      have hs_ne : Ideal.Quotient.mk p s.1 ≠ 0 := fun h0 => s.2 (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      constructor
      · intro hz0
        rw [hz0, mul_zero] at hspec
        have hap : a ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hspec.symm
        change IsLocalization.mk' Ov a s ∈ IsLocalRing.maximalIdeal Ov
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Rₚ := Ov) (p := p)]
        have hmk : IsLocalization.mk' Ov a s = IsLocalization.mk' Ov 1 s * algebraMap A Ov a := by
          have h1 : IsLocalization.mk' Ov 1 s * algebraMap A Ov s.1 = 1 := by
            rw [mul_comm, IsLocalization.mk'_spec', map_one]
          calc IsLocalization.mk' Ov a s
              = (IsLocalization.mk' Ov 1 s * algebraMap A Ov s.1) * IsLocalization.mk' Ov a s := by
                rw [h1, one_mul]
            _ = IsLocalization.mk' Ov 1 s * (algebraMap A Ov s.1 * IsLocalization.mk' Ov a s) := by ring
            _ = IsLocalization.mk' Ov 1 s * algebraMap A Ov a := by rw [IsLocalization.mk'_spec']
        rw [hmk]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hap)
      · intro hzM
        have hap : a ∈ p := by
          have ha_mem : algebraMap A Ov a ∈ IsLocalRing.maximalIdeal Ov := by
            rw [← IsLocalization.mk'_spec' Ov a s]
            exact Ideal.mul_mem_left _ _ hzM
          exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Ov p a).mp ha_mem
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hap] at hspec
        exact (mul_eq_zero.mp hspec).resolve_left hs_ne
    have hred_K : ∀ c : K, redRing (algebraMap K Ov c) = algebraMap K (A ⧸ p) c := by
      intro c
      rw [IsScalarTower.algebraMap_apply K A Ov, IsLocalization.lift_eq]
      rfl
    let P : Polynomial K := minpoly K (redRing x)
    have hx_int : IsIntegral K (redRing x) := Algebra.IsIntegral.isIntegral (redRing x)
    have hP_irr : Irreducible P := minpoly.irreducible hx_int
    have hP_ev : Polynomial.aeval (redRing x) P = 0 := minpoly.aeval K (redRing x)
    have hP_deg : P.natDegree ≠ 0 := by
      intro h0
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : P.coeff 0 ≠ 0 := fun h => hP_irr.ne_zero (by rw [hC, h, map_zero])
      exact hP_irr.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hP'_ne : P.derivative ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := eq_C_of_derivative_eq_zero h0
      have hc0 : c ≠ 0 := fun h => hP_irr.ne_zero (by rw [hc, h, map_zero])
      exact hP_irr.not_isUnit (by rw [hc]; exact (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C)
    have hP'_ev_ne : Polynomial.aeval (redRing x) P.derivative ≠ 0 := by
      intro h0
      have hdvd : P ∣ P.derivative := minpoly.dvd K (redRing x) h0
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hP'_ne)
        (Polynomial.natDegree_derivative_lt hP_deg)
    have hred_aeval : ∀ f : Polynomial K,
        redRing (Polynomial.aeval x f) = Polynomial.aeval (redRing x) f := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, hred_K]
    have hPx_mem : Polynomial.aeval x P ∈ mOv := (hker _).mp (by rw [hred_aeval, hP_ev])
    rw [show mOv = Ideal.span {ϖ} from hmax, Ideal.mem_span_singleton] at hPx_mem
    obtain ⟨b, hb⟩ := hPx_mem
    have hP'x_unit : IsUnit (Polynomial.aeval x P.derivative) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      exact hP'_ev_ne (by rw [← hred_aeval]; exact (hker _).mpr hmem)
    have hD_aeval : ∀ f : Polynomial K,
        KaehlerDifferential.D K Ov (Polynomial.aeval x f) =
          Polynomial.aeval x f.derivative • KaehlerDifferential.D K Ov x := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ h₁ h₂ => simp only [map_add, add_smul, h₁, h₂]
      | monomial n c =>
        rw [Polynomial.derivative_monomial]
        conv_lhs => rw [← Polynomial.C_mul_X_pow_eq_monomial]
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
          Derivation.leibniz_pow]
        cases n with
        | zero => simp
        | succ k =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
            map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul Ov (k + 1), smul_smul, smul_smul]
    have hD_eq := congrArg (KaehlerDifferential.D K Ov) hb
    rw [hD_aeval P, Derivation.leibniz] at hD_eq
    have hDx : KaehlerDifferential.D K Ov x =
        (hP'x_unit.unit⁻¹.1 * b) • KaehlerDifferential.D K Ov ϖ +
          ϖ • (hP'x_unit.unit⁻¹.1 • KaehlerDifferential.D K Ov b) := by
      have h1 := congrArg (hP'x_unit.unit⁻¹.1 • ·) hD_eq
      rw [smul_smul, hP'x_unit.val_inv_mul, one_smul, smul_add, smul_smul, smul_smul,
        mul_comm hP'x_unit.unit⁻¹.1 ϖ, ← smul_smul] at h1
      rw [h1, add_comm]
    rw [hDx]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))) ?_
    exact Submodule.smul_mem_smul
      (show ϖ ∈ mOv by rw [show mOv = Ideal.span {ϖ} from hmax]; exact Ideal.subset_span rfl)
      Submodule.mem_top
  have htop : N = ⊤ := by
    have hnak := Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson
      (kaehler_atPrime_fg p) (IsLocalRing.maximalIdeal_le_jacobson ⊥) hle
    rw [sup_top_eq, Submodule.bot_smul, sup_bot_eq] at hnak
    exact hnak.symm
  intro ω
  have hmem : ω ∈ N := by rw [htop]; trivial
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨c, rfl⟩

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalCurveDvrBundle where
  isIntegral_K_of_derL_eq_zero := FptPurityGlobal.isIntegral_K_of_derL_eq_zero
  kaehler_D_eq_zero_of_isIntegral_K := FptPurityGlobal.kaehler_D_eq_zero_of_isIntegral_K
  kaehler_atPrime_cyclic := FptPurityGlobal.kaehler_atPrime_cyclic
