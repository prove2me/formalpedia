-- Prove2me | solution 1 for ClassNumberFormula.exists_quadratic_field_discr_eq_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T22:45:36.352046+00:00
-- url     : https://prove2.me/submissions/8e3d0b44-c6f0-416a-bcc8-10a61dacd201

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker

open NumberField NumberField.InfinitePlace ClassNumberFormula

private lemma discr_of_quad_basis {K : Type*} [Field K] [NumberField K]
    (b : Module.Basis (Fin 2) ℤ (𝓞 K)) (hb0 : b 0 = 1) (t n : ℤ)
    (hα2 : (b 1) ^ 2 = (t : 𝓞 K) * b 1 - (n : 𝓞 K)) :
    discr K = t ^ 2 - 4 * n := by
  have hrank : Module.finrank ℤ (𝓞 K) = 2 := by
    simpa using Module.finrank_eq_card_basis b
  let α : 𝓞 K := b 1
  have htr1 : Algebra.trace ℤ (𝓞 K) (1 : 𝓞 K) = 2 := by
    rw [← (algebraMap ℤ (𝓞 K)).map_one, Algebra.trace_algebraMap, hrank]
    simp
  have htrα : Algebra.trace ℤ (𝓞 K) α = t := by
    rw [Algebra.trace_eq_matrix_trace b α]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply]
    change (b.repr (α * b 0)) 0 + (b.repr (α * b 1)) 1 = t
    rw [hb0, mul_one]
    have h0 : b.repr α 0 = 0 := by dsimp [α]; simp
    have h1_val : b.repr (α * α) 1 = t := by
      have ht_smul : (t : 𝓞 K) * α = t • α := by simp [Algebra.smul_def]
      rw [← sq, hα2, ht_smul, show (n : 𝓞 K) = n • b 0 by rw [hb0]; simp [Algebra.smul_def],
        map_sub, map_smul, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        show b.repr α 1 = 1 from by dsimp [α]; simp, show b.repr (b 0) 1 = 0 by simp]
      simp
    rw [h0, h1_val, zero_add]
  have htrα2 : Algebra.trace ℤ (𝓞 K) (α ^ 2) = t ^ 2 - 2 * n := by
    have ht_smul : (t : 𝓞 K) * α = t • α := by simp [Algebra.smul_def]
    change Algebra.trace ℤ (𝓞 K) ((b 1) ^ 2) = t ^ 2 - 2 * n
    rw [hα2]
    change Algebra.trace ℤ (𝓞 K) ((t : 𝓞 K) * α - (n : 𝓞 K)) = t ^ 2 - 2 * n
    rw [ht_smul, map_sub, map_smul, htrα,
      show (n : 𝓞 K) = algebraMap ℤ (𝓞 K) n from rfl, Algebra.trace_algebraMap, hrank]
    simp
    ring
  rw [← NumberField.discr_eq_discr K b, Algebra.discr_def, Matrix.det_fin_two]
  change Algebra.trace ℤ (𝓞 K) (b 0 * b 0) * Algebra.trace ℤ (𝓞 K) (b 1 * b 1) -
    Algebra.trace ℤ (𝓞 K) (b 0 * b 1) * Algebra.trace ℤ (𝓞 K) (b 1 * b 0) = t ^ 2 - 4 * n
  have hα_def : b 1 = α := rfl
  simp only [hb0, hα_def, one_mul, mul_one, ← sq, one_pow]
  rw [htr1, htrα, htrα2]
  ring

private lemma quadratic_discr_of_integral_basis_aux (m : ℤ)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))))
    (hb0 : (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1)
    (hb1 : (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) =
      (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2
       else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) :
    discr (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = (if m % 4 = 1 then m else 4 * m) := by
  let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (m : ℚ)
  let θ : AdjoinRoot P := AdjoinRoot.root P
  have hθ2 : θ ^ 2 = (m : AdjoinRoot P) := by
    have hev := AdjoinRoot.eval₂_root P
    dsimp [P] at hev
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
    have hm_of : (AdjoinRoot.of P) (m : ℚ) = (m : AdjoinRoot P) := by simp
    rw [hm_of] at hev
    exact sub_eq_zero.mp hev
  have hb0' : b 0 = 1 := Subtype.ext hb0
  by_cases hm4 : m % 4 = 1
  · rw [if_pos hm4] at hb1 ⊢
    let k : ℤ := (m - 1) / 4
    have hmk : m = 4 * k + 1 := by dsimp [k]; omega
    have hmkQ : (m : AdjoinRoot P) = 4 * (k : AdjoinRoot P) + 1 := by exact_mod_cast hmk
    have hα2 : (b 1) ^ 2 = ((1 : ℤ) : 𝓞 (AdjoinRoot P)) * b 1 - ((-k : ℤ) : 𝓞 (AdjoinRoot P)) := by
      apply Subtype.ext
      change ((b 1 : AdjoinRoot P) ^ 2) = (1 : AdjoinRoot P) * (b 1 : AdjoinRoot P) - ((-k : ℤ) : AdjoinRoot P)
      rw [hb1]
      dsimp [P, θ] at hθ2 ⊢
      calc ((1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2) ^ 2
          = (1 + 2 * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) +
              AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) ^ 2) / 4 := by ring
        _ = (1 + 2 * AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)) +
              (4 * (k : AdjoinRoot P) + 1)) / 4 := by rw [hθ2, hmkQ]
        _ = 1 * ((1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2) -
              ((-k : ℤ) : AdjoinRoot P) := by push_cast; ring
    rw [discr_of_quad_basis b hb0' 1 (-k) hα2]
    linarith [hmk]
  · rw [if_neg hm4] at hb1 ⊢
    have hα2 : (b 1) ^ 2 = ((0 : ℤ) : 𝓞 (AdjoinRoot P)) * b 1 - ((-m : ℤ) : 𝓞 (AdjoinRoot P)) := by
      apply Subtype.ext
      change ((b 1 : AdjoinRoot P) ^ 2) = ((0 : ℤ) : AdjoinRoot P) * (b 1 : AdjoinRoot P) - ((-m : ℤ) : AdjoinRoot P)
      rw [hb1]
      dsimp [P, θ] at hθ2 ⊢
      rw [hθ2]
      push_cast
      ring
    rw [discr_of_quad_basis b hb0' 0 (-m) hα2]
    ring

private lemma quadratic_integral_basis_aux (m : ℤ) (hm : Squarefree m) (hm0 : m ≠ 0) (hm1 : m ≠ 1)
    [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))] :
    ∃ b : Module.Basis (Fin 2) ℤ (𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))),
      (b 0 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) = 1 ∧
      (b 1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) =
        (if m % 4 = 1 then (1 + AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) / 2
         else AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) := by
  let _ := hm0
  let _ := hm1
  let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (m : ℚ)
  let K := AdjoinRoot P
  let θ : K := AdjoinRoot.root P
  have hP_ne : P ≠ 0 := (Fact.out : Irreducible P).ne_zero
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hθ2 : θ ^ 2 = (m : K) := by
    have hev := AdjoinRoot.eval₂_root P
    dsimp [P] at hev
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
    have hm_of : (AdjoinRoot.of P) (m : ℚ) = (m : K) := by simp [K]
    rw [hm_of] at hev
    exact sub_eq_zero.mp hev
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis hP_ne
  have hpb_dim : pb.dim = 2 := (AdjoinRoot.powerBasis_dim hP_ne).trans hP_deg
  let BQ : Module.Basis (Fin 2) ℚ K := pb.basis.reindex (finCongr hpb_dim)
  have hBQ0 : BQ 0 = 1 := by
    dsimp [BQ]; rw [Module.Basis.coe_reindex]; simp
  have hBQ1 : BQ 1 = θ := by
    dsimp [BQ]; rw [Module.Basis.coe_reindex]; simp [pb, AdjoinRoot.powerBasis_gen, θ]
  have hBQ_unique : ∀ a b : ℚ, (a : K) + (b : K) * θ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hvec : a • BQ 0 + b • BQ 1 = 0 := by
      rw [hBQ0, hBQ1, Algebra.smul_def, Algebra.smul_def, mul_one]; simpa using hab
    have h0 := congrArg (fun z => BQ.repr z 0) hvec
    have h1 := congrArg (fun z => BQ.repr z 1) hvec
    simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.zero_apply, BQ.repr_self, smul_eq_mul, Finsupp.single_apply] at h0 h1
    norm_num at h0 h1
    exact ⟨h0, h1⟩
  let ω : K := if m % 4 = 1 then (1 + θ) / 2 else θ
  have hω_int : IsIntegral ℤ ω := by
    dsimp [ω]
    by_cases hm4 : m % 4 = 1
    · rw [if_pos hm4]
      let k : ℤ := (m - 1) / 4
      have hmk : m = 4 * k + 1 := by dsimp [k]; omega
      have hmkK : (m : K) = 4 * (k : K) + 1 := by
        have hq : (m : ℚ) = 4 * (k : ℚ) + 1 := by exact_mod_cast hmk
        simpa [map_ofNat] using congrArg (algebraMap ℚ K) hq
      refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C k), ?_, ?_⟩
      · apply Polynomial.monic_X_pow_sub
        have hdeg : (Polynomial.X + Polynomial.C k : Polynomial ℤ).degree ≤ 1 := by compute_degree!
        exact lt_of_le_of_lt hdeg (by norm_num)
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_X_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast]
        calc ((1 + θ) / 2) ^ 2 - ((1 + θ) / 2 + (k : K))
            = (θ ^ 2 - (4 * (k : K) + 1)) / 4 := by ring
          _ = ((m : K) - (m : K)) / 4 := by rw [hθ2, hmkK]
          _ = 0 := by ring
    · rw [if_neg hm4]
      refine ⟨Polynomial.X ^ 2 - Polynomial.C m, Polynomial.monic_X_pow_sub_C m (by norm_num), ?_⟩
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, eq_intCast, hθ2, sub_self]
  let ω' : 𝓞 K := ⟨ω, hω_int⟩
  have hmem : ∀ x : 𝓞 K, ∃ c₀ c₁ : ℤ, x = c₀ • (1 : 𝓞 K) + c₁ • ω' := by
    intro x
    let a : ℚ := BQ.repr (x : K) 0
    let b : ℚ := BQ.repr (x : K) 1
    have hx_eq : (x : K) = (a : K) + (b : K) * θ := by
      have h := (BQ.sum_repr (x : K)).symm
      rw [Fin.sum_univ_two, hBQ0, hBQ1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
      simpa [a, b] using h
    by_cases hb0 : b = 0
    · have hxQ : (x : K) = algebraMap ℚ K a := by rw [hx_eq, hb0]; simp
      have ha_int : IsIntegral ℤ a := by
        rw [← isIntegral_algebraMap_iff (algebraMap ℚ K).injective, ← hxQ]
        exact x.2
      obtain ⟨c₀, hc₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha_int
      refine ⟨c₀, 0, Subtype.ext ?_⟩
      change (x : K) = (algebraMap (𝓞 K) K) (c₀ • (1 : 𝓞 K) + (0 : ℤ) • ω')
      rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul]
      change (x : K) = (c₀ : K) * 1 + ((0 : ℤ) : K) * ω
      have : (c₀ : ℚ) = a := hc₀
      have : ((c₀ : ℤ) : K) = (a : K) := by exact_mod_cast this
      rw [hxQ, eq_ratCast, ← this]
      ring
    · let f : Polynomial ℚ :=
        Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X + Polynomial.C (a ^ 2 - (m : ℚ) * b ^ 2)
      have hf_monic : f.Monic := by dsimp [f]; monicity!
      have hf_deg : f.natDegree = 2 := by dsimp [f]; compute_degree!
      have hf_eval : Polynomial.aeval (x : K) f = 0 := by
        dsimp [f]
        simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          eq_ratCast]
        have hθ2Q : θ ^ 2 = ((m : ℚ) : K) := by simpa using hθ2
        rw [hx_eq]
        linear_combination (b : K) ^ 2 * hθ2Q
      have hx_intQ : IsIntegral ℚ (x : K) := Algebra.IsIntegral.isIntegral (x : K)
      have hmp_dvd : minpoly ℚ (x : K) ∣ f := minpoly.dvd ℚ (x : K) hf_eval
      have hmp_monic : (minpoly ℚ (x : K)).Monic := minpoly.monic hx_intQ
      have hmp_pos : 0 < (minpoly ℚ (x : K)).natDegree := minpoly.natDegree_pos hx_intQ
      have hmp_le : (minpoly ℚ (x : K)).natDegree ≤ 2 :=
        (Polynomial.natDegree_le_of_dvd hmp_dvd hf_monic.ne_zero).trans hf_deg.le
      have hmp_ne1 : (minpoly ℚ (x : K)).natDegree ≠ 1 := by
        intro h1
        have hdeg1 : (minpoly ℚ (x : K)).degree ≤ 1 :=
          Polynomial.natDegree_le_iff_degree_le.mp h1.le
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one hdeg1
        have hlc : (minpoly ℚ (x : K)).coeff 1 = 1 := by
          rw [← h1, ← Polynomial.leadingCoeff, hmp_monic.leadingCoeff]
        let c₀_mp := (minpoly ℚ (x : K)).coeff 0
        have hroot_lin : (x : K) + (c₀_mp : K) = 0 := by
          have h := minpoly.aeval ℚ (x : K)
          conv_lhs at h => rw [hlin, hlc]
          simpa [c₀_mp] using h
        rw [hx_eq] at hroot_lin
        have hzero := hBQ_unique (a + c₀_mp) b (by
          push_cast; linear_combination hroot_lin)
        exact hb0 hzero.2
      have hf_eq : f = minpoly ℚ (x : K) :=
        Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmp_monic hf_monic hmp_dvd (by omega)
      have hmin_map : minpoly ℚ (x : K) = Polynomial.map (algebraMap ℤ ℚ) (minpoly ℤ (x : K)) :=
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ x.2
      let T : ℤ := -(minpoly ℤ (x : K)).coeff 1
      let N : ℤ := (minpoly ℤ (x : K)).coeff 0
      have hT : (T : ℚ) = 2 * a := by
        have hc1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) (hf_eq.trans hmin_map)
        have hfc1 : f.coeff 1 = -(2 * a) := by
          dsimp [f]
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          norm_num
        rw [hfc1, Polynomial.coeff_map] at hc1
        dsimp [T]
        have hc1' : -(2 * a) = ((minpoly ℤ (x : K)).coeff 1 : ℚ) := hc1
        linarith
      have hN : (N : ℚ) = a ^ 2 - (m : ℚ) * b ^ 2 := by
        have hc0 := congrArg (fun p : Polynomial ℚ => p.coeff 0) (hf_eq.trans hmin_map)
        have hfc0 : f.coeff 0 = a ^ 2 - (m : ℚ) * b ^ 2 := by
          dsimp [f]
          simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          norm_num
        rw [hfc0, Polynomial.coeff_map] at hc0
        exact hc0.symm
      let q : ℚ := 2 * b
      have hq_sq : (m : ℚ) * q ^ 2 = ((T ^ 2 - 4 * N : ℤ) : ℚ) := by
        dsimp [q]; push_cast; rw [hT, hN]; ring
      have hq_den : m * q.num ^ 2 = (T ^ 2 - 4 * N) * (q.den : ℤ) ^ 2 := by
        have hmul : (q : ℚ) * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
        have heqQ : ((m * q.num ^ 2 : ℤ) : ℚ) = (((T ^ 2 - 4 * N) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
          calc ((m * q.num ^ 2 : ℤ) : ℚ)
              = (m : ℚ) * (q.num : ℚ) ^ 2 := by push_cast; ring
            _ = (m : ℚ) * (q * (q.den : ℚ)) ^ 2 := by rw [hmul]
            _ = ((m : ℚ) * q ^ 2) * (q.den : ℚ) ^ 2 := by ring
            _ = ((T ^ 2 - 4 * N : ℤ) : ℚ) * (q.den : ℚ) ^ 2 := by rw [hq_sq]
            _ = (((T ^ 2 - 4 * N) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by push_cast; ring
        exact_mod_cast heqQ
      have hdvd_den : q.den ^ 2 ∣ m.natAbs := by
        have hd_int : (q.den : ℤ) ^ 2 ∣ m * q.num ^ 2 := ⟨T ^ 2 - 4 * N, by linarith⟩
        have hd_nat : q.den ^ 2 ∣ m.natAbs * q.num.natAbs ^ 2 := by
          have := Int.natCast_dvd.mp hd_int
          simpa [Int.natAbs_mul, Int.natAbs_pow] using this
        exact (q.reduced.symm.pow 2 2).dvd_of_dvd_mul_right hd_nat
      have hden1 : q.den = 1 := by
        have hm_nat_sq : Squarefree m.natAbs := Int.squarefree_natAbs.mpr hm
        exact Nat.eq_one_of_dvd_one (hm_nat_sq q.den (by simpa [sq] using hdvd_den)).dvd
      let U : ℤ := q.num
      have hU : (U : ℚ) = 2 * b := by
        have := Rat.num_div_den q; rw [hden1] at this; simpa [U, q] using this
      have hrelZ : T ^ 2 - m * U ^ 2 = 4 * N := by
        have heqQ : ((T ^ 2 - m * U ^ 2 : ℤ) : ℚ) = ((4 * N : ℤ) : ℚ) := by
          push_cast; rw [hT, hU, hN]; ring
        exact_mod_cast heqQ
      by_cases hm4 : m % 4 = 1
      · have hpar : T % 2 = U % 2 := by
          rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with hT0 | hT1 <;>
            rcases (by omega : U % 2 = 0 ∨ U % 2 = 1) with hU0 | hU1
          · omega
          · obtain ⟨kT, hkT⟩ : ∃ kT, T = 2 * kT := ⟨T / 2, by omega⟩
            obtain ⟨kU, hkU⟩ : ∃ kU, U = 2 * kU + 1 := ⟨U / 2, by omega⟩
            obtain ⟨km, hkm⟩ : ∃ km, m = 4 * km + 1 := ⟨(m - 1) / 4, by omega⟩
            have : T ^ 2 - m * U ^ 2 = 4 * (kT ^ 2 - (4 * km + 1) * (kU ^ 2 + kU) - km) - 1 := by
              rw [hkT, hkU, hkm]; ring
            omega
          · obtain ⟨kT, hkT⟩ : ∃ kT, T = 2 * kT + 1 := ⟨T / 2, by omega⟩
            obtain ⟨kU, hkU⟩ : ∃ kU, U = 2 * kU := ⟨U / 2, by omega⟩
            have : T ^ 2 - m * U ^ 2 = 4 * (kT ^ 2 + kT - m * kU ^ 2) + 1 := by
              rw [hkT, hkU]; ring
            omega
          · omega
        let c₀ : ℤ := (T - U) / 2
        let c₁ : ℤ := U
        refine ⟨c₀, c₁, Subtype.ext ?_⟩
        change (x : K) = (algebraMap (𝓞 K) K) (c₀ • (1 : 𝓞 K) + c₁ • ω')
        rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul]
        change (x : K) = (c₀ : K) * 1 + (c₁ : K) * ω
        rw [hx_eq]; dsimp [ω]; rw [if_pos hm4]
        have hc₀K : (c₀ : K) = ((T : K) - (U : K)) / 2 := by
          have h2c : 2 * c₀ = T - U := by dsimp [c₀]; omega
          have hQ : 2 * (c₀ : ℚ) = (T : ℚ) - (U : ℚ) := by exact_mod_cast h2c
          exact_mod_cast (by linarith : (c₀ : ℚ) = ((T : ℚ) - (U : ℚ)) / 2)
        have hTK : (T : K) = 2 * (a : K) := by exact_mod_cast hT
        have hUK : (U : K) = 2 * (b : K) := by exact_mod_cast hU
        rw [hc₀K, show (c₁ : K) = (U : K) from rfl, hTK, hUK]
        ring
      · have hm23 : m % 4 = 2 ∨ m % 4 = 3 := by
          have h4ndvd : ¬ ((4 : ℤ) ∣ m) := fun h4 =>
            absurd (hm 2 (dvd_trans (by norm_num) h4)) (by decide)
          omega
        have hU0 : U % 2 = 0 := by
          rcases (by omega : U % 2 = 0 ∨ U % 2 = 1) with h0 | h1
          · exact h0
          · exfalso
            obtain ⟨kU, hkU⟩ : ∃ kU, U = 2 * kU + 1 := ⟨U / 2, by omega⟩
            have hmod4 : T ^ 2 % 4 = m % 4 := by
              have he : T ^ 2 - m = 4 * (N + m * (kU ^ 2 + kU)) := by
                calc T ^ 2 - m = (T ^ 2 - m * U ^ 2) + m * (U ^ 2 - 1) := by ring
                  _ = 4 * N + m * ((2 * kU + 1) ^ 2 - 1) := by rw [hrelZ, hkU]
                  _ = 4 * (N + m * (kU ^ 2 + kU)) := by ring
              omega
            rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with hT0 | hT1
            · obtain ⟨kT, hkT⟩ : ∃ kT, T = 2 * kT := ⟨T / 2, by omega⟩
              have : T ^ 2 = 4 * kT ^ 2 := by rw [hkT]; ring
              omega
            · obtain ⟨kT, hkT⟩ : ∃ kT, T = 2 * kT + 1 := ⟨T / 2, by omega⟩
              have : T ^ 2 = 4 * (kT ^ 2 + kT) + 1 := by rw [hkT]; ring
              omega
        have hT0 : T % 2 = 0 := by
          obtain ⟨kU, hkU⟩ : ∃ kU, U = 2 * kU := ⟨U / 2, by omega⟩
          have h4T : (4 : ℤ) ∣ T ^ 2 := ⟨N + m * kU ^ 2, by
            calc T ^ 2 = (T ^ 2 - m * U ^ 2) + m * U ^ 2 := by ring
              _ = 4 * N + m * (2 * kU) ^ 2 := by rw [hrelZ, hkU]
              _ = 4 * (N + m * kU ^ 2) := by ring⟩
          rcases (by omega : T % 2 = 0 ∨ T % 2 = 1) with h0 | h1
          · exact h0
          · obtain ⟨kT, hkT⟩ : ∃ kT, T = 2 * kT + 1 := ⟨T / 2, by omega⟩
            have : T ^ 2 = 4 * (kT ^ 2 + kT) + 1 := by rw [hkT]; ring
            omega
        let c₀ : ℤ := T / 2
        let c₁ : ℤ := U / 2
        refine ⟨c₀, c₁, Subtype.ext ?_⟩
        change (x : K) = (algebraMap (𝓞 K) K) (c₀ • (1 : 𝓞 K) + c₁ • ω')
        rw [map_add, map_zsmul, map_zsmul, map_one, zsmul_eq_mul, zsmul_eq_mul]
        change (x : K) = (c₀ : K) * 1 + (c₁ : K) * ω
        rw [hx_eq]; dsimp [ω]; rw [if_neg hm4]
        have hc₀K : (c₀ : K) = (T : K) / 2 := by
          have h2c : 2 * c₀ = T := by dsimp [c₀]; omega
          have hQ : 2 * (c₀ : ℚ) = (T : ℚ) := by exact_mod_cast h2c
          exact_mod_cast (by linarith : (c₀ : ℚ) = (T : ℚ) / 2)
        have hc₁K : (c₁ : K) = (U : K) / 2 := by
          have h2c : 2 * c₁ = U := by dsimp [c₁]; omega
          have hQ : 2 * (c₁ : ℚ) = (U : ℚ) := by exact_mod_cast h2c
          exact_mod_cast (by linarith : (c₁ : ℚ) = (U : ℚ) / 2)
        have hTK : (T : K) = 2 * (a : K) := by exact_mod_cast hT
        have hUK : (U : K) = 2 * (b : K) := by exact_mod_cast hU
        rw [hc₀K, hc₁K, hTK, hUK]
        ring
  let v : Fin 2 → 𝓞 K := ![(1 : 𝓞 K), ω']
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    have hcK : ((c 0 : ℤ) : K) * 1 + ((c 1 : ℤ) : K) * ω = 0 := by
      have h := congrArg (algebraMap (𝓞 K) K) hc
      rw [map_add, map_zsmul, map_zsmul, map_zero, zsmul_eq_mul, zsmul_eq_mul,
        show (algebraMap (𝓞 K) K) (v 0) = 1 from rfl,
        show (algebraMap (𝓞 K) K) (v 1) = ω from rfl] at h
      exact h
    have hzero : c 0 = 0 ∧ c 1 = 0 := by
      by_cases hm4 : m % 4 = 1
      · dsimp [ω] at hcK; rw [if_pos hm4] at hcK
        have hz := hBQ_unique (((c 0 : ℚ) + (c 1 : ℚ) / 2)) ((c 1 : ℚ) / 2) (by
          push_cast; linear_combination hcK)
        have hc1 : c 1 = 0 := by exact_mod_cast (by linarith : (c 1 : ℚ) = 0)
        have hc0 : c 0 = 0 := by exact_mod_cast (by linarith [hz.1, hz.2] : (c 0 : ℚ) = 0)
        exact ⟨hc0, hc1⟩
      · dsimp [ω] at hcK; rw [if_neg hm4] at hcK
        have hz := hBQ_unique (c 0 : ℚ) (c 1 : ℚ) (by simpa using hcK)
        exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2⟩
    intro i; fin_cases i <;> [exact hzero.1; exact hzero.2]
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    intro x _; rcases hmem x with ⟨c₀, c₁, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : Module.Basis (Fin 2) ℤ (𝓞 K) := Module.Basis.mk hli hsp
  refine ⟨b, ?_, ?_⟩
  · have hb0 : b 0 = 1 := Module.Basis.mk_apply hli hsp 0; simp [hb0]
  · have hb1 : b 1 = ω' := Module.Basis.mk_apply hli hsp 1; simp [hb1, ω', ω, θ, K, P]

theorem solution (d : ℤ)
    (hd : IsFundamentalDiscriminant d) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      Module.finrank ℚ K = 2 ∧ discr K = d ∧
      (0 < d → nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0) ∧
      (d < 0 → nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1) := by
  have hex : ∃ m : ℤ, Squarefree m ∧ m ≠ 0 ∧ m ≠ 1 ∧
      (if m % 4 = 1 then m else 4 * m) = d ∧
      (0 < d → 0 < m) ∧ (d < 0 → m < 0) := by
    rcases hd with ⟨hd1, h41 | ⟨m0, rfl, hm0, hm0sq⟩⟩
    · refine ⟨d, h41.2, ?_, hd1, if_pos h41.1, fun h => h, fun h => h⟩
      rintro rfl
      norm_num at h41
    · have hm0_ne : m0 ≠ 0 := by rintro rfl; omega
      have hm0_ne1 : m0 ≠ 1 := by rintro rfl; omega
      have hm0_not41 : m0 % 4 ≠ 1 := by omega
      exact ⟨m0, hm0sq, hm0_ne, hm0_ne1, by rw [if_neg hm0_not41], fun h => by omega, fun h => by omega⟩
  obtain ⟨m, hm, hm0, hm1, hmd, hm_pos, hm_neg⟩ := hex
  let P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (m : ℚ)
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_monic : P.Monic := by dsimp [P]; monicity!
  have hirr : Irreducible P := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hdeg : P.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro f g hfg
      by_contra hneither
      rw [not_or] at hneither
      have hf_ne : f ≠ 0 := fun h0 => by rw [h0, zero_mul] at hfg; exact hP_monic.ne_zero hfg
      have hg_ne : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfg; exact hP_monic.ne_zero hfg
      have hdeg_pos : ∀ h : Polynomial ℚ, h ≠ 0 → ¬ IsUnit h → 0 < h.natDegree := by
        intro h hne hnu
        by_contra h0
        have hn0 : h.natDegree = 0 := by omega
        have heqC := Polynomial.eq_C_of_natDegree_eq_zero hn0
        have hc0 : h.coeff 0 ≠ 0 := fun hc => hne (by rw [heqC, hc, map_zero])
        exact hnu (by rw [heqC]; exact Polynomial.isUnit_C.mpr hc0.isUnit)
      have hf_pos := hdeg_pos f hf_ne hneither.1
      have hg_pos := hdeg_pos g hg_ne hneither.2
      have hdeg_sum : f.natDegree + g.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hf_ne hg_ne, ← hfg, hP_deg]
      have hf1 : f.natDegree = 1 := by omega
      have hf_deg1 : f.degree ≤ 1 := Polynomial.natDegree_le_iff_degree_le.mp hf1.le
      have hflin := Polynomial.eq_X_add_C_of_degree_le_one hf_deg1
      have hfc1 : f.coeff 1 ≠ 0 := by
        rw [← hf1, Polynomial.coeff_natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      let q : ℚ := -(f.coeff 0) / f.coeff 1
      have hfq : f.eval q = 0 := by
        conv_lhs => rw [hflin]
        simp [q, mul_div_cancel₀ _ hfc1]
      have hPq : P.eval q = 0 := by
        rw [hfg, Polynomial.eval_mul, hfq, zero_mul]
      have hqm : q ^ 2 = (m : ℚ) := by
        dsimp [P] at hPq
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hPq
        exact sub_eq_zero.mp hPq
      have hq_den : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by
        have hmul : (q : ℚ) * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
        have heqQ : ((q.num ^ 2 : ℤ) : ℚ) = ((m * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
          push_cast
          calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [hmul]
            _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
            _ = (m : ℚ) * (q.den : ℚ) ^ 2 := by rw [hqm]
        exact_mod_cast heqQ
      exact hm1 (by
        have hd_int : (q.den : ℤ) ^ 2 ∣ q.num ^ 2 := ⟨m, by rw [hq_den]; ring⟩
        have hd_nat : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
          have := Int.natCast_dvd.mp hd_int
          simpa [Int.natAbs_pow] using this
        have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := q.reduced.symm.pow 2 2
        have hden1 : q.den = 1 := by
          have h1 : q.den ^ 2 ∣ 1 := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa using hd_nat)
          have hsq1 : q.den ^ 2 = 1 := Nat.dvd_one.mp h1
          exact Nat.eq_one_of_dvd_one ⟨q.den, by linarith [show q.den * q.den = 1 by simpa [sq] using hsq1]⟩
        rw [hden1, Nat.cast_one, one_pow, mul_one] at hq_den
        have hq1 : q.num ^ 2 = 1 := by
          have hunit : IsUnit q.num := hm q.num ⟨1, by rw [mul_one, ← sq, hq_den]⟩
          rcases Int.isUnit_iff.mp hunit with h | h <;> rw [h] <;> norm_num
        exact hq_den.symm.trans hq1)
  have : Fact (Irreducible P) := ⟨hirr⟩
  let K : Type := AdjoinRoot P
  let θ : K := AdjoinRoot.root P
  have hθ2 : θ ^ 2 = (m : K) := by
    have hev := AdjoinRoot.eval₂_root P
    dsimp [P] at hev
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
    have hm_of : (AdjoinRoot.of P) (m : ℚ) = (m : K) := by simp [K]
    rw [hm_of] at hev
    exact sub_eq_zero.mp hev
  have hfin : Module.finrank ℚ K = 2 := by
    let pb := AdjoinRoot.powerBasis hirr.ne_zero
    rw [pb.finrank]
    dsimp [pb]
    rw [AdjoinRoot.powerBasis_dim hirr.ne_zero]
    exact hP_deg
  have hdiscr : discr K = d := by
    obtain ⟨b, hb0, hb1⟩ := quadratic_integral_basis_aux m hm hm0 hm1
    rw [quadratic_discr_of_integral_basis_aux m b hb0 hb1, hmd]
  have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard := NumberField.InfinitePlace.card_real_embeddings K
  have hpos_places : 0 < d → nrRealPlaces K = 2 ∧ nrComplexPlaces K = 0 := by
    classical
    intro hd_pos
    have hm_gt : 0 < m := hm_pos hd_pos
    have hmR : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm_gt
    let s : ℂ := ((Real.sqrt (m : ℝ) : ℝ) : ℂ)
    have hs_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
    have hs2 : s ^ 2 = (m : ℂ) := by
      dsimp [s]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hmR.le]
      norm_cast
    have hev1 : Polynomial.eval₂ (Rat.castHom ℂ) s P = 0 := by
      dsimp [P]; rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp [hs2]
    have hev2 : Polynomial.eval₂ (Rat.castHom ℂ) (-s) P = 0 := by
      dsimp [P]; rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp [hs2]
    let φ₁ : K →+* ℂ := AdjoinRoot.lift (Rat.castHom ℂ) s hev1
    let φ₂ : K →+* ℂ := AdjoinRoot.lift (Rat.castHom ℂ) (-s) hev2
    have hpb_dim : (AdjoinRoot.powerBasis hirr.ne_zero).dim = 2 :=
      (AdjoinRoot.powerBasis_dim hirr.ne_zero).trans hP_deg
    let BQ : Module.Basis (Fin 2) ℚ K := (AdjoinRoot.powerBasis hirr.ne_zero).basis.reindex (finCongr hpb_dim)
    have hBQ0 : BQ 0 = 1 := by
      dsimp [BQ]; rw [Module.Basis.coe_reindex]; simp
    have hBQ1 : BQ 1 = θ := by
      dsimp [BQ]; rw [Module.Basis.coe_reindex]
      simp [AdjoinRoot.powerBasis_gen, θ]
    have hreal_aux : ∀ φ : K →+* ℂ, starRingEnd ℂ (φ θ) = φ θ →
        NumberField.ComplexEmbedding.IsReal φ := by
      intro φ hφθ
      rw [NumberField.ComplexEmbedding.isReal_iff]
      apply RingHom.ext
      intro x
      have hx := (BQ.sum_repr x).symm
      rw [Fin.sum_univ_two, hBQ0, hBQ1, Algebra.smul_def, Algebra.smul_def, mul_one] at hx
      change starRingEnd ℂ (φ x) = φ x
      have hqC : ∀ q : ℚ, starRingEnd ℂ (φ (algebraMap ℚ K q)) = φ (algebraMap ℚ K q) := by
        intro q
        change starRingEnd ℂ (φ (q : K)) = φ (q : K)
        rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.conj_ofReal]
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      simp only [map_add, map_mul, hqC, hφθ]
    have hφ1_real : NumberField.ComplexEmbedding.IsReal φ₁ := by
      apply hreal_aux
      have hθ1 : φ₁ θ = s := AdjoinRoot.lift_root hev1
      rw [hθ1]
      dsimp [s]
      exact Complex.conj_ofReal _
    have hφ2_real : NumberField.ComplexEmbedding.IsReal φ₂ := by
      apply hreal_aux
      have hθ2' : φ₂ θ = -s := AdjoinRoot.lift_root hev2
      rw [hθ2']
      dsimp [s]
      rw [map_neg, Complex.conj_ofReal]
    have hφ_ne : (⟨φ₁, hφ1_real⟩ : { φ // NumberField.ComplexEmbedding.IsReal φ }) ≠
        ⟨φ₂, hφ2_real⟩ := by
      intro heq
      have hval := congrArg (fun p : { φ // NumberField.ComplexEmbedding.IsReal φ } => p.1 θ) heq
      rw [AdjoinRoot.lift_root hev1, AdjoinRoot.lift_root hev2] at hval
      have hs0 : s = 0 := by
        have : 2 * s = 0 := by linear_combination hval
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      dsimp [s] at hs0
      have : Real.sqrt (m : ℝ) = 0 := Complex.ofReal_eq_zero.mp hs0
      linarith
    have h1lt : 1 < nrRealPlaces K := by
      have hc : Nat.card { φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ } = nrRealPlaces K := by
        rw [Nat.card_eq_fintype_card]; exact hcard
      rw [← hc, Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card_iff.mpr ⟨⟨φ₁, hφ1_real⟩, ⟨φ₂, hφ2_real⟩, hφ_ne⟩
    have hr_le : nrRealPlaces K ≤ 2 := by rw [← hfin]; linarith
    have hr2 : nrRealPlaces K = 2 := by omega
    have hc0 : nrComplexPlaces K = 0 := by rw [hr2, hfin] at hsum; omega
    exact ⟨hr2, hc0⟩
  have hneg_places : d < 0 → nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
    classical
    intro hd_neg
    have hm_lt : m < 0 := hm_neg hd_neg
    have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm_lt
    have hempty : IsEmpty { φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ } := by
      refine ⟨fun ⟨φ, hreal⟩ => ?_⟩
      have hconj : starRingEnd ℂ (φ θ) = φ θ := by
        have := NumberField.ComplexEmbedding.isReal_iff.mp hreal
        exact RingHom.congr_fun this θ
      have him : (φ θ).im = 0 := Complex.conj_eq_iff_im.mp hconj
      have hre : ((φ θ).re : ℂ) = φ θ := by
        apply Complex.ext <;> simp [him]
      have hsq : (((φ θ).re ^ 2 : ℝ) : ℂ) = (m : ℂ) := by
        calc (((φ θ).re ^ 2 : ℝ) : ℂ) = (((φ θ).re : ℂ)) ^ 2 := by push_cast; rfl
          _ = (φ θ) ^ 2 := by rw [hre]
          _ = φ (θ ^ 2) := (map_pow φ θ 2).symm
          _ = φ ((m : ℤ) : K) := by rw [hθ2]
          _ = (m : ℂ) := map_intCast φ m
      have hre_sq : (φ θ).re ^ 2 = (m : ℝ) := by exact_mod_cast hsq
      linarith [sq_nonneg (φ θ).re]
    have hr0 : nrRealPlaces K = 0 := by
      have hc : Nat.card { φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ } = nrRealPlaces K := by
        rw [Nat.card_eq_fintype_card]; exact hcard
      rw [← hc]
      exact Nat.card_of_isEmpty
    have hc1 : nrComplexPlaces K = 1 := by rw [hr0, hfin] at hsum; omega
    exact ⟨hr0, hc1⟩
  exact ⟨K, inferInstance, inferInstance, hfin, hdiscr, hpos_places, hneg_places⟩
