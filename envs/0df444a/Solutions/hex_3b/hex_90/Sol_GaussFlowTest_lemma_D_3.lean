-- Prove2me | solution 1 for GaussFlowTest.lemma_D_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:09:21.078958+00:00
-- url     : https://prove2.me/submissions/099ab9c0-1980-4ce1-adfe-58813e3bb66d

import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

open GaussFlowTest
open GaussTesting Asymptotics

private lemma hasSum_sq_norm {ι : Type*} (f : Ell2 ι) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  have h2 : ((2 : ENNReal)).toReal = (2 : ℕ) := by norm_num
  rw [h2] at h
  simp only [Real.rpow_natCast] at h
  exact h

private lemma summable_norm_inner {ι : Type*} (f g : Ell2 ι) :
    Summable (fun i => ‖inner ℂ (f i) (g i)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    (((hasSum_sq_norm f).summable.add (hasSum_sq_norm g).summable))
  have h1 : ‖inner ℂ (f i) (g i)‖ ≤ ‖f i‖ * ‖g i‖ := norm_inner_le_norm _ _
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖), norm_nonneg (f i), norm_nonneg (g i)]

private lemma hasSum_inner {ι : Type*} (f g : Ell2 ι) :
    HasSum (fun i => inner ℂ (f i) (g i)) (inner ℂ f g) := by
  rw [lp.inner_eq_tsum]
  exact (lp.summable_inner f g).hasSum

private lemma hasSum_prod_inner {ι : Type*} : ∀ (k : ℕ) (ψs φs : Fin k → Ell2 ι),
    HasSum (fun x : Fin k → ι => ∏ j, inner ℂ (ψs j (x j)) (φs j (x j))) (∏ j, inner ℂ (ψs j) (φs j)) ∧
    Summable (fun x : Fin k → ι => ‖∏ j, inner ℂ (ψs j (x j)) (φs j (x j))‖)
  | 0, ψs, φs => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → ι => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → ι => (1 : ℝ))).summable⟩
  | k + 1, ψs, φs => by
    obtain ⟨h2, n2⟩ := hasSum_prod_inner k (fun j => ψs j.succ) (fun j => φs j.succ)
    have h1 := hasSum_inner (ψs 0) (φs 0)
    have n1 := summable_norm_inner (ψs 0) (φs 0)
    have hs : Summable (fun p : ι × (Fin k → ι) => inner ℂ (ψs 0 p.1) (φs 0 p.1) *
        ∏ j, inner ℂ (ψs j.succ (p.2 j)) (φs j.succ (p.2 j))) :=
      summable_mul_of_summable_norm (f := fun i => inner ℂ (ψs 0 i) (φs 0 i))
        (g := fun x : Fin k → ι => ∏ j, inner ℂ (ψs j.succ (x j)) (φs j.succ (x j))) n1 n2
    have h3 := HasSum.mul h1 h2 hs
    have n3 : Summable (fun p : ι × (Fin k → ι) => ‖inner ℂ (ψs 0 p.1) (φs 0 p.1)‖ *
        ‖∏ j, inner ℂ (ψs j.succ (p.2 j)) (φs j.succ (p.2 j))‖) :=
      Summable.mul_of_nonneg (f := fun i => ‖inner ℂ (ψs 0 i) (φs 0 i)‖)
        (g := fun x : Fin k → ι => ‖∏ j, inner ℂ (ψs j.succ (x j)) (φs j.succ (x j))‖) n1 n2
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hfun : (fun x : Fin (k + 1) → ι => ∏ j, inner ℂ (ψs j (x j)) (φs j (x j))) ∘
        (Fin.consEquiv (fun _ : Fin (k + 1) => ι)) =
        fun p : ι × (Fin k → ι) => inner ℂ (ψs 0 p.1) (φs 0 p.1) *
          ∏ j, inner ℂ (ψs j.succ (p.2 j)) (φs j.succ (p.2 j)) := by
      funext p
      simp only [Function.comp, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
        Fin.cons_succ]
    have hval : ∏ j : Fin (k + 1), inner ℂ (ψs j) (φs j) =
        inner ℂ (ψs 0) (φs 0) * ∏ j : Fin k, inner ℂ (ψs j.succ) (φs j.succ) :=
      Fin.prod_univ_succ _
    constructor
    · rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).hasSum_iff, hfun, hval]
      exact h3
    · rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).summable_iff]
      have hfun' : (fun x : Fin (k + 1) → ι => ‖∏ j, inner ℂ (ψs j (x j)) (φs j (x j))‖) ∘
          (Fin.consEquiv (fun _ : Fin (k + 1) => ι)) =
          fun p : ι × (Fin k → ι) => ‖inner ℂ (ψs 0 p.1) (φs 0 p.1)‖ *
            ‖∏ j, inner ℂ (ψs j.succ (p.2 j)) (φs j.succ (p.2 j))‖ := by
        funext p
        simp only [Function.comp, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
          Fin.cons_succ, norm_mul]
      rw [hfun']
      exact n3

/-- `⟨⊗ψ_j, ⊗φ_j⟩ = ∏_j ⟨ψ_j, φ_j⟩`. -/
private lemma inner_prodVec {ι : Type*} {k : ℕ} (ψs φs : Fin k → Ell2 ι) :
    inner ℂ (prodVec ψs) (prodVec φs) = ∏ j, inner ℂ (ψs j) (φs j) := by
  rw [lp.inner_eq_tsum]
  have hco : (fun x => inner ℂ ((prodVec ψs) x) ((prodVec φs) x)) =
      fun x : Fin k → ι => ∏ j, inner ℂ (ψs j (x j)) (φs j (x j)) := by
    funext x
    show inner ℂ (∏ j, ψs j (x j)) (∏ j, φs j (x j)) = _
    simp only [RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
  rw [hco]
  exact (hasSum_prod_inner k ψs φs).1.tsum_eq

theorem solution {ι : Type*} (q : ℕ) (hq : 1 ≤ q) (K : ClosedSubmodule ℂ (Ell2 (Fin q → ι)))
    (g η : Ell2 ι) (hg : ‖g‖ = 1) (hη : ‖η‖ = 1) (hgη : inner ℂ g η = 0)
    (hPg : proj K (tpow q g) = tpow q g) (lam : ℝ) (hlam0 : 0 < lam) (hlamq : lam ≤ q)
    (hQ : lam ≤ rejNorm K (dTensor q g η)) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    hql q lam (d ^ 2) ≤
      rejProb K (((Real.sqrt (1 - d ^ 2) : ℝ) : ℂ) • g + ((d : ℝ) : ℂ) • η) := by
  classical
  set s : ℝ := Real.sqrt (1 - d ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - d ^ 2 := Real.sq_sqrt (by nlinarith)
  set ψ : Ell2 ι := (s : ℂ) • g + (d : ℂ) • η with hψ
  have hgg : inner ℂ g g = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; simp
  have hηη : inner ℂ η η = 1 := by rw [inner_self_eq_norm_sq_to_K, hη]; simp
  have hηg : inner ℂ η g = 0 := by rw [← inner_conj_symm, hgη]; simp
  have hgψ : inner ℂ g ψ = s := by
    rw [hψ, inner_add_right, inner_smul_right, inner_smul_right, hgg, hgη]; simp
  have hηψ : inner ℂ η ψ = d := by
    rw [hψ, inner_add_right, inner_smul_right, inner_smul_right, hηg, hηη]; simp
  have hψψ : inner ℂ ψ ψ = 1 := by
    rw [hψ, inner_add_left, inner_smul_left, inner_smul_left, ← hψ, hgψ, hηψ]
    simp only [Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [show s * s + d * d = 1 by nlinarith]
    simp
  -- tensor vectors
  set G := tpow q g with hG
  set Ψ := tpow q ψ with hΨ
  set ηv : Fin q → Ell2 (Fin q → ι) := fun a => prodVec (Function.update (fun _ : Fin q => g) a η)
    with hηv
  set D := dTensor q g η with hD
  have hDsum : D = ∑ a, ηv a := rfl
  have hGeq : G = prodVec (fun _ : Fin q => g) := rfl
  have hΨeq : Ψ = prodVec (fun _ : Fin q => ψ) := rfl
  have iGG : inner ℂ G G = 1 := by
    rw [hGeq, inner_prodVec]; simp only [hgg, Finset.prod_const_one]
  have iGΨ : inner ℂ G Ψ = (s : ℂ) ^ q := by
    rw [hGeq, hΨeq, inner_prodVec]
    simp only [hgψ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have iΨΨ : inner ℂ Ψ Ψ = 1 := by
    rw [hΨeq, inner_prodVec]; simp only [hψψ, Finset.prod_const_one]
  have iGη : ∀ a, inner ℂ G (ηv a) = 0 := by
    intro a
    rw [hGeq, inner_prodVec]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [Function.update_self, hgη])
  have iηη : ∀ a b, inner ℂ (ηv a) (ηv b) = if a = b then 1 else 0 := by
    intro a b
    rw [inner_prodVec]
    split_ifs with hab
    · subst hab
      apply Finset.prod_eq_one
      intro j _
      by_cases hj : j = a
      · subst hj; simp only [Function.update_self, hηη]
      · simp only [Function.update_of_ne hj, hgg]
    · apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp only [Function.update_self, Function.update_of_ne hab, hηg]
  have iηΨ : ∀ a, inner ℂ (ηv a) Ψ = (d : ℂ) * (s : ℂ) ^ (q - 1) := by
    intro a
    rw [hΨeq, inner_prodVec, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
      Function.update_self, Finset.prod_congr rfl (fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]), Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, hηψ, hgψ]
  have iGD : inner ℂ G D = 0 := by rw [hDsum, inner_sum]; simp [iGη]
  have iDD : inner ℂ D D = q := by
    rw [hDsum, sum_inner]
    simp only [inner_sum, iηη, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have iDΨ : inner ℂ D Ψ = (q : ℂ) * ((d : ℂ) * (s : ℂ) ^ (q - 1)) := by
    rw [hDsum, sum_inner]
    simp only [iηΨ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have iDG : inner ℂ D G = 0 := by rw [← inner_conj_symm, iGD]; simp
  have iΨG : inner ℂ Ψ G = (s : ℂ) ^ q := by
    rw [← inner_conj_symm, iGΨ]; simp
  have iΨD : inner ℂ Ψ D = (q : ℂ) * ((d : ℂ) * (s : ℂ) ^ (q - 1)) := by
    rw [← inner_conj_symm, iDΨ]; simp
  -- the remainder
  set a : ℝ := s ^ (q - 1) * d with ha
  set W := Ψ - ((s ^ q : ℝ) : ℂ) • G - ((a : ℝ) : ℂ) • D with hW
  have iGW : inner ℂ G W = 0 := by
    rw [hW, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, iGΨ, iGG, iGD]
    push_cast; ring
  have iDW : inner ℂ D W = 0 := by
    rw [hW, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, iDΨ, iDG, iDD, ha]
    push_cast; ring
  have iWW : inner ℂ W W = ((1 - s ^ (2 * q) - q * d ^ 2 * s ^ (2 * (q - 1)) : ℝ) : ℂ) := by
    have h1 : inner ℂ W W = inner ℂ Ψ W := by
      calc inner ℂ W W = inner ℂ (Ψ - ((s ^ q : ℝ) : ℂ) • G - ((a : ℝ) : ℂ) • D) W := rfl
        _ = inner ℂ Ψ W := by
          rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, iGW, iDW,
            mul_zero, mul_zero, sub_zero, sub_zero]
    rw [h1, hW, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, iΨΨ, iΨG, iΨD,
      ha]
    push_cast
    ring_nf
  have hnormW : ‖W‖ ^ 2 = wNormSq q (d ^ 2) := by
    have h1 : ‖W‖ ^ 2 = 1 - s ^ (2 * q) - q * d ^ 2 * s ^ (2 * (q - 1)) := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), iWW]
      exact Complex.ofReal_re _
    rw [h1, wNormSq, ← hs2, ← pow_mul, ← pow_mul]
  -- decomposition and the rejected part
  have hdecomp : Ψ = ((s ^ q : ℝ) : ℂ) • G + ((a : ℝ) : ℂ) • D + W := by rw [hW]; abel
  have hQΨ : Ψ - proj K Ψ = ((a : ℝ) : ℂ) • (D - proj K D) + (W - proj K W) := by
    have h1 : proj K Ψ = ((s ^ q : ℝ) : ℂ) • G + ((a : ℝ) : ℂ) • proj K D + proj K W := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add, map_smul, map_smul, hPg]
    rw [h1, smul_sub]
    conv_lhs => rw [hdecomp]
    abel
  have hsymP : ∀ x y, inner ℂ (proj K x) y = inner ℂ x (proj K y) := fun x y =>
    Submodule.inner_starProjection_left_eq_right _ x y
  have hQorth : ∀ x y, inner ℂ (x - proj K x) (proj K y) = 0 := fun x y =>
    Submodule.starProjection_inner_eq_zero x _ (Submodule.starProjection_apply_mem _ _)
  have hrej : rejProb K ψ = ‖Ψ - proj K Ψ‖ ^ 2 := by
    unfold rejProb
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have : inner ℂ (Ψ - proj K Ψ) (Ψ - proj K Ψ) = 1 - inner ℂ Ψ (proj K Ψ) := by
      rw [inner_sub_right, hQorth, sub_zero, inner_sub_left, iΨΨ, hsymP]
    rw [this]
    simp
    rfl
  -- the unit vector along (I-P)D
  set r := ‖D - proj K D‖ ^ 2 with hr
  have hr_lam : lam ≤ r := hQ
  have hr_pos : 0 < r := lt_of_lt_of_le hlam0 hr_lam
  have hsqr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr_pos
  have hnQD : ‖D - proj K D‖ = Real.sqrt r := by
    rw [hr, Real.sqrt_sq (norm_nonneg _)]
  set u := ((1 / Real.sqrt r : ℝ) : ℂ) • (D - proj K D) with hu
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnQD]
    field_simp
  have iQDQD : inner ℂ (D - proj K D) (D - proj K D) = (r : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hr]; push_cast; rfl
  have iuQD : inner ℂ u (D - proj K D) = (Real.sqrt r : ℂ) := by
    rw [hu, inner_smul_left, iQDQD, Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    rw [hr, ← hnQD, hnQD]
    field_simp
  have iuQW : inner ℂ u (W - proj K W) = inner ℂ u W := by
    rw [hu, inner_smul_left, inner_smul_left, inner_sub_right, hQorth, sub_zero]
  have iuD : inner ℂ u D = (Real.sqrt r : ℂ) := by
    have h1 : inner ℂ (D - proj K D) D = inner ℂ (D - proj K D) (D - proj K D) := by
      rw [inner_sub_right (D - proj K D) D (proj K D), hQorth, sub_zero]
    rw [hu, inner_smul_left, h1, ← inner_smul_left]
    rw [← hu]
    exact iuQD
  have iDu : inner ℂ D u = (Real.sqrt r : ℂ) := by
    rw [← inner_conj_symm, iuD, Complex.conj_ofReal]
  have iuu : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hnu]; simp
  clear_value u
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  set c : ℝ := Real.sqrt r / q with hc
  have hWc : inner ℂ u W = inner ℂ (u - (c : ℂ) • D) W := by
    rw [inner_sub_left, inner_smul_left D W (c : ℂ), iDW, mul_zero, sub_zero]
  have hnorm_ucD : ‖u - (c : ℂ) • D‖ ^ 2 = 1 - r / q := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    have : inner ℂ (u - (c : ℂ) • D) (u - (c : ℂ) • D) =
        ((1 - 2 * c * Real.sqrt r + c ^ 2 * q : ℝ) : ℂ) := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, iuu, iuD, iDu,
        iDD, Complex.conj_ofReal]
      push_cast
      ring
    rw [this]
    show (1 - 2 * c * Real.sqrt r + c ^ 2 * q) = 1 - r / q
    rw [hc]
    field_simp
    rw [Real.sq_sqrt hr_pos.le]
    ring
  have hr_le_q : r / q ≤ 1 := by
    have := sq_nonneg ‖u - (c : ℂ) • D‖
    rw [hnorm_ucD] at this
    linarith
  have hbound : -(Real.sqrt (1 - r / q) * ‖W‖) ≤ (inner ℂ u W).re := by
    rw [hWc]
    have h1 : ‖u - (c : ℂ) • D‖ = Real.sqrt (1 - r / q) := by
      rw [← hnorm_ucD, Real.sqrt_sq (norm_nonneg _)]
    have h2 := norm_inner_le_norm (𝕜 := ℂ) (u - (c : ℂ) • D) W
    rw [h1] at h2
    have h3 := Complex.abs_re_le_norm (inner ℂ (u - (c : ℂ) • D) W)
    have h4 := neg_abs_le (inner ℂ (u - (c : ℂ) • D) W).re
    linarith
  have hmain : a * Real.sqrt r - Real.sqrt (1 - r / q) * ‖W‖ ≤ ‖Ψ - proj K Ψ‖ := by
    have h1 : (inner ℂ u (Ψ - proj K Ψ)).re ≤ ‖Ψ - proj K Ψ‖ := by
      calc (inner ℂ u (Ψ - proj K Ψ)).re ≤ ‖inner ℂ u (Ψ - proj K Ψ)‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖Ψ - proj K Ψ‖ := norm_inner_le_norm _ _
        _ = ‖Ψ - proj K Ψ‖ := by rw [hnu, one_mul]
    have h2 : (inner ℂ u (Ψ - proj K Ψ)).re = a * Real.sqrt r + (inner ℂ u W).re := by
      rw [hQΨ, inner_add_right, inner_smul_right, iuQD, iuQW, Complex.add_re, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    linarith
  -- comparison with λ
  have ha0 : 0 ≤ a := mul_nonneg (pow_nonneg hs0 _) hd0
  have hmono : a * Real.sqrt lam - Real.sqrt (1 - lam / q) * ‖W‖ ≤
      a * Real.sqrt r - Real.sqrt (1 - r / q) * ‖W‖ := by
    have h1 : Real.sqrt lam ≤ Real.sqrt r := Real.sqrt_le_sqrt hr_lam
    have h2 : Real.sqrt (1 - r / q) ≤ Real.sqrt (1 - lam / q) := by
      apply Real.sqrt_le_sqrt
      have : lam / q ≤ r / q := div_le_div_of_nonneg_right hr_lam hqpos.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 ha0
    have h4 := mul_le_mul_of_nonneg_right h2 (norm_nonneg W)
    linarith
  -- conclusion
  have hW_eq : Real.sqrt (wNormSq q (d ^ 2)) = ‖W‖ := by
    rw [← hnormW, Real.sqrt_sq (norm_nonneg _)]
  have hA : Real.sqrt lam * Real.sqrt (d ^ 2) * Real.sqrt (1 - d ^ 2) ^ (q - 1) -
      Real.sqrt (1 - lam / q) * Real.sqrt (wNormSq q (d ^ 2)) =
      a * Real.sqrt lam - Real.sqrt (1 - lam / q) * ‖W‖ := by
    rw [hW_eq, Real.sqrt_sq hd0, ← hs, ha]
    ring
  unfold hql
  rw [hA, hrej]
  have hmax : max (a * Real.sqrt lam - Real.sqrt (1 - lam / q) * ‖W‖) 0 ≤ ‖Ψ - proj K Ψ‖ :=
    max_le (hmono.trans hmain) (norm_nonneg _)
  exact pow_le_pow_left₀ (le_max_right _ _) hmax 2
