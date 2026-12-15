-- Prove2me | solution 1 for HolevoCQ.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:37:36.920109+00:00
-- url     : https://prove2.me/submissions/0c8c6dee-8fca-4801-aa1a-bb0418444a07

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_ee.hex_7f.Def_HolevoCQ_tensorPowMat
import Definitions.hex_9b.hex_50.Def_HolevoCQ_avgState
import Definitions.hex_ef.hex_af.Def_HolevoCQ_typProj

open QAlgorithms HolevoCQ
open scoped Matrix ComplexOrder

private lemma cfc_isHermitian_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    cfc f ρ = (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (f (hρ.eigenvalues i) : ℂ)) *
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [hρ.cfc_eq f]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]

private lemma cfc_conj_diagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hUU : U * Uᴴ = 1) (hUhU : Uᴴ * U = 1)
    (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  set M : Matrix ι ι ℂ := U * D * Uᴴ
  have hDh : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  have hM : M.IsHermitian := by
    show Mᴴ = M
    simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDh,
      Matrix.mul_assoc]
  rw [cfc_isHermitian_eq hM f]
  set V : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  have hVV : V * Vᴴ = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hVhV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hMspec : V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ = U * D * Uᴴ := by
    have hs : M = V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
        hM.spectral_theorem
    exact hs.symm
  set Q : Matrix ι ι ℂ := Vᴴ * U
  have hcomm : Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Q = Q * D := by
    calc Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Q
        = (Vᴴ * V) * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * (Vᴴ * U) := by
            rw [hVhV, Matrix.one_mul]
      _ = Vᴴ * (V * Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) * Vᴴ) * U := by
            simp only [Matrix.mul_assoc]
      _ = Vᴴ * (U * D * Uᴴ) * U := by rw [hMspec]
      _ = (Vᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Q * D := by rw [hUhU, Matrix.mul_one]
  have hcomm_f : Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Q =
      Q * Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
    ext a b
    have hab := congrArg (fun X : Matrix ι ι ℂ => X a b) hcomm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, D] at hab ⊢
    by_cases hq : Q a b = 0
    · simp [hq]
    · have heqC : (hM.eigenvalues a : ℂ) = (d b : ℂ) := by
        have hmul : (hM.eigenvalues a : ℂ) * Q a b = (d b : ℂ) * Q a b := by
          rw [hab, mul_comm]
        exact mul_right_cancel₀ hq hmul
      have heqR : hM.eigenvalues a = d b := by exact_mod_cast heqC
      rw [heqR, mul_comm]
  calc V * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Vᴴ
      = V * Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * (Vᴴ * (U * Uᴴ)) := by
          rw [hUU, Matrix.mul_one]
    _ = V * (Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) * Q) * Uᴴ := by
          simp only [Q, Matrix.mul_assoc]
    _ = V * (Q * Matrix.diagonal (fun i => (f (d i) : ℂ))) * Uᴴ := by rw [hcomm_f]
    _ = (V * Vᴴ) * U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
          simp only [Q, Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
          rw [hVV, Matrix.one_mul]

private lemma tensorPowMat_mul {D : Type} [Fintype D] (M N : Matrix D D ℂ) (n : ℕ) :
    tensorPowMat M n * tensorPowMat N n = tensorPowMat (M * N) n := by
  ext a b
  simp only [Matrix.mul_apply, tensorPowMat, Matrix.of_apply]
  trans ∑ c : Fin n → D, ∏ l : Fin n, (M (a l) (c l) * N (c l) (b l))
  · refine Finset.sum_congr rfl fun c _ => by rw [← Finset.prod_mul_distrib]
  · exact (Fintype.prod_sum (fun l x => M (a l) x * N x (b l))).symm

private lemma tensorPowMat_conjTranspose {D : Type} (M : Matrix D D ℂ) (n : ℕ) :
    (tensorPowMat M n)ᴴ = tensorPowMat Mᴴ n := by
  ext a b
  simp [tensorPowMat, Matrix.conjTranspose_apply]

private lemma tensorPowMat_one {D : Type} [DecidableEq D] (n : ℕ) :
    tensorPowMat (1 : Matrix D D ℂ) n = 1 := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [tensorPowMat]
  · have hne : ∃ l : Fin n, a l ≠ b l := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨l, hl⟩ := hne
    simp only [tensorPowMat, Matrix.of_apply, Matrix.one_apply, hab, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

private lemma tensorPowMat_diagonal {D : Type} [DecidableEq D] (d : D → ℂ) (n : ℕ) :
    tensorPowMat (Matrix.diagonal d) n = Matrix.diagonal (fun J : Fin n → D => ∏ l, d (J l)) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [tensorPowMat]
  · have hne : ∃ l : Fin n, a l ≠ b l := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨l, hl⟩ := hne
    simp only [tensorPowMat, Matrix.of_apply, Matrix.diagonal_apply, hab, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

private lemma posSemidef_avgState {A D : Type} [Fintype A] [Fintype D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef)
    (π : A → ℝ) (hπ : ∀ i, 0 ≤ π i) :
    (avgState S π).PosSemidef := by
  classical
  unfold avgState
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have h0 : (0 : ℂ) ≤ ((π a : ℝ) : ℂ) := by exact_mod_cast hπ a
    exact ((hS a).smul h0).add ih

private lemma marginal_one {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (n : ℕ) (l : Fin n) (h : Ω → ℝ) :
    ∑ w : Fin n → Ω, (∏ k, p (w k)) * h (w l) = ∑ ω, p ω * h ω := by
  trans ∑ w : Fin n → Ω, ∏ k : Fin n, (if k = l then p (w k) * h (w k) else p (w k))
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_ite, Finset.filter_eq' _ l, if_pos (Finset.mem_univ l), Finset.prod_singleton]
    have hrest : ∏ k ∈ Finset.univ.filter (· ≠ l), p (w k) =
        ∏ k ∈ Finset.univ.erase l, p (w k) := by
      congr 1; ext k; simp [Finset.mem_erase]
    rw [hrest]
    have hprod := Finset.mul_prod_erase Finset.univ (fun k => p (w k)) (Finset.mem_univ l)
    rw [← hprod]
    ring
  · rw [(Fintype.prod_sum (fun (k : Fin n) (ω : Ω) =>
      if k = l then p ω * h ω else p ω)).symm]
    have hite : ∀ k : Fin n,
        (∑ ω : Ω, if k = l then p ω * h ω else p ω) =
          if k = l then ∑ ω : Ω, p ω * h ω else 1 := fun k => by
      by_cases hkl : k = l <;> simp [hkl, hp1]
    simp_rw [hite]
    simp

private lemma marginal_two {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp1 : ∑ ω, p ω = 1) (n : ℕ) (l m : Fin n) (hlm : l ≠ m) (h₁ h₂ : Ω → ℝ) :
    ∑ w : Fin n → Ω, (∏ k, p (w k)) * (h₁ (w l) * h₂ (w m)) =
      (∑ ω, p ω * h₁ ω) * (∑ ω, p ω * h₂ ω) := by
  let F : Fin n → Ω → ℝ := fun k ω =>
    if k = l then p ω * h₁ ω else if k = m then p ω * h₂ ω else p ω
  trans ∑ w : Fin n → Ω, ∏ k : Fin n, F k (w k)
  · refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : ∏ k : Fin n, F k (w k) =
        F l (w l) * ∏ k ∈ Finset.univ.erase l, F k (w k) :=
      (Finset.mul_prod_erase Finset.univ (fun k => F k (w k)) (Finset.mem_univ l)).symm
    have hm_mem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_univ m⟩
    have h2 : ∏ k ∈ Finset.univ.erase l, F k (w k) =
        F m (w m) * ∏ k ∈ (Finset.univ.erase l).erase m, F k (w k) :=
      (Finset.mul_prod_erase (Finset.univ.erase l) (fun k => F k (w k)) hm_mem).symm
    have h3 : ∏ k ∈ (Finset.univ.erase l).erase m, F k (w k) =
        ∏ k ∈ (Finset.univ.erase l).erase m, p (w k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hkl : k ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [F, hkl, hkm]
    have h4 : ∏ k : Fin n, p (w k) =
        p (w l) * (p (w m) * ∏ k ∈ (Finset.univ.erase l).erase m, p (w k)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k => p (w k)) (Finset.mem_univ l)]
      congr 1
      exact (Finset.mul_prod_erase (Finset.univ.erase l) (fun k => p (w k)) hm_mem).symm
    rw [h1, h2, h3, h4]
    simp only [F, ↓reduceIte, hlm.symm]
    ring
  · rw [← Fintype.prod_sum]
    have h1 : ∏ k : Fin n, ∑ ω : Ω, F k ω =
        (∑ ω, F l ω) * ∏ k ∈ Finset.univ.erase l, ∑ ω, F k ω :=
      (Finset.mul_prod_erase Finset.univ (fun k => ∑ ω, F k ω) (Finset.mem_univ l)).symm
    have hm_mem : m ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlm.symm, Finset.mem_univ m⟩
    have h2 : ∏ k ∈ Finset.univ.erase l, ∑ ω, F k ω =
        (∑ ω, F m ω) * ∏ k ∈ (Finset.univ.erase l).erase m, ∑ ω, F k ω :=
      (Finset.mul_prod_erase (Finset.univ.erase l) (fun k => ∑ ω, F k ω) hm_mem).symm
    have h3 : ∏ k ∈ (Finset.univ.erase l).erase m, ∑ ω, F k ω = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      have hkl : k ≠ l := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [F, hkl, hkm, hp1]
    rw [h1, h2, h3, mul_one]
    simp [F, hlm.symm]

private lemma chebyshev_prod {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (f : Ω → ℝ) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    ∑ w : Fin n → Ω, (∏ k, p (w k)) *
      (if δ ≤ |((∑ l, f (w l)) / (n : ℝ)) - (∑ ω, p ω * f ω)| then (1 : ℝ) else 0) ≤
      (∑ ω, p ω * (f ω - ∑ ω', p ω' * f ω') ^ 2) / ((n : ℝ) * δ ^ 2) := by
  set μ : ℝ := ∑ ω, p ω * f ω
  set g : Ω → ℝ := fun ω => f ω - μ
  set V : ℝ := ∑ ω, p ω * g ω ^ 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hg0 : ∑ ω, p ω * g ω = 0 := by
    have : ∑ ω, p ω * (f ω - μ) = (∑ ω, p ω * f ω) - μ * ∑ ω, p ω := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [show (∑ ω, p ω * g ω) = ∑ ω, p ω * (f ω - μ) from rfl, this, hp1, mul_one, sub_self]
  have hvar : ∑ w : Fin n → Ω, (∏ k, p (w k)) * (∑ l, g (w l)) ^ 2 = (n : ℝ) * V := by
    have hsq : ∀ w : Fin n → Ω, (∑ l, g (w l)) ^ 2 =
        ∑ l : Fin n, ∑ m : Fin n, g (w l) * g (w m) := fun w => by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin n,
        ∑ w : Fin n → Ω, ∑ m : Fin n, (∏ k, p (w k)) * (g (w l) * g (w m)) = V := fun l => by
      rw [Finset.sum_comm]
      have hterm : ∀ m : Fin n,
          ∑ w : Fin n → Ω, (∏ k, p (w k)) * (g (w l) * g (w m)) = if m = l then V else 0 := fun m => by
        by_cases hml : m = l
        · subst hml
          simp only [↓reduceIte]
          have hsq' : ∀ ω, g ω * g ω = g ω ^ 2 := fun ω => (sq (g ω)).symm
          simp_rw [hsq']
          exact marginal_one p hp1 n m (fun ω => g ω ^ 2)
        · simp only [hml, ↓reduceIte]
          rw [marginal_two p hp1 n l m (Ne.symm hml) g g, hg0, mul_zero]
      simp_rw [hterm]
      simp
    simp_rw [hinner]
    simp [Finset.sum_const]
  have hmarkov : ((n : ℝ) * δ) ^ 2 *
      ∑ w : Fin n → Ω, (∏ k, p (w k)) *
        (if δ ≤ |((∑ l, f (w l)) / (n : ℝ)) - μ| then (1 : ℝ) else 0) ≤
      ∑ w : Fin n → Ω, (∏ k, p (w k)) * (∑ l, g (w l)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hpw : 0 ≤ ∏ k, p (w k) := Finset.prod_nonneg fun k _ => hp0 (w k)
    have hpt : ((n : ℝ) * δ) ^ 2 *
        (if δ ≤ |((∑ l, f (w l)) / (n : ℝ)) - μ| then (1 : ℝ) else 0) ≤ (∑ l, g (w l)) ^ 2 := by
      split_ifs with hcond
      · rw [mul_one]
        have hdiff : ((∑ l, f (w l)) / (n : ℝ)) - μ = (∑ l, g (w l)) / (n : ℝ) := by
          have hsum_g : ∑ l : Fin n, g (w l) = (∑ l, f (w l)) - (n : ℝ) * μ := by
            simp [g, Finset.sum_sub_distrib, Finset.sum_const]
          rw [hsum_g, sub_div, mul_div_cancel_left₀ μ hn_pos.ne']
        rw [hdiff, abs_div, abs_of_pos hn_pos, le_div_iff₀ hn_pos] at hcond
        have habs : (n : ℝ) * δ ≤ |∑ l, g (w l)| := by linarith
        have hsqle : ((n : ℝ) * δ) ^ 2 ≤ |∑ l, g (w l)| ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hn_pos.le hδ.le) habs 2
        rwa [sq_abs] at hsqle
      · rw [mul_zero]
        exact sq_nonneg _
    calc ((n : ℝ) * δ) ^ 2 * ((∏ k, p (w k)) *
            (if δ ≤ |((∑ l, f (w l)) / (n : ℝ)) - μ| then (1 : ℝ) else 0))
        = (∏ k, p (w k)) * (((n : ℝ) * δ) ^ 2 *
            (if δ ≤ |((∑ l, f (w l)) / (n : ℝ)) - μ| then (1 : ℝ) else 0)) := by ring
      _ ≤ (∏ k, p (w k)) * (∑ l, g (w l)) ^ 2 := mul_le_mul_of_nonneg_left hpt hpw
  rw [hvar] at hmarkov
  have hden : 0 < ((n : ℝ) * δ) ^ 2 := sq_pos_of_pos (mul_pos hn_pos hδ)
  have hdiv : ∑ w : Fin n → Ω, (∏ k, p (w k)) *
      (if δ ≤ |((∑ l, f (w l)) / (n : ℝ)) - μ| then (1 : ℝ) else 0) ≤
      ((n : ℝ) * V) / ((n : ℝ) * δ) ^ 2 := by
    rw [le_div_iff₀ hden]
    linarith
  have hsimp : ((n : ℝ) * V) / ((n : ℝ) * δ) ^ 2 = V / ((n : ℝ) * δ ^ 2) := by
    field_simp [hn_pos.ne', hδ.ne']
  rwa [hsimp] at hdiv

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (π : A → ℝ)
    (hπ : π ∈ stdSimplex ℝ A) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁,
      (tensorPowMat (avgState S π) n * (1 - typProj S π n δ)).trace.re ≤ ε := by
  set ρ : Matrix D D ℂ := avgState S π
  have hρ_psd : ρ.PosSemidef := posSemidef_avgState S (fun i => (hS i).1) π hπ.1
  have hρ_h : ρ.IsHermitian := hρ_psd.isHermitian
  have hρ_tr : ρ.trace = 1 := by
    simp only [ρ, avgState, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have h1 : ∀ i : A, ((π i : ℝ) : ℂ) * (S i).trace = ((π i : ℝ) : ℂ) := fun i => by
      rw [(hS i).2, mul_one]
    simp_rw [h1]
    rw [← Complex.ofReal_sum, hπ.2, Complex.ofReal_one]
  set U : Matrix D D ℂ := (hρ_h.eigenvectorUnitary : Matrix D D ℂ)
  set lam : D → ℝ := hρ_h.eigenvalues
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hρ_h.eigenvectorUnitary
  have hUhU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ_h.eigenvectorUnitary
  have hρ_spec : ρ = U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hρ_h.spectral_theorem
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => hρ_psd.eigenvalues_nonneg j
  have hlam1 : ∑ j, lam j = 1 := by
    have htr : ρ.trace = ∑ j, (lam j : ℂ) := by
      conv_lhs => rw [hρ_spec]
      rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
    have hre := congrArg Complex.re (hρ_tr.symm.trans htr)
    simpa [Complex.re_sum] using hre.symm
  set H : ℝ := vnEntropy ρ
  set f : D → ℝ := fun j => -Real.logb 2 (lam j)
  have hH_eq : ∑ j, lam j * f j = H := by
    simp only [H, vnEntropy, f]
    rw [cfc_isHermitian_eq hρ_h (fun x => x * Real.logb 2 x), Matrix.trace_mul_cycle,
      hUhU, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp [lam, Finset.sum_neg_distrib]
  set V : ℝ := ∑ j, lam j * (f j - H) ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => mul_nonneg (hlam0 j) (sq_nonneg _)
  refine ⟨Nat.ceil (V / (ε * δ ^ 2)) + 1, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set lo : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (H + δ)))
  set hi : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (H - δ)))
  set ind : ℝ → ℝ := Set.indicator (Set.Ioo lo hi) (fun _ => (1 : ℝ))
  set Un : Matrix (Fin n → D) (Fin n → D) ℂ := tensorPowMat U n
  set Lam : (Fin n → D) → ℝ := fun J => ∏ l, lam (J l)
  have hUnUn : Un * Unᴴ = 1 := by
    rw [tensorPowMat_conjTranspose, tensorPowMat_mul, hUU, tensorPowMat_one]
  have hUnhUn : Unᴴ * Un = 1 := by
    rw [tensorPowMat_conjTranspose, tensorPowMat_mul, hUhU, tensorPowMat_one]
  have hρn_spec : tensorPowMat ρ n =
      Un * Matrix.diagonal (fun J => (Lam J : ℂ)) * Unᴴ := by
    have hdiag : tensorPowMat (Matrix.diagonal (fun j => (lam j : ℂ))) n =
        Matrix.diagonal (fun J => (Lam J : ℂ)) := by
      rw [tensorPowMat_diagonal]
      congr 1
      ext J
      simp [Lam, Complex.ofReal_prod]
    calc tensorPowMat ρ n
        = tensorPowMat (U * Matrix.diagonal (fun j => (lam j : ℂ)) * Uᴴ) n := by rw [← hρ_spec]
      _ = tensorPowMat U n * tensorPowMat (Matrix.diagonal (fun j => (lam j : ℂ))) n *
            tensorPowMat Uᴴ n := by rw [tensorPowMat_mul, tensorPowMat_mul]
      _ = Un * Matrix.diagonal (fun J => (Lam J : ℂ)) * Unᴴ := by
          rw [hdiag, tensorPowMat_conjTranspose]
  have hP_spec : typProj S π n δ =
      Un * Matrix.diagonal (fun J => (ind (Lam J) : ℂ)) * Unᴴ := by
    change windowProj (tensorPowMat ρ n) lo hi = _
    rw [windowProj, hρn_spec]
    exact cfc_conj_diagonal Un hUnUn hUnhUn Lam ind
  have htr_eq : (tensorPowMat ρ n * (1 - typProj S π n δ)).trace.re =
      ∑ J : Fin n → D, Lam J * (1 - ind (Lam J)) := by
    have h1 : (1 : Matrix (Fin n → D) (Fin n → D) ℂ) - typProj S π n δ =
        Un * Matrix.diagonal (fun J => ((1 - ind (Lam J) : ℝ) : ℂ)) * Unᴴ := by
      have hone : (1 : Matrix (Fin n → D) (Fin n → D) ℂ) =
          Un * Matrix.diagonal (fun _ : Fin n → D => (1 : ℂ)) * Unᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hUnUn]
      rw [hone, hP_spec, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      ext a b
      by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
    have hprod : tensorPowMat ρ n * (1 - typProj S π n δ) =
        Un * Matrix.diagonal (fun J => ((Lam J * (1 - ind (Lam J)) : ℝ) : ℂ)) * Unᴴ := by
      rw [hρn_spec, h1]
      calc Un * Matrix.diagonal (fun J => (Lam J : ℂ)) * Unᴴ *
              (Un * Matrix.diagonal (fun J => ((1 - ind (Lam J) : ℝ) : ℂ)) * Unᴴ)
          = Un * (Matrix.diagonal (fun J => (Lam J : ℂ)) * (Unᴴ * Un) *
              Matrix.diagonal (fun J => ((1 - ind (Lam J) : ℝ) : ℂ))) * Unᴴ := by
            simp only [Matrix.mul_assoc]
        _ = Un * (Matrix.diagonal (fun J => (Lam J : ℂ)) *
              Matrix.diagonal (fun J => ((1 - ind (Lam J) : ℝ) : ℂ))) * Unᴴ := by
            rw [hUnhUn, Matrix.mul_one]
        _ = Un * Matrix.diagonal (fun J => ((Lam J * (1 - ind (Lam J)) : ℝ) : ℂ)) * Unᴴ := by
            simp [Matrix.diagonal_mul_diagonal]
    rw [hprod, Matrix.trace_mul_cycle, hUnhUn, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum]
    simp
  rw [htr_eq]
  have hle_ind : ∑ J : Fin n → D, Lam J * (1 - ind (Lam J)) ≤
      ∑ J : Fin n → D, Lam J *
        (if δ ≤ |((∑ l, f (J l)) / (n : ℝ)) - H| then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun J _ => ?_
    have hLam0 : 0 ≤ Lam J := Finset.prod_nonneg fun l _ => hlam0 (J l)
    by_cases hzero : Lam J = 0
    · simp [hzero]
    · have hLam_pos : 0 < Lam J := lt_of_le_of_ne hLam0 (Ne.symm hzero)
      by_cases hmem : Lam J ∈ Set.Ioo lo hi
      · simp only [ind, Set.indicator_of_mem hmem, sub_self, mul_zero]
        split_ifs <;> positivity
      · simp only [ind, Set.indicator_of_notMem hmem, sub_zero, mul_one]
        have hcond : δ ≤ |((∑ l, f (J l)) / (n : ℝ)) - H| := by
          by_contra hlt
          push Not at hlt
          apply hmem
          have hpos_each : ∀ l : Fin n, 0 < lam (J l) := fun l => by
            by_contra hle
            have heq0 : lam (J l) = 0 := le_antisymm (not_lt.mp hle) (hlam0 (J l))
            exact hzero (Finset.prod_eq_zero (Finset.mem_univ l) heq0)
          have hlog_prod : Real.logb 2 (Lam J) = ∑ l : Fin n, Real.logb 2 (lam (J l)) := by
            exact Real.logb_prod Finset.univ (fun l => lam (J l)) (fun l _ => (hpos_each l).ne')
          have hsum_f : ∑ l : Fin n, f (J l) = -Real.logb 2 (Lam J) := by
            simp only [f, Finset.sum_neg_distrib, hlog_prod]
          rw [hsum_f, abs_lt] at hlt
          have hlo_exp : -((n : ℝ) * (H + δ)) < Real.logb 2 (Lam J) := by
            have h1 : (-Real.logb 2 (Lam J)) / (n : ℝ) - H < δ := hlt.2
            have h2 := (div_lt_iff₀ hn_posR).mp (by linarith : (-Real.logb 2 (Lam J)) / (n : ℝ) < H + δ)
            linarith
          have hhi_exp : Real.logb 2 (Lam J) < -((n : ℝ) * (H - δ)) := by
            have h1 : -δ < (-Real.logb 2 (Lam J)) / (n : ℝ) - H := hlt.1
            have h2 := (lt_div_iff₀ hn_posR).mp (by linarith : H - δ < (-Real.logb 2 (Lam J)) / (n : ℝ))
            linarith
          have hpow : (2 : ℝ) ^ (Real.logb 2 (Lam J)) = Lam J :=
            Real.rpow_logb (by norm_num) (by norm_num) hLam_pos
          constructor
          · rw [← hpow]
            exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlo_exp
          · rw [← hpow]
            exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hhi_exp
        simp [hcond]
  have hcheb := chebyshev_prod lam hlam0 hlam1 f δ hδ n hn_pos
  rw [hH_eq] at hcheb
  have hbound : V / ((n : ℝ) * δ ^ 2) ≤ ε := by
    have hceil : V / (ε * δ ^ 2) ≤ (n : ℝ) := by
      have h1 : V / (ε * δ ^ 2) ≤ (Nat.ceil (V / (ε * δ ^ 2)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (V / (ε * δ ^ 2)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (V / (ε * δ ^ 2)) ≤ n)
      linarith
    have hden1 : 0 < ε * δ ^ 2 := mul_pos hε (sq_pos_of_pos hδ)
    have hden2 : 0 < (n : ℝ) * δ ^ 2 := mul_pos hn_posR (sq_pos_of_pos hδ)
    rw [div_le_iff₀ hden1] at hceil
    rw [div_le_iff₀ hden2]
    linarith
  exact (hle_ind.trans hcheb).trans hbound
