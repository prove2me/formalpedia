-- Prove2me | solution 1 for FullyConnectedAreaLaw.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:45:40.068825+00:00
-- url     : https://prove2.me/submissions/6ba396f0-2c59-41be-a361-09db33421cf5

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

open FullyConnectedAreaLaw

open Classical

namespace Prop1FCAL

variable {n d : ℕ}

/-- Splitting a configuration into the value at site `i` and the rest. -/
def splitEquiv (i : Fin n) : Fin d × ({j : Fin n // j ≠ i} → Fin d) ≃ Cfg n d where
  toFun p := glue1 i p.1 p.2
  invFun x := (x i, fun j => x j.1)
  left_inv p := by
    rcases p with ⟨s, b⟩
    simp only [glue1, dite_true, Prod.mk.injEq, true_and]
    funext j
    rw [dif_neg j.2]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp [glue1]
    · simp [glue1, h]

lemma sum_cfg (i : Fin n) (F : Cfg n d → ℂ) :
    ∑ x, F x = ∑ s : Fin d, ∑ b : {j : Fin n // j ≠ i} → Fin d, F (glue1 i s b) := by
  rw [← (splitEquiv i).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_cfg_real (i : Fin n) (F : Cfg n d → ℝ) :
    ∑ x, F x = ∑ s : Fin d, ∑ b : {j : Fin n // j ≠ i} → Fin d, F (glue1 i s b) := by
  rw [← (splitEquiv i).sum_comp, Fintype.sum_prod_type]
  rfl

lemma glue1_self (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) :
    glue1 i s b i = s := by simp [glue1]

lemma glue1_ne (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) (j : Fin n)
    (h : j ≠ i) : glue1 i s b j = b ⟨j, h⟩ := by simp [glue1, h]

lemma siteOp_glue (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (s t : Fin d)
    (b b' : {j : Fin n // j ≠ i} → Fin d) :
    siteOp i u (glue1 i s b) (glue1 i t b') = if b = b' then u s t else 0 := by
  unfold siteOp
  by_cases hb : b = b'
  · subst hb
    rw [if_pos, if_pos rfl, glue1_self, glue1_self]
    intro j hj
    rw [glue1_ne i s b j hj, glue1_ne i t b j hj]
  · rw [if_neg, if_neg hb]
    intro hall
    apply hb
    funext j
    have := hall j.1 j.2
    rwa [glue1_ne i s b j.1 j.2, glue1_ne i t b' j.1 j.2] at this

/-- `(u_i Ω)(s, b) = Σ_t u_{st} Ω(t, b)`. -/
lemma siteOp_mulVec (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) (s : Fin d)
    (b : {j : Fin n // j ≠ i} → Fin d) :
    (siteOp i u *ᵥ Ω) (glue1 i s b) = ∑ t, u s t * Ω (glue1 i t b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cfg i]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single b]
  · rw [siteOp_glue, if_pos rfl]
  · intro b' _ hb'
    rw [siteOp_glue, if_neg (Ne.symm hb'), zero_mul]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma siteState_apply (Ω : Vec n d) (i : Fin n) (s t : Fin d) :
    siteState Ω i s t = ∑ b : {j : Fin n // j ≠ i} → Fin d,
      Ω (glue1 i s b) * star (Ω (glue1 i t b)) := rfl

/-- `⟨Ω, u_i Ω⟩ = tr(u ρ_i)`. -/
lemma inner_siteOp (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) :
    inner Ω (siteOp i u *ᵥ Ω) = (u * siteState Ω i).trace := by
  unfold FullyConnectedAreaLaw.inner
  rw [sum_cfg i]
  simp only [siteOp_mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, siteState_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-- `‖u_i Ω‖² = ‖Ω‖²` for a unitary `u`. -/
lemma inner_siteOp_self (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ) (Ω : Vec n d) :
    inner (siteOp i u *ᵥ Ω) (siteOp i u *ᵥ Ω) = inner Ω Ω := by
  have hu' : star u * u = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
  unfold FullyConnectedAreaLaw.inner
  rw [sum_cfg i, sum_cfg i (fun x => star (Ω x) * Ω x)]
  simp only [siteOp_mulVec]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun s b => star (Ω (glue1 i s b)) * Ω (glue1 i s b))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  -- for fixed `b`: `‖u v‖² = ‖v‖²`
  set v : Fin d → ℂ := fun t => Ω (glue1 i t b) with hv
  have key : ∑ s, star (∑ t, u s t * v t) * (∑ t, u s t * v t) = ∑ t, star (v t) * v t := by
    have h1 : ∀ t t', ∑ s, star (u s t) * u s t' = if t = t' then 1 else 0 := by
      intro t t'
      have := congrFun (congrFun hu' t) t'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [Matrix.star_apply] using this
    calc ∑ s, star (∑ t, u s t * v t) * (∑ t, u s t * v t)
        = ∑ s, ∑ t, ∑ t', star (u s t * v t) * (u s t' * v t') := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [star_sum, Finset.sum_mul_sum]
      _ = ∑ t, ∑ s, ∑ t', star (u s t * v t) * (u s t' * v t') := Finset.sum_comm
      _ = ∑ t, ∑ t', ∑ s, star (u s t * v t) * (u s t' * v t') := by
          refine Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
      _ = ∑ t, ∑ t', star (v t) * v t' * ∑ s, star (u s t) * u s t' := by
          refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun t' _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [star_mul']
          ring
      _ = ∑ t, star (v t) * v t := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          simp_rw [h1, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq]
          simp
  exact key

/-- The adjoint identity `⟨ψ, A† φ⟩ = ⟨A ψ, φ⟩`. -/
lemma finner_conjTranspose {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : ι → ℂ) :
    inner ψ (Aᴴ *ᵥ φ) = inner (A *ᵥ ψ) φ := by
  unfold FullyConnectedAreaLaw.inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

lemma finner_conj {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) : inner φ ψ = star (inner ψ φ) := by
  unfold FullyConnectedAreaLaw.inner
  rw [star_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [star_mul', star_star, mul_comm]

lemma finner_add_right {ι : Type} [Fintype ι] (ψ φ φ' : ι → ℂ) :
    inner ψ (φ + φ') = inner ψ φ + inner ψ φ' := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [mul_add]

lemma finner_sub_right {ι : Type} [Fintype ι] (ψ φ φ' : ι → ℂ) :
    inner ψ (φ - φ') = inner ψ φ - inner ψ φ' := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [mul_sub]

lemma finner_sub_left {ι : Type} [Fintype ι] (ψ ψ' φ : ι → ℂ) :
    inner (ψ - ψ') φ = inner ψ φ - inner ψ' φ := by
  unfold FullyConnectedAreaLaw.inner; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [sub_mul]

lemma finner_smul_right {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) (c : ℂ) :
    inner ψ (c • φ) = c * inner ψ φ := by
  unfold FullyConnectedAreaLaw.inner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp; ring

lemma finner_smul_left {ι : Type} [Fintype ι] (ψ φ : ι → ℂ) (c : ℂ) :
    inner (c • ψ) φ = star c * inner ψ φ := by
  unfold FullyConnectedAreaLaw.inner; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_); simp [star_mul']; ring

lemma vnorm_sq_eq {ι : Type} [Fintype ι] (ψ : ι → ℂ) : vnorm ψ ^ 2 = (inner ψ ψ).re := by
  unfold vnorm FullyConnectedAreaLaw.inner
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _)), Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.normSq_apply]
  simp [Complex.mul_re]

lemma finner_self_im {ι : Type} [Fintype ι] (ψ : ι → ℂ) : (inner ψ ψ).im = 0 := by
  unfold FullyConnectedAreaLaw.inner
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  simp [Complex.mul_im]; ring

/-- The gap estimate: for a unit vector `w`, `Δ (1 - |⟨Ω, w⟩|²) ≤ Re⟨w, H w⟩ - E₀`. -/
lemma gap_estimate {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian)
    (Ω : ι → ℂ) (E0 Δ : ℝ) (hgs : IsGappedGroundState H Ω E0 Δ) (w : ι → ℂ)
    (hw : inner w w = 1) :
    Δ * (1 - Complex.normSq (inner Ω w)) ≤ (inner w (H *ᵥ w)).re - E0 := by
  obtain ⟨hΩn, hHΩ, hgap⟩ := hgs
  have hΩΩ : inner Ω Ω = 1 := by
    have h1 := vnorm_sq_eq Ω
    rw [hΩn, one_pow] at h1
    apply Complex.ext
    · rw [← h1]; simp
    · rw [finner_self_im]; simp
  set m := inner Ω w with hm
  set ψ := w - m • Ω with hψ
  have horth : inner Ω ψ = 0 := by
    rw [hψ, finner_sub_right, finner_smul_right, hΩΩ, mul_one, sub_self]
  have hg := hgap ψ horth
  -- `(H - E0) Ω = 0`
  have hK : (H - (E0 : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ Ω = 0 := by
    rw [Matrix.sub_mulVec, hHΩ, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  set K := H - (E0 : ℂ) • (1 : Matrix ι ι ℂ) with hKdef
  have hKh : Kᴴ = K := by
    rw [hKdef, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one]
    simp
  have hKψ : K *ᵥ ψ = K *ᵥ w := by
    rw [hψ, Matrix.mulVec_sub, Matrix.mulVec_smul, hK, smul_zero, sub_zero]
  have hΩK : inner Ω (K *ᵥ w) = 0 := by
    rw [← hKh, finner_conjTranspose, hK]
    unfold FullyConnectedAreaLaw.inner; simp
  have hexp : expect K ψ = inner w (K *ᵥ w) := by
    unfold expect
    rw [hKψ, hψ, finner_sub_left, finner_smul_left, hΩK, mul_zero, sub_zero]
  have hnorm : inner ψ ψ = 1 - (Complex.normSq m : ℂ) := by
    have hwΩ : inner w Ω = star m := by rw [hm, finner_conj]
    rw [hψ, finner_sub_left, finner_sub_right, finner_sub_right, finner_smul_right,
      finner_smul_left, finner_smul_left, finner_smul_right, hw, hΩΩ, hwΩ, ← hm]
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  have hKw : inner w (K *ᵥ w) = inner w (H *ᵥ w) - (E0 : ℂ) := by
    rw [hKdef, Matrix.sub_mulVec, finner_sub_right, Matrix.smul_mulVec, Matrix.one_mulVec,
      finner_smul_right, hw, mul_one]
  rw [hexp, hKw, vnorm_sq_eq, hnorm] at hg
  simpa using hg

/-- A discrete intermediate value argument: weights in `[0, M]` summing to `1` can be split into
two groups whose masses differ by at most `M`. -/
lemma exists_balanced (p : Fin d → ℝ) (M : ℝ) (hp : ∀ j, 0 ≤ p j) (hM : ∀ j, p j ≤ M)
    (hsum : ∑ j, p j = 1) : ∃ T : Finset (Fin d), |2 * ∑ j ∈ T, p j - 1| ≤ M := by
  set S : ℕ → ℝ := fun m => ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < m), p j with hS
  have hSd : S d = 1 := by
    rw [hS]; dsimp only
    rw [Finset.filter_true_of_mem (fun j _ => j.isLt)]
    exact hsum
  have hS0 : S 0 = 0 := by
    rw [hS]; dsimp only
    rw [Finset.filter_false_of_mem (fun j _ => Nat.not_lt_zero _), Finset.sum_empty]
  have hex : ∃ m, (1 : ℝ) / 2 ≤ S m := ⟨d, by rw [hSd]; norm_num⟩
  set m₀ := Nat.find hex with hm₀
  have hm₀spec : (1 : ℝ) / 2 ≤ S m₀ := Nat.find_spec hex
  have hm₀pos : m₀ ≠ 0 := by
    intro h
    rw [h, hS0] at hm₀spec
    norm_num at hm₀spec
  have hm₀le : m₀ ≤ d := Nat.find_min' hex (by rw [hSd]; norm_num)
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, m₀ = m₁ + 1 := Nat.exists_eq_succ_of_ne_zero hm₀pos
  have hm₁lt : m₁ < d := by omega
  have hSm₁ : S m₁ < 1 / 2 := by
    have := Nat.find_min hex (show m₁ < m₀ by omega)
    push Not at this
    exact this
  have hstep : S m₀ = S m₁ + p ⟨m₁, hm₁lt⟩ := by
    rw [hS]; dsimp only
    rw [hm₁]
    have : Finset.univ.filter (fun j : Fin d => j.val < m₁ + 1) =
        insert ⟨m₁, hm₁lt⟩ (Finset.univ.filter (fun j : Fin d => j.val < m₁)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases hj : j.val = m₁
        · left; exact Fin.ext hj
        · right; omega
      · rintro (h | h)
        · rw [h]; simp
        · omega
    rw [this, Finset.sum_insert]
    · ring
    · simp
  have hpm := hM ⟨m₁, hm₁lt⟩
  have hp0 := hp ⟨m₁, hm₁lt⟩
  by_cases hc : 2 * S m₀ - 1 ≤ M
  · refine ⟨Finset.univ.filter (fun j : Fin d => j.val < m₀), ?_⟩
    rw [abs_le]
    constructor
    · change -M ≤ 2 * S m₀ - 1
      linarith
    · exact hc
  · refine ⟨Finset.univ.filter (fun j : Fin d => j.val < m₁), ?_⟩
    rw [abs_le]
    constructor
    · change -M ≤ 2 * S m₁ - 1
      push Not at hc
      linarith
    · change 2 * S m₁ - 1 ≤ M
      linarith

end Prop1FCAL

open Prop1FCAL in
/-- **Proposition 1** (single-site Schmidt weights). arXiv:2411.02140v3, Proposition 1, SI p. 3
(PDF 14).

Standing model as in Lemma 2. Fix a site `i` and any `δ` bounding
`|⟨Ω|u_i† H u_i|Ω⟩ − ⟨Ω|H|Ω⟩|` for every unitary `u_i` on site `i` with `u_i ρ_i u_i† = ρ_i`
(e.g. `δ = δ_Rob`). Let `λ₀² = ⟨e, ρ_i e⟩` for a top eigenvector `e` of `ρ_i` (the largest
squared Schmidt coefficient across `i | i^c`). Then `λ₀² ≥ 1 − 2δ/Δ` and
`Σ_{j ≥ 1} λ_j² = tr ρ_i − λ₀² ≤ 2δ/Δ`. -/
theorem solution {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (i : Fin n) (δ : ℝ) (hrob : IsRobustAt (ham h) Ω i δ)
    (e : Fin d → ℂ) (he : IsDominantVec (siteState Ω i) e) :
    1 - 2 * δ / Δ ≤ (expect (siteState Ω i) e).re ∧
    (siteState Ω i).trace.re - (expect (siteState Ω i) e).re ≤ 2 * δ / Δ := by
  set ρ := siteState Ω i with hρdef
  set lam := (expect ρ e).re with hlam
  -- the Hamiltonian is Hermitian
  have hH : (ham h).IsHermitian := by
    show (∑ Z, h Z)ᴴ = ∑ Z, h Z
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun Z _ => (hloc Z).1.eq)
  -- normalisation
  have hΩΩ : inner Ω Ω = 1 := by
    have h1 := vnorm_sq_eq Ω
    rw [hgs.1, one_pow] at h1
    apply Complex.ext
    · rw [← h1]; simp
    · rw [finner_self_im]; simp
  have htr : ρ.trace = 1 := by
    rw [← hΩΩ]
    unfold FullyConnectedAreaLaw.inner
    rw [sum_cfg i]
    simp only [Matrix.trace, Matrix.diag, hρdef, siteState_apply]
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun b _ => ?_))
    ring
  -- `ρ` is positive semidefinite
  have hPSD : ρ.PosSemidef := by
    have : ρ = (Matrix.of fun s (b : {j : Fin n // j ≠ i} → Fin d) => Ω (glue1 i s b)) *
        (Matrix.of fun s (b : {j : Fin n // j ≠ i} → Fin d) => Ω (glue1 i s b))ᴴ := by
      ext s t
      simp [Matrix.mul_apply, hρdef, siteState_apply, Matrix.conjTranspose_apply]
    rw [this]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  set hρh := hPSD.1 with hρhdef
  set p := hρh.eigenvalues with hpdef
  have hp0 : ∀ j, 0 ≤ p j := hPSD.eigenvalues_nonneg
  have hpsum : ∑ j, p j = 1 := by
    have := hρh.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h2
    exact h2.symm
  -- eigenvalues are at most `λ₀²`
  have hpM : ∀ j, p j ≤ lam := by
    intro j
    set v : Fin d → ℂ := ⇑(hρh.eigenvectorBasis j) with hv
    have hvv : inner v v = 1 := by
      have hn := hρh.eigenvectorBasis.orthonormal.1 j
      have h2 : (inner v v).re = 1 := by
        rw [← vnorm_sq_eq]
        unfold vnorm
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => Complex.normSq_nonneg _))]
        rw [EuclideanSpace.norm_eq] at hn
        have h3 := congrArg (fun r : ℝ => r ^ 2) hn
        simp only [one_pow] at h3
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun x _ => sq_nonneg _))] at h3
        rw [← h3]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Complex.normSq_eq_norm_sq]
      apply Complex.ext
      · rw [h2]; simp
      · rw [finner_self_im]; simp
    have hdom := he.2 v
    have hev : expect ρ v = (p j : ℂ) := by
      unfold expect
      rw [hv, hρh.mulVec_eigenvectorBasis j]
      rw [show (hρh.eigenvalues j • ⇑(hρh.eigenvectorBasis j) : Fin d → ℂ) =
          ((hρh.eigenvalues j : ℂ) • ⇑(hρh.eigenvectorBasis j)) by
        funext x; simp [Complex.real_smul]]
      rw [finner_smul_right, ← hv, hvv, mul_one]
    have hvn : vnorm v = 1 := by
      have := vnorm_sq_eq v
      rw [hvv, Complex.one_re] at this
      have h0 : 0 ≤ vnorm v := Real.sqrt_nonneg _
      nlinarith
    rw [hev, Complex.ofReal_re, hvn, one_pow, mul_one] at hdom
    exact hdom
  obtain ⟨T, hT⟩ := exists_balanced p lam hp0 hpM hpsum
  -- the reflection unitary built from the eigenbasis
  set U : Matrix (Fin d) (Fin d) ℂ := (hρh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    with hUdef
  set P : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => (p j : ℂ)) with hPdef
  have hspec : ρ = U * P * star U := by
    have := hρh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun j => if j ∈ T then (1 : ℂ) else -1)
    with hDdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hρh.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hρh.eigenvectorUnitary
  have hDD : D * D = 1 := by
    rw [hDdef, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    split_ifs <;> norm_num
  have hDs : star D = D := by
    rw [hDdef, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases hj : j ∈ T <;> simp [hj]
  have hDP : D * P = P * D := by
    rw [hDdef, hPdef, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    ring
  set u : Matrix (Fin d) (Fin d) ℂ := U * D * star U with hudef
  have hu : u ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [hudef, star_mul, star_mul, star_star, hDs]
    calc U * D * star U * (U * (D * star U)) = U * (D * (star U * U) * D) * star U := by
          simp only [mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hDD, Matrix.mul_one, hUU']
  have hinv : u * ρ * star u = ρ := by
    rw [hudef, hspec, star_mul, star_mul, star_star, hDs]
    calc U * D * star U * (U * P * star U) * (U * (D * star U))
        = U * (D * (star U * U) * P * (star U * U) * D) * star U := by simp only [mul_assoc]
      _ = U * P * star U := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, hDP, mul_assoc P D D, hDD, Matrix.mul_one]
  -- the overlap `⟨Ω, u_i Ω⟩ = 2 Σ_T p - 1`
  set m : ℂ := inner Ω (siteOp i u *ᵥ Ω) with hmdef
  have hm : m = ((2 * ∑ j ∈ T, p j - 1 : ℝ) : ℂ) := by
    rw [hmdef, inner_siteOp, ← hρdef, hudef, hspec]
    have : U * D * star U * (U * P * star U) = U * (D * P) * star U := by
      calc U * D * star U * (U * P * star U) = U * (D * (star U * U) * P) * star U := by
            simp only [mul_assoc]
        _ = U * (D * P) * star U := by rw [hUU, Matrix.mul_one]
    rw [this, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hDdef, hPdef,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hsplit : ∑ j, (if j ∈ T then (1 : ℂ) else -1) * (p j : ℂ) =
        ∑ j ∈ T, (p j : ℂ) - ∑ j ∈ Tᶜ, (p j : ℂ) := by
      rw [← Finset.sum_add_sum_compl T]
      have h1 : ∑ j ∈ T, (if j ∈ T then (1 : ℂ) else -1) * (p j : ℂ) = ∑ j ∈ T, (p j : ℂ) :=
        Finset.sum_congr rfl (fun j hj => by rw [if_pos hj, one_mul])
      have h2 : ∑ j ∈ Tᶜ, (if j ∈ T then (1 : ℂ) else -1) * (p j : ℂ) =
          -∑ j ∈ Tᶜ, (p j : ℂ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun j hj => by rw [if_neg (Finset.mem_compl.mp hj)]; ring)
      rw [h1, h2]
      ring
    rw [hsplit]
    have hc : ∑ j ∈ Tᶜ, (p j : ℂ) = 1 - ∑ j ∈ T, (p j : ℂ) := by
      have h1 : ∑ j ∈ T, (p j : ℂ) + ∑ j ∈ Tᶜ, (p j : ℂ) = 1 := by
        rw [Finset.sum_add_sum_compl]
        exact_mod_cast hpsum
      linear_combination h1
    rw [hc]
    push_cast
    ring
  -- robustness bound for `u`
  have hshift := hrob u hu hinv
  set w := siteOp i u *ᵥ Ω with hwdef
  have hww : inner w w = 1 := by rw [hwdef, inner_siteOp_self i u hu Ω, hΩΩ]
  have hgap := gap_estimate (ham h) hH Ω E0 Δ hgs w hww
  have hES : energyShift (ham h) Ω i u = ‖inner w (ham h *ᵥ w) - (E0 : ℂ)‖ := by
    unfold energyShift expect
    congr 1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose,
      finner_conjTranspose, hgs.2.1, finner_smul_right, hΩΩ, mul_one]
  have hre : (inner w (ham h *ᵥ w)).re - E0 ≤ ‖inner w (ham h *ᵥ w) - (E0 : ℂ)‖ := by
    have := Complex.re_le_norm (inner w (ham h *ᵥ w) - (E0 : ℂ))
    simpa using this
  rw [← hmdef] at hgap
  have hkey : Δ * (1 - Complex.normSq m) ≤ δ := by
    calc Δ * (1 - Complex.normSq m) ≤ (inner w (ham h *ᵥ w)).re - E0 := hgap
      _ ≤ ‖inner w (ham h *ᵥ w) - (E0 : ℂ)‖ := hre
      _ = energyShift (ham h) Ω i u := hES.symm
      _ ≤ δ := hshift
  -- the numerical conclusion
  set sT := ∑ j ∈ T, p j with hsT
  have hsT0 : 0 ≤ sT := Finset.sum_nonneg (fun j _ => hp0 j)
  have hsT1 : sT ≤ 1 := by
    rw [← hpsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun j _ _ => hp0 j)
  have hnm : Complex.normSq m = (2 * sT - 1) ^ 2 := by
    rw [hm, Complex.normSq_ofReal]; ring
  rw [hnm] at hkey
  have habs := abs_le.mp hT
  have hlam0 : 0 ≤ lam := by linarith [habs.1, habs.2]
  have hsq1 : (2 * sT - 1) ^ 2 ≤ 1 := by nlinarith
  have hδ0 : 0 ≤ δ := by nlinarith
  have hfinal : 1 - lam ≤ 2 * δ / Δ := by
    rw [le_div_iff₀ hΔ]
    by_cases hl : lam ≤ 1
    · have hsq : (2 * sT - 1) ^ 2 ≤ lam := by
        have : (2 * sT - 1) ^ 2 ≤ lam ^ 2 :=
          sq_le_sq' (by linarith [habs.1]) (by linarith [habs.2])
        nlinarith
      nlinarith
    · push Not at hl
      nlinarith
  have htrre : ρ.trace.re = 1 := by rw [htr, Complex.one_re]
  constructor
  · have := hfinal
    linarith
  · rw [htrre]
    exact hfinal
