-- Prove2me | solution 1 for KDistinctLB.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:28:26.296484+00:00
-- url     : https://prove2.me/submissions/707828b7-f87f-4ac2-ab28-b69a680a4b79

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Theorems.hex_ee.hex_20.Thm_KDistinctLB_claim_4_6

open Classical

open KDistinctLB

namespace KD53

variable {n q : ℕ} [NeZero q]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_eq_lin {ι κ : Type*} [Fintype ι] [DecidableEq ι] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ ι) : app K v = Matrix.toEuclideanLin K v := rfl

lemma zeta_eq_std (a : ZMod q) : zeta q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma zeta_add (a b : ZMod q) : zeta q (a + b) = zeta q a * zeta q b := by
  simp only [zeta_eq_std, AddChar.map_add_eq_mul]

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma star_zeta (a : ZMod q) : star (zeta q a) = zeta q (-a) := by
  have h1 : zeta q (-a) = (zeta q a)⁻¹ := by
    rw [zeta_eq_std, zeta_eq_std, AddChar.map_neg_eq_inv]
  rw [h1, Complex.inv_eq_conj (norm_zeta a)]
  rfl

lemma zeta_zero : zeta q 0 = 1 := by rw [zeta_eq_std, AddChar.map_zero_eq_one]

/-- Character sums over `ℤ_q^B` vanish for nonzero frequencies. -/
lemma char_sum_gen {B : Type*} [Fintype B] [DecidableEq B] (σ : B → ZMod q) (hσ : σ ≠ 0) :
    ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) = 0 := by
  obtain ⟨i0, hi0⟩ : ∃ i0, σ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hσ (funext h)
  set e : B → ZMod q := Pi.single i0 1 with he
  have hge : zeta q (∑ i, σ i * e i) ≠ 1 := by
    have : ∑ i, σ i * e i = σ i0 := by
      rw [Finset.sum_eq_single i0]
      · simp [he]
      · intro b _ hb
        simp [he, Pi.single_apply, hb]
      · simp
    rw [this, zeta_eq_std]
    intro h1
    apply hi0
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q))] at h1
    exact ZMod.injective_stdAddChar h1
  have hshift : ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) =
      zeta q (∑ i, σ i * e i) * ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) := by
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.addLeft e) _ _ (fun x => ?_)).symm
    simp only [Equiv.coe_addLeft, Pi.add_apply, mul_add, Finset.sum_add_distrib, zeta_add]
  have h1 : (1 - zeta q (∑ i, σ i * e i)) * ∑ x : B → ZMod q, zeta q (∑ i, σ i * x i) = 0 := by
    rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hge
  · exact h

lemma char_orth {B : Type*} [Fintype B] [DecidableEq B] (τ τ' : B → ZMod q) :
    ∑ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) =
      if τ = τ' then ((q : ℂ) ^ Fintype.card B) else 0 := by
  have hterm : ∀ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) =
      zeta q (∑ b, (τ' - τ) b * z b) := by
    intro z
    rw [star_zeta, ← zeta_add]
    congr 1
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  simp only [hterm]
  by_cases h : τ = τ'
  · subst h
    simp [zeta_zero, Fintype.card_fun, ZMod.card]
  · rw [if_neg h, char_sum_gen _ (sub_ne_zero.mpr (Ne.symm h))]

/-- Plancherel for the Fourier transform on `ℤ_q^B`. -/
lemma plancherel {B : Type*} [Fintype B] [DecidableEq B] (β : (B → ZMod q) → ℂ) :
    ∑ z : B → ZMod q, ‖∑ τ, β τ * zeta q (∑ b, τ b * z b)‖ ^ 2 =
      (q : ℝ) ^ Fintype.card B * ∑ τ, ‖β τ‖ ^ 2 := by
  have h : (((∑ z : B → ZMod q, ‖∑ τ, β τ * zeta q (∑ b, τ b * z b)‖ ^ 2 : ℝ)) : ℂ) =
      (((q : ℝ) ^ Fintype.card B * ∑ τ, ‖β τ‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.conj_mul']
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ τ' : B → ZMod q, ∑ z : B → ZMod q, ∑ τ : B → ZMod q,
        (starRingEnd ℂ) (β τ) * (starRingEnd ℂ) (zeta q (∑ b, τ b * z b)) *
          (β τ' * zeta q (∑ b, τ' b * z b)) =
        (q : ℂ) ^ Fintype.card B * ((starRingEnd ℂ) (β τ') * β τ') := by
      intro τ'
      rw [Finset.sum_comm]
      have h2 : ∀ τ : B → ZMod q, ∑ z : B → ZMod q,
          (starRingEnd ℂ) (β τ) * (starRingEnd ℂ) (zeta q (∑ b, τ b * z b)) *
            (β τ' * zeta q (∑ b, τ' b * z b)) =
          (starRingEnd ℂ) (β τ) * β τ' *
            ∑ z : B → ZMod q, star (zeta q (∑ b, τ b * z b)) * zeta q (∑ b, τ' b * z b) := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        simp only [Complex.star_def]
        ring
      simp only [h2, char_orth]
      rw [Finset.sum_eq_single τ']
      · simp only [if_true]
        ring
      · intro b _ hb
        rw [if_neg hb, mul_zero]
      · simp
    simp only [this]
  exact_mod_cast h


section RF

variable {M : Type*} (part : M → Setoid (Fin n))

lemma RF_apply_same (μ : M) (τ z : Quotient (part μ) → ZMod q) :
    relaxedFourier (q := q) part μ τ ⟨μ, z⟩ =
      (((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) * zeta q (∑ b, τ b * z b) := by
  unfold relaxedFourier
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb
    have : ¬ ((⟨μ, z⟩ : RelaxedIdx part q) = ⟨μ, b⟩) := by
      intro h
      apply hb
      exact (eq_of_heq (Sigma.mk.inj h).2).symm
    simp [this]
  · simp

lemma RF_apply_ne (μ μ' : M) (hμ : μ' ≠ μ) (τ : Quotient (part μ) → ZMod q)
    (z : Quotient (part μ') → ZMod q) :
    relaxedFourier (q := q) part μ τ ⟨μ', z⟩ = 0 := by
  unfold relaxedFourier
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  have : ¬ ((⟨μ', z⟩ : RelaxedIdx part q) = ⟨μ, b⟩) := by
    intro h
    exact hμ (Sigma.mk.inj h).1
  simp [this]

end RF


lemma app_sum_smul_mat {ι κ α : Type*} [Fintype ι] [Fintype α] (c : α → ℂ)
    (K : α → Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) :
    app (∑ a, c a • K a) v = ∑ a, c a • app (K a) v := by
  simp only [app_eq_lin, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

lemma app_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (p : ι) : app (Matrix.diagonal d) v p = d p * v p := by
  rw [app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma app_diag' {ι : Type*} [Fintype ι] (inst : DecidableEq ι) (d : ι → ℂ)
    (v : EuclideanSpace ℂ ι) (p : ι) : app (@Matrix.diagonal ι ℂ inst _ d) v p = d p * v p := by
  rw [app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma card_suppB_le (μ : Setoid (Fin n)) (σ : Inp n q) :
    (suppB μ (tauOf μ σ)).card ≤ (supp σ).card := by
  have hsub : suppB μ (tauOf μ σ) ⊆ (supp σ).image (blk μ) := by
    intro b hb
    rw [suppB, Finset.mem_filter] at hb
    have hb2 : ∑ i ∈ blockSet μ b, σ i ≠ 0 := hb.2
    obtain ⟨i, hi, hσi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb2
    rw [blockSet, Finset.mem_filter] at hi
    rw [Finset.mem_image]
    refine ⟨i, ?_, hi.2⟩
    rw [supp, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hσi⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end KD53

open KD53 in
theorem solution {n q : ℕ} [NeZero q] {Ty R D : Type*} [Fintype R]
    (Mc : Finset Ty) (part : Ty → Setoid (Fin n)) (correct : Ty → R → Prop) (ρ : R)
    (L : Mc → Set (Finset (Fin n))) (hL : IsKnowledgeSystem L) (t : ℕ) (α : Inp n q → ℂ)
    (hα : ∀ σ, t < (supp σ).card → α σ = 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (Δ : RelaxedIdx (fun μ : Mc => part μ.1) q → Finset D)
    (N : RelaxedIdx (fun μ : Mc => part μ.1) q → D →
      Finset (RelaxedIdx (fun μ : Mc => part μ.1) q))
    (hNP : ∀ p d, ∀ p' ∈ N p d, (suppB (part p'.1.1) p'.2).card ≤ t)
    (h54 : ∀ p : RelaxedIdx (fun μ : Mc => part μ.1) q, (suppB (part p.1.1) p.2).card ≤ t →
      correct p.1.1 ρ → ∀ d ∈ Δ p,
        ‖∑ σ ∈ SsetL (part p.1.1) (Lminus L p.1) p.2, α σ‖ ^ 2 ≤
          C₀ * ∑ p' ∈ N p d, ‖∑ σ ∈ SsetL (part p'.1.1) (Lminus L p'.1) p'.2, α σ‖ ^ 2)
    (K K' : ℕ)
    (hK : ∀ p : RelaxedIdx (fun μ : Mc => part μ.1) q, (suppB (part p.1.1) p.2).card ≤ t →
      correct p.1.1 ρ → K ≤ (Δ p).card)
    (hK' : ∀ p' : RelaxedIdx (fun μ : Mc => part μ.1) q,
      ∑ p ∈ Finset.univ.filter (fun p : RelaxedIdx (fun μ : Mc => part μ.1) q =>
          (suppB (part p.1.1) p.2).card ≤ t ∧ correct p.1.1 ρ),
        ((Δ p).filter fun d => p' ∈ N p d).card ≤ K') :
    (K : ℝ) * ‖app ((relaxedUniform (q := q) Mc part correct).Mrho ρ)
        (app ((relaxedUniform (q := q) Mc part correct).knowOp (Lminus L))
          (∑ σ, α σ • fourier σ))‖ ^ 2 ≤
      C₀ * K' * ‖app ((relaxedUniform (q := q) Mc part correct).knowOp (Lminus L))
          (∑ σ, α σ • fourier σ)‖ ^ 2 := by
  -- the coefficients `β⁻[μ, τ]`
  set β : RelaxedIdx (fun μ : Mc => part μ.1) q → ℂ :=
    fun p => ∑ σ ∈ SsetL (part p.1.1) (Lminus L p.1) p.2, α σ with hβdef
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  have hpos : ∀ μ : Mc, (0 : ℝ) < 1 / (Mc.card : ℝ) := by
    intro μ
    have : 0 < Mc.card := Finset.card_pos.mpr ⟨μ.1, μ.2⟩
    positivity
  -- the type probabilities are uniform
  have htp : ∀ μ : Mc, (relaxedUniform (q := q) Mc part correct).typeProb μ = 1 / (Mc.card : ℝ) := by
    intro μ
    simp only [HiddenProblem.typeProb, relaxedUniform, relaxedProblem]
    rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
    · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_fun, ZMod.card]
      have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks (part μ.1) := pow_pos hq _
      unfold numBlocks at hqn ⊢
      push_cast
      field_simp
    · intro b _ hb
      simp [hb]
    · simp
  -- Claim 4.6 for every type
  have h46 := fun μ' : Mc =>
    (claim_4_6 (q := q) (fun μ : Mc => part μ.1) (fun _ => 1 / (Mc.card : ℝ))
      (fun μ ρ => correct μ.1 ρ) μ' (hpos μ') α (Lminus L)).2
  -- coordinates of `Υ⁻ϕ`
  have hcoord : ∀ (μ : Mc) (z : Quotient (part μ.1) → ZMod q),
      app ((relaxedUniform (q := q) Mc part correct).knowOp (Lminus L)) (∑ σ, α σ • fourier σ)
        ⟨μ, z⟩ =
        ((Real.sqrt (1 / (Mc.card : ℝ)) : ℝ) : ℂ) *
          ((((Real.sqrt ((q : ℝ) ^ numBlocks (part μ.1)))⁻¹ : ℝ) : ℂ) *
            ∑ τ, β ⟨μ, τ⟩ * zeta q (∑ b, τ b * z b)) := by
    intro μ z
    unfold HiddenProblem.knowOp
    rw [app_sum_smul_mat]
    simp only [htp]
    have h46' : ∀ μ' : Mc, app ((relaxedUniform (q := q) Mc part correct).knowOpT (Lminus L) μ')
        (∑ σ, α σ • fourier σ) = _ := h46
    simp only [h46']
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single μ]
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [RF_apply_same]
      simp only [hβdef]
      ring
    · intro μ' _ hμ'
      rw [Finset.sum_eq_zero (fun τ _ => by
        rw [RF_apply_ne (fun μ : Mc => part μ.1) μ' μ (Ne.symm hμ'), mul_zero]), mul_zero]
    · simp
  -- the vector `Υ⁻ϕ`
  set v := app ((relaxedUniform (q := q) Mc part correct).knowOp (Lminus L))
    (∑ σ, α σ • fourier σ) with hv
  -- norm on each block `Y_μ` (Parseval)
  have hblock : ∀ μ : Mc, ∑ z : Quotient (part μ.1) → ZMod q, ‖v ⟨μ, z⟩‖ ^ 2 =
      1 / (Mc.card : ℝ) * ∑ τ : Quotient (part μ.1) → ZMod q, ‖β ⟨μ, τ⟩‖ ^ 2 := by
    intro μ
    simp only [hcoord, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ← Finset.mul_sum, plancherel (fun τ => β ⟨μ, τ⟩)]
    have hc : ‖((Real.sqrt (1 / (Mc.card : ℝ)) : ℝ) : ℂ)‖ ^ 2 = 1 / (Mc.card : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hpos μ).le]
    have hs : ‖(((Real.sqrt ((q : ℝ) ^ numBlocks (part μ.1)))⁻¹ : ℝ) : ℂ)‖ ^ 2 *
        (q : ℝ) ^ Fintype.card (Quotient (part μ.1)) = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt (pow_nonneg hq.le _)]
      unfold numBlocks
      have : (0 : ℝ) < (q : ℝ) ^ Fintype.card (Quotient (part μ.1)) := pow_pos hq _
      field_simp
    rw [hc, ← mul_assoc (‖(((Real.sqrt ((q : ℝ) ^ numBlocks (part μ.1)))⁻¹ : ℝ) : ℂ)‖ ^ 2), hs,
      one_mul]
  -- the two norms
  have hnorm : ‖v‖ ^ 2 = 1 / (Mc.card : ℝ) *
      ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q, ‖β p‖ ^ 2 := by
    rw [norm_sq_eq, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun μ _ => hblock μ)
  have hnormM : ‖app ((relaxedUniform (q := q) Mc part correct).Mrho ρ) v‖ ^ 2 =
      1 / (Mc.card : ℝ) * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q,
        (if correct p.1.1 ρ then ‖β p‖ ^ 2 else 0) := by
    rw [norm_sq_eq, Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun μ _ => ?_)
    have hM : ∀ z : Quotient (part μ.1) → ZMod q,
        app ((relaxedUniform (q := q) Mc part correct).Mrho ρ) v ⟨μ, z⟩ =
          (if correct μ.1 ρ then 1 else 0) * v ⟨μ, z⟩ := by
      intro z
      unfold HiddenProblem.Mrho
      rw [app_diag' _]
      rfl
    simp only [hM]
    by_cases hc : correct μ.1 ρ
    · simp only [if_pos hc, one_mul]
      exact hblock μ
    · simp [hc]
  -- the combinatorial core: `K Σ_{μ∈M_ρ} |β|² ≤ C₀ K' Σ |β|²`
  set S := Finset.univ.filter (fun p : RelaxedIdx (fun μ : Mc => part μ.1) q =>
    (suppB (part p.1.1) p.2).card ≤ t ∧ correct p.1.1 ρ) with hS
  have hβ0 : ∀ p : RelaxedIdx (fun μ : Mc => part μ.1) q,
      t < (suppB (part p.1.1) p.2).card → β p = 0 := by
    intro p hp
    simp only [hβdef]
    refine Finset.sum_eq_zero (fun σ hσ => hα σ ?_)
    rw [SsetL, Finset.mem_filter] at hσ
    have h1 := card_suppB_le (q := q) (part p.1.1) σ
    rw [hσ.2.1] at h1
    omega
  have hWc : ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q,
      (if correct p.1.1 ρ then ‖β p‖ ^ 2 else 0) = ∑ p ∈ S, ‖β p‖ ^ 2 := by
    rw [hS, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hc : correct p.1.1 ρ
    · by_cases ht : (suppB (part p.1.1) p.2).card ≤ t
      · simp [hc, ht]
      · rw [hβ0 p (by omega)]
        simp [hc, ht]
    · simp [hc]
  have hstep1 : (K : ℝ) * ∑ p ∈ S, ‖β p‖ ^ 2 ≤ ∑ p ∈ S, ∑ d ∈ Δ p, ‖β p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hpS := (Finset.mem_filter.mp hp).2
    have h1 := hK p hpS.1 hpS.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (sq_nonneg _)
  have hstep2 : ∑ p ∈ S, ∑ d ∈ Δ p, ‖β p‖ ^ 2 ≤
      ∑ p ∈ S, ∑ d ∈ Δ p, C₀ * ∑ p' ∈ N p d, ‖β p'‖ ^ 2 := by
    refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun d hd => ?_))
    have hpS := (Finset.mem_filter.mp hp).2
    exact h54 p hpS.1 hpS.2 d hd
  have hstep3 : ∑ p ∈ S, ∑ d ∈ Δ p, C₀ * ∑ p' ∈ N p d, ‖β p'‖ ^ 2 =
      C₀ * ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q,
        ((∑ p ∈ S, ((Δ p).filter fun d => p' ∈ N p d).card : ℕ) : ℝ) * ‖β p'‖ ^ 2 := by
    have hin : ∀ p d, ∑ p' ∈ N p d, ‖β p'‖ ^ 2 =
        ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q, if p' ∈ N p d then ‖β p'‖ ^ 2 else 0 := by
      intro p d
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    simp only [hin, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ p, ∑ d ∈ Δ p, ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q,
        (if p' ∈ N p d then ‖β p'‖ ^ 2 else 0) =
        ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q, ∑ d ∈ Δ p,
          (if p' ∈ N p d then ‖β p'‖ ^ 2 else 0) := fun p => Finset.sum_comm
    simp only [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun p' _ => ?_)
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hstep4 : ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q,
      ((∑ p ∈ S, ((Δ p).filter fun d => p' ∈ N p d).card : ℕ) : ℝ) * ‖β p'‖ ^ 2 ≤
      ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q, (K' : ℝ) * ‖β p'‖ ^ 2 := by
    refine Finset.sum_le_sum (fun p' _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast hK' p'
  have hcomb : (K : ℝ) * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q,
      (if correct p.1.1 ρ then ‖β p‖ ^ 2 else 0) ≤
      C₀ * K' * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q, ‖β p‖ ^ 2 := by
    rw [hWc]
    calc (K : ℝ) * ∑ p ∈ S, ‖β p‖ ^ 2 ≤ _ := hstep1
      _ ≤ _ := hstep2
      _ = _ := hstep3
      _ ≤ C₀ * ∑ p' : RelaxedIdx (fun μ : Mc => part μ.1) q, (K' : ℝ) * ‖β p'‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hstep4 hC₀
      _ = C₀ * K' * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q, ‖β p‖ ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  rw [hnormM, hnorm]
  have hc0 : (0 : ℝ) ≤ 1 / (Mc.card : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
  calc (K : ℝ) * (1 / (Mc.card : ℝ) * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q,
        (if correct p.1.1 ρ then ‖β p‖ ^ 2 else 0))
      = 1 / (Mc.card : ℝ) * ((K : ℝ) * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q,
        (if correct p.1.1 ρ then ‖β p‖ ^ 2 else 0)) := by ring
    _ ≤ 1 / (Mc.card : ℝ) * (C₀ * K' * ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q, ‖β p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb hc0
    _ = C₀ * K' * (1 / (Mc.card : ℝ) *
        ∑ p : RelaxedIdx (fun μ : Mc => part μ.1) q, ‖β p‖ ^ 2) := by ring
