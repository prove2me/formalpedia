-- Prove2me | solution 1 for KDistinctLB.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:42:26.06665+00:00
-- url     : https://prove2.me/submissions/9815fb44-33a9-41a0-98e5-191b3c9b274d

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted
import Theorems.hex_ee.hex_20.Thm_KDistinctLB_claim_4_6

open Classical

open KDistinctLB

namespace KD66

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


/-- Every vector of `X` is a combination of Fourier basis vectors. -/
lemma fourier_expand (φ : EuclideanSpace ℂ (Inp n q)) :
    φ = ∑ σ, (∑ y, star (KDistinctLB.fourier σ y) * φ y) • KDistinctLB.fourier σ := by
  ext x
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hs : star ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ = ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ y, ∑ σ : Inp n q, star (KDistinctLB.fourier σ y) * φ y * KDistinctLB.fourier σ x =
      φ y * (((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
        ∑ σ : Inp n q, star (zeta q (∑ k, y k * σ k)) * zeta q (∑ k, x k * σ k)) := by
    intro y
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    simp only [KDistinctLB.fourier, PiLp.toLp_apply]
    rw [star_mul', hs]
    have e1 : ∑ k, σ k * y k = ∑ k, y k * σ k := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    have e2 : ∑ k, σ k * x k = ∑ k, x k * σ k := Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    rw [e1, e2]
    ring
  simp only [hterm, char_orth]
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    have hpos : (0 : ℝ) < (q : ℝ) ^ n := by
      have := NeZero.ne q
      positivity
    have hsq : ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
        (q : ℂ) ^ Fintype.card (Fin n) = 1 := by
      rw [Fintype.card_fin, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
      push_cast
      have : (q : ℂ) ^ n ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    rw [hsq, mul_one]
  · intro y _ hy
    rw [if_neg hy, mul_zero, mul_zero]
  · simp

/-- Norm of a per-type (pseudo-)knowledge operator via Claim 4.6 and Parseval. -/
lemma norm_knowOpT {M R : Type*} [Fintype M] [Fintype R] (part : M → Setoid (Fin n))
    (pM : M → ℝ) (correct : M → R → Prop) (μ : M) (hμ : 0 < pM μ) (α : Inp n q → ℂ)
    (L : M → Set (Finset (Fin n))) :
    ‖app ((relaxedProblem (q := q) part pM correct).knowOpT L μ) (∑ σ, α σ • KDistinctLB.fourier σ)‖ ^ 2 =
      ∑ τ : Quotient (part μ) → ZMod q, ‖∑ σ ∈ SsetL (part μ) (L μ) τ, α σ‖ ^ 2 := by
  rw [(claim_4_6 (q := q) part pM correct μ hμ α L).2]
  rw [norm_sq_eq, Fintype.sum_sigma, Finset.sum_eq_single μ]
  · have hco : ∀ z : Quotient (part μ) → ZMod q,
        (∑ τ : Quotient (part μ) → ZMod q,
          (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) • relaxedFourier (q := q) part μ τ) ⟨μ, z⟩ =
        (((Real.sqrt ((q : ℝ) ^ numBlocks (part μ)))⁻¹ : ℝ) : ℂ) *
          ∑ τ, (∑ σ ∈ SsetL (part μ) (L μ) τ, α σ) * zeta q (∑ b, τ b * z b) := by
      intro z
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        RF_apply_same, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      ring
    simp only [hco, norm_mul, mul_pow]
    rw [← Finset.mul_sum, plancherel (fun τ => ∑ σ ∈ SsetL (part μ) (L μ) τ, α σ)]
    have hq : (0 : ℝ) < q := by
      have := NeZero.ne q
      exact_mod_cast Nat.pos_of_ne_zero this
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      inv_pow, Real.sq_sqrt (pow_nonneg hq.le _), ← mul_assoc]
    unfold numBlocks
    have : (0 : ℝ) < (q : ℝ) ^ Fintype.card (Quotient (part μ)) := pow_pos hq _
    field_simp
  · intro μ' _ hμ'
    refine Finset.sum_eq_zero (fun z _ => ?_)
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      RF_apply_ne part μ μ' hμ', mul_zero, Finset.sum_const_zero, norm_zero]
    norm_num
  · simp


/-! ### Splitting off `i` -/

section Split

variable (μ : Setoid (Fin n)) (i : Fin n)

lemma blk_split_eq_iff (j k : Fin n) :
    blk (splitSetoid μ i) j = blk (splitSetoid μ i) k ↔ (blk μ j = blk μ k ∧ (j = i ↔ k = i)) := by
  simp only [blk, Quotient.eq]
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using h2

lemma blk_split_ne (j : Fin n) (hj : j ≠ i) : blk (splitSetoid μ i) j ≠ blk (splitSetoid μ i) i := by
  intro h
  rw [blk_split_eq_iff] at h
  exact hj (h.2.mpr rfl)

/-- The block map `Quotient (split μ i) → Quotient μ`. -/
def proj : Quotient (splitSetoid μ i) → Quotient μ :=
  Quotient.lift (fun j => blk μ j) (fun a b h => Quotient.sound (Setoid.inf_iff_and.mp h).1)

lemma proj_blk (j : Fin n) : proj μ i (blk (splitSetoid μ i) j) = blk μ j := rfl

lemma blockSet_split_self : blockSet (splitSetoid μ i) (blk (splitSetoid μ i) i) = {i} := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨_, h⟩
    exact h.mpr rfl
  · rintro rfl
    exact ⟨rfl, Iff.rfl⟩

lemma blockSet_split_ne (j : Fin n) (hj : j ≠ i) :
    blockSet (splitSetoid μ i) (blk (splitSetoid μ i) j) = (blockSet μ (blk μ j)).erase i := by
  ext k
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [blk_split_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hk => hj (h2.mp hk), h1⟩
  · rintro ⟨hk, h1⟩
    exact ⟨h1, ⟨fun h => absurd h hk, fun h => absurd h hj⟩⟩

lemma tauOf_split_self (σ : Inp n q) :
    tauOf (splitSetoid μ i) σ (blk (splitSetoid μ i) i) = σ i := by
  simp only [tauOf, blockSet_split_self, Finset.sum_singleton]

lemma tauOf_split_ne (σ : Inp n q) (hσ : σ i = 0) (j : Fin n) (hj : j ≠ i) :
    tauOf (splitSetoid μ i) σ (blk (splitSetoid μ i) j) = tauOf μ σ (blk μ j) := by
  simp only [tauOf, blockSet_split_ne μ i j hj]
  exact Finset.sum_erase _ hσ

/-- `τ₂ ↦ τ₁`: the value of the highlighted block moves to `B \ {i}`, and `{i} ↦ 0`. -/
noncomputable def fmap (τ : Quotient μ → ZMod q) : Quotient (splitSetoid μ i) → ZMod q :=
  fun b => if b = blk (splitSetoid μ i) i then 0 else τ (proj μ i b)

lemma tau_equiv (hB : ∃ j0, j0 ≠ i ∧ blk μ j0 = blk μ i) (σ : Inp n q)
    (τ : Quotient μ → ZMod q) :
    tauOf (splitSetoid μ i) σ = fmap μ i τ ↔ (tauOf μ σ = τ ∧ σ i = 0) := by
  constructor
  · intro h
    have hσi : σ i = 0 := by
      have := congrFun h (blk _ i)
      rw [tauOf_split_self, fmap, if_pos rfl] at this
      exact this
    refine ⟨?_, hσi⟩
    funext c
    induction c using Quotient.inductionOn with
    | h j =>
      obtain ⟨j', hj', hj'b⟩ : ∃ j', j' ≠ i ∧ blk μ j' = blk μ j := by
        by_cases hj : j = i
        · obtain ⟨j0, hj0, hj0b⟩ := hB
          exact ⟨j0, hj0, by rw [hj0b, hj]⟩
        · exact ⟨j, hj, rfl⟩
      have := congrFun h (blk _ j')
      rw [tauOf_split_ne μ i σ hσi j' hj', fmap, if_neg (blk_split_ne μ i j' hj'), proj_blk] at this
      rw [hj'b] at this
      exact this
  · rintro ⟨h, hσi⟩
    funext b
    induction b using Quotient.inductionOn with
    | h j =>
      by_cases hj : j = i
      · subst hj
        rw [tauOf_split_self, fmap, if_pos rfl, hσi]
      · rw [tauOf_split_ne μ i σ hσi j hj, fmap, if_neg (blk_split_ne μ i j hj), proj_blk, h]

lemma fmap_inj (hB : ∃ j0, j0 ≠ i ∧ blk μ j0 = blk μ i) :
    Function.Injective (fmap (q := q) μ i) := by
  intro τ τ' h
  funext c
  induction c using Quotient.inductionOn with
  | h j =>
    obtain ⟨j', hj', hj'b⟩ : ∃ j', j' ≠ i ∧ blk μ j' = blk μ j := by
      by_cases hj : j = i
      · obtain ⟨j0, hj0, hj0b⟩ := hB
        exact ⟨j0, hj0, by rw [hj0b, hj]⟩
      · exact ⟨j, hj, rfl⟩
    have := congrFun h (blk _ j')
    simp only [fmap, if_neg (blk_split_ne μ i j' hj'), proj_blk] at this
    rw [hj'b] at this
    exact this

end Split


/-! ### The `S_n`-action on highlighted partitions -/

section Orbit

lemma permHPart_mul (π τ : Equiv.Perm (Fin n)) (h : HPart n) :
    permHPart (π * τ) h = permHPart π (permHPart τ h) := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
  · simp only [Finset.map_map]
    rfl

lemma permHPart_splitOff (π : Equiv.Perm (Fin n)) (h : HPart n) (i : Fin n) :
    permHPart π (splitOff h i) = splitOff (permHPart π h) (π i) := by
  unfold permHPart permPart splitOff splitSetoid
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Setoid.inf_iff_and, Setoid.ker_def]
    have hx : (π.symm x = i) ↔ (x = π i) := Equiv.symm_apply_eq π
    have hy : (π.symm y = i) ↔ (y = π i) := Equiv.symm_apply_eq π
    simp only [decide_eq_decide, hx, hy]
  · simp only [Finset.map_erase]
    rfl

lemma mem_block_iff (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2)
    (y : Fin n) : y ∈ h.2 ↔ h.1 y i := by
  obtain ⟨b, hb⟩ := hhl
  rw [hb] at hi ⊢
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [← hi, blk, blk, Quotient.eq]

lemma permHPart_swap_fix (h : HPart n) (hhl : IsHighlighted h) (a b : Fin n)
    (ha : a ∈ h.2) (hb : b ∈ h.2) : permHPart (Equiv.swap a b) h = h := by
  have hrel : ∀ x, h.1 (Equiv.swap a b x) x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_left]
      exact ((mem_block_iff h hhl x ha b).mp hb)
    by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_right]
      exact ((mem_block_iff h hhl x hb a).mp ha)
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel, Equiv.symm_swap]
    constructor
    · intro hxy
      exact h.1.trans (h.1.symm (hrel x)) (h.1.trans hxy (hrel y))
    · intro hxy
      exact h.1.trans (hrel x) (h.1.trans hxy (h.1.symm (hrel y)))
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxa : x = a
      · subst hxa
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      exact hx
    · intro hy
      refine ⟨Equiv.swap a b y, ?_, Equiv.swap_apply_self _ _ _⟩
      by_cases hya : y = a
      · subst hya
        rw [Equiv.swap_apply_left]
        exact hb
      by_cases hyb : y = b
      · subst hyb
        rw [Equiv.swap_apply_right]
        exact ha
      rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
      exact hy

lemma permHPart_one (h : HPart n) : permHPart 1 h = h := by
  unfold permHPart permPart
  refine Prod.ext ?_ ?_
  · ext x y
    simp only [Setoid.comap_rel]
    rfl
  · ext y
    simp only [Finset.mem_map_equiv]
    rfl

lemma mem_horbit {h μ : HPart n} : μ ∈ horbit h ↔ ∃ π : Equiv.Perm (Fin n), permHPart π h = μ := by
  simp [horbit]

lemma isHighlighted_perm (π : Equiv.Perm (Fin n)) (h : HPart n) (hhl : IsHighlighted h) :
    IsHighlighted (permHPart π h) := by
  obtain ⟨b, hb⟩ := hhl
  induction b using Quotient.inductionOn with
  | h j =>
    refine ⟨blk (permPart π h.1) (π j), ?_⟩
    unfold permHPart
    rw [hb]
    ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
      Finset.mem_univ, true_and, blk, Quotient.eq]
    unfold permPart
    rw [Setoid.comap_rel, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hx
    · intro hy
      exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩

lemma card_perm (π : Equiv.Perm (Fin n)) (h : HPart n) : (permHPart π h).2.card = h.2.card := by
  simp [permHPart]

/-- Splitting a member of the orbit of `μ₂` lands in the orbit of `μ₁`. -/
lemma splitOff_mem_horbit (μ₂ : HPart n) (i : Fin n) (hhl : IsHighlighted μ₂) (hi : i ∈ μ₂.2)
    (μ : HPart n) (hμ : μ ∈ horbit μ₂) (i' : Fin n) (hi' : i' ∈ μ.2) :
    splitOff μ i' ∈ horbit (splitOff μ₂ i) := by
  obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
  simp only [permHPart, Finset.mem_map, Equiv.coe_toEmbedding] at hi'
  obtain ⟨j, hj, rfl⟩ := hi'
  rw [mem_horbit]
  refine ⟨π * Equiv.swap i j, ?_⟩
  rw [permHPart_mul, permHPart_splitOff (Equiv.swap i j), Equiv.swap_apply_left,
    permHPart_swap_fix μ₂ hhl i j hi hj, permHPart_splitOff]

/-- The split relation recovers the partition. -/
lemma rel_iff_split (h : HPart n) (hhl : IsHighlighted h) (i : Fin n) (hi : i ∈ h.2) (x y : Fin n) :
    h.1 x y ↔ (splitSetoid h.1 i x y ∨ (x = i ∧ y ∈ h.2) ∨ (y = i ∧ x ∈ h.2)) := by
  have hB := mem_block_iff h hhl i hi
  unfold splitSetoid
  rw [Setoid.inf_iff_and, Setoid.ker_def]
  constructor
  · intro hxy
    by_cases hx : x = i
    · by_cases hy : y = i
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
      · right; left
        subst hx
        exact ⟨rfl, (hB y).mpr (h.1.symm hxy)⟩
    · by_cases hy : y = i
      · right; right
        subst hy
        exact ⟨rfl, (hB x).mpr hxy⟩
      · left
        exact ⟨hxy, by simp [hx, hy]⟩
  · rintro (⟨hxy, _⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩)
    · exact hxy
    · exact h.1.symm ((hB y).mp hy)
    · exact (hB x).mp hx

lemma splitOff_inj (μ μ' : HPart n) (hhl : IsHighlighted μ) (hhl' : IsHighlighted μ')
    (i : Fin n) (hi : i ∈ μ.2) (hi' : i ∈ μ'.2) (heq : splitOff μ i = splitOff μ' i) : μ = μ' := by
  simp only [splitOff, Prod.mk.injEq] at heq
  obtain ⟨h1, h2⟩ := heq
  have hB : μ.2 = μ'.2 := by
    rw [← Finset.insert_erase hi, ← Finset.insert_erase hi', h2]
  refine Prod.ext ?_ hB
  ext x y
  rw [rel_iff_split μ hhl i hi, rel_iff_split μ' hhl' i hi', h1, hB]

end Orbit


/-! ### Analytic part -/

/-- The core of Claim 6.4, for an arbitrary pair of collections. -/
lemma split_sum_le (h h1 : HPart n) (i : Fin n) (hhl : IsHighlighted h) (hcard : 2 ≤ h.2.card)
    (hi : i ∈ h.2) (heq : h1 = splitOff h i) (α : Inp n q → ℂ) :
    ∑ τ2 : Quotient h.1 → ZMod q,
        ‖∑ σ ∈ SsetL h.1 {S | S ∉ hlL h ∧ insert i S ∈ hlL h} τ2, α σ‖ ^ 2 ≤
      ∑ τ1 : Quotient h1.1 → ZMod q, ‖∑ σ ∈ SsetL h1.1 (hlL h1) τ1, α σ‖ ^ 2 := by
  subst heq
  obtain ⟨b, hb⟩ := hhl
  have hB : ∃ j0, j0 ≠ i ∧ blk h.1 j0 = blk h.1 i := by
    obtain ⟨j0, hj0, hne⟩ := Finset.exists_mem_ne (by omega : 1 < h.2.card) i
    refine ⟨j0, hne, ?_⟩
    have h1 : j0 ∈ blockSet h.1 b := hb ▸ hj0
    have h2 : i ∈ blockSet h.1 b := hb ▸ hi
    simp only [blockSet, Finset.mem_filter] at h1 h2
    rw [h1.2, h2.2]
  have hset : ∀ τ2 : Quotient h.1 → ZMod q,
      SsetL h.1 {S | S ∉ hlL h ∧ insert i S ∈ hlL h} τ2 =
        SsetL (splitSetoid h.1 i) (hlL (splitOff h i)) (fmap h.1 i τ2) := by
    intro τ2
    ext σ
    simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [tau_equiv h.1 i hB σ τ2]
    simp only [hlL, splitOff, Set.mem_setOf_eq]
    have hsupp : σ i = 0 ↔ i ∉ supp σ := by simp [supp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hni : i ∉ supp σ := by
        intro hmem
        apply h2
        intro x hx
        have := h3 hx
        rw [Finset.mem_insert] at this
        rcases this with h | h
        · rw [h]
          exact hmem
        · exact h
      refine ⟨⟨h1, hsupp.mpr hni⟩, ?_⟩
      intro x hx
      rw [Finset.mem_erase] at hx
      have := h3 hx.2
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact absurd h hx.1
      · exact h
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_, ?_⟩
      · intro hsub
        exact (hsupp.mp h2) (hsub hi)
      · intro x hx
        rw [Finset.mem_insert]
        by_cases hxi : x = i
        · left
          exact hxi
        · right
          exact h3 (Finset.mem_erase.mpr ⟨hxi, hx⟩)
  calc ∑ τ2 : Quotient h.1 → ZMod q,
        ‖∑ σ ∈ SsetL h.1 {S | S ∉ hlL h ∧ insert i S ∈ hlL h} τ2, α σ‖ ^ 2
      = ∑ τ2 : Quotient h.1 → ZMod q, ‖∑ σ ∈ SsetL (splitSetoid h.1 i) (hlL (splitOff h i))
          (fmap h.1 i τ2), α σ‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun τ2 _ => ?_)
        rw [hset τ2]
    _ = ∑ τ1 ∈ Finset.univ.image (fmap (q := q) h.1 i),
          ‖∑ σ ∈ SsetL (splitSetoid h.1 i) (hlL (splitOff h i)) τ1, α σ‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ hxy => fmap_inj h.1 i hB hxy)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)

lemma knowOpT_apply_ne {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) (μ : M)
    (φ : EuclideanSpace ℂ (Inp n q)) (j : I) (hj : P.typ j ≠ μ) :
    app (P.knowOpT L μ) φ j = 0 := by
  rw [app_apply]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hkx : (P.knowOpT L μ) j x = ∑ y, P.UpsT μ j y * fourierProj (q := q) (L μ) y x := rfl
  rw [hkx, Finset.sum_eq_zero, zero_mul]
  intro y _
  rw [HiddenProblem.UpsT, if_neg (fun h => hj h.1), zero_mul]

/-- The blocks `Y_μ` are orthogonal: `‖Υ^△ϕ‖² = Σ_μ p_μ ‖Υ^△_μ ϕ‖²`. -/
lemma norm_knowOp_sq {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (hP : ∀ j, 0 ≤ P.prob j) (L : M → Set (Finset (Fin n)))
    (φ : EuclideanSpace ℂ (Inp n q)) :
    ‖app (P.knowOp L) φ‖ ^ 2 = ∑ μ, P.typeProb μ * ‖app (P.knowOpT L μ) φ‖ ^ 2 := by
  have hcoord : ∀ j, app (P.knowOp L) φ j =
      ((Real.sqrt (P.typeProb (P.typ j)) : ℝ) : ℂ) * app (P.knowOpT L (P.typ j)) φ j := by
    intro j
    unfold HiddenProblem.knowOp
    rw [app_sum_smul_mat]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (P.typ j)]
    · intro μ _ hμ
      rw [knowOpT_apply_ne P L μ φ j (Ne.symm hμ), mul_zero]
    · simp
  have htp : ∀ μ, 0 ≤ P.typeProb μ := fun μ =>
    Finset.sum_nonneg (fun j _ => by split_ifs <;> simp [hP j])
  rw [norm_sq_eq]
  simp only [hcoord, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (htp _)]
  simp only [norm_sq_eq (app (P.knowOpT L _) φ), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (P.typ j)]
  · intro μ _ hμ
    rw [knowOpT_apply_ne P L μ φ j (Ne.symm hμ), norm_zero]
    ring
  · simp

lemma norm_psiDel_sq {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (L : M → Set (Finset (Fin n))) {W : Type*} [Fintype W]
    [DecidableEq W] (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app (P.psiDel (W := W) L) ψ‖ ^ 2 = ∑ a : Reg n q W,
      ‖app (P.knowOp (Ldel L a.1.1)) (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 := by
  have hco : ∀ (j : I) (a : Reg n q W), app (P.psiDel (W := W) L) ψ (j, a) =
      app (P.knowOp (Ldel L a.1.1)) (WithLp.toLp 2 (fun x => ψ (x, a))) j := by
    intro j a
    rw [app_apply, app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp [HiddenProblem.psiDel]
    · intro a' _ ha'
      simp [HiddenProblem.psiDel, Ne.symm ha']
    · simp
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq]
  simp only [hco]

lemma norm_liftA_sq {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix κ ι ℂ) {W : Type*}
    [Fintype W] [DecidableEq W] (ψ : EuclideanSpace ℂ (ι × Reg n q W)) :
    ‖app (liftA K) ψ‖ ^ 2 = ∑ a : Reg n q W, ‖app K (WithLp.toLp 2 (fun x => ψ (x, a)))‖ ^ 2 := by
  have hco : ∀ (j : κ) (a : Reg n q W), app (liftA K) ψ (j, a) =
      app K (WithLp.toLp 2 (fun x => ψ (x, a))) j := by
    intro j a
    rw [app_apply, app_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single a]
    · simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]
    · intro a' _ ha'
      simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm ha']
    · simp
  rw [norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [norm_sq_eq]
  simp only [hco]

lemma typeProb_hlUniform (Mc : Finset (HPart n)) (μ : Mc) :
    (hlUniform (q := q) Mc).typeProb μ = 1 / (Mc.card : ℝ) := by
  have hq : (0 : ℝ) < q := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  simp only [HiddenProblem.typeProb, hlUniform, hlProblem, relaxedProblem]
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ]
  · simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Fintype.card_fun, ZMod.card]
    have hqn : (0 : ℝ) < (q : ℝ) ^ numBlocks μ.1.1 := pow_pos hq _
    unfold numBlocks at hqn ⊢
    push_cast
    field_simp
  · intro b _ hb
    simp [hb]
  · simp

lemma prob_hlUniform_nonneg (Mc : Finset (HPart n)) :
    ∀ j, 0 ≤ (hlUniform (q := q) Mc).prob j := by
  intro j
  simp only [hlUniform, hlProblem, relaxedProblem]
  positivity

end KD66

open KD66 in
/-- **Lemma 6.6** (arXiv:2604.05133v2, p. 37). -/
theorem solution {n q : ℕ} [NeZero q] (μ₂ μ₁ : HPart n) (i : Fin n)
    (hhl : IsHighlighted μ₂) (hs : IsSplitOff μ₂ μ₁ i) {W : Type*} [Fintype W] [DecidableEq W]
    (ψ : EuclideanSpace ℂ (Inp n q × Reg n q W)) :
    ‖app ((hlUniform (q := q) (horbit μ₂)).psiDel (W := W) (hlKS (horbit μ₂))) ψ‖ ≤
      Real.sqrt ((horbit μ₁).card / (horbit μ₂).card) *
        ‖app (liftA ((hlUniform (q := q) (horbit μ₁)).knowOp (hlKS (horbit μ₁)))) ψ‖ := by
  obtain ⟨hcard, hi, rfl⟩ := hs
  -- both orbits are nonempty
  have hmem2 : μ₂ ∈ horbit μ₂ := mem_horbit.mpr ⟨1, permHPart_one _⟩
  have hmem1 : splitOff μ₂ i ∈ horbit (splitOff μ₂ i) := mem_horbit.mpr ⟨1, permHPart_one _⟩
  have hc2 : (0 : ℝ) < (horbit μ₂).card := by exact_mod_cast Finset.card_pos.mpr ⟨_, hmem2⟩
  have hc1 : (0 : ℝ) < (horbit (splitOff μ₂ i)).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨_, hmem1⟩
  -- members of the orbit of `μ₂` are highlighted with a block of size `≥ 2`
  have horb : ∀ μ ∈ horbit μ₂, IsHighlighted μ ∧ 2 ≤ μ.2.card := by
    intro μ hμ
    obtain ⟨π, rfl⟩ := mem_horbit.mp hμ
    exact ⟨isHighlighted_perm π μ₂ hhl, by rw [card_perm]; exact hcard⟩
  -- the per-type inequality (Claim 6.4 across the two collections)
  have hT : ∀ (i' : Fin n) (μ : horbit μ₂) (hi' : i' ∈ μ.1.2) (φ : EuclideanSpace ℂ (Inp n q)),
      ‖app ((hlUniform (q := q) (horbit μ₂)).knowOpT (Ldel (hlKS (horbit μ₂)) i') μ) φ‖ ^ 2 ≤
        ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOpT (hlKS (horbit (splitOff μ₂ i)))
          ⟨splitOff μ.1 i', splitOff_mem_horbit μ₂ i hhl hi μ.1 μ.2 i' hi'⟩) φ‖ ^ 2 := by
    intro i' μ hi' φ
    rw [fourier_expand φ]
    rw [show hlUniform (q := q) (horbit μ₂) = relaxedProblem (q := q)
        (fun μ : horbit μ₂ => μ.1.1) (fun _ => 1 / ((horbit μ₂).card : ℝ))
        (fun μ ρ => μ.1.2 = ρ) from rfl,
      show hlUniform (q := q) (horbit (splitOff μ₂ i)) = relaxedProblem (q := q)
        (fun μ : horbit (splitOff μ₂ i) => μ.1.1)
        (fun _ => 1 / ((horbit (splitOff μ₂ i)).card : ℝ)) (fun μ ρ => μ.1.2 = ρ) from rfl]
    rw [norm_knowOpT (q := q) _ _ _ μ (by positivity), norm_knowOpT (q := q) _ _ _ _ (by positivity)]
    exact split_sum_le μ.1 (splitOff μ.1 i') i' (horb μ.1 μ.2).1 (horb μ.1 μ.2).2 hi' rfl _
  -- the per-slice inequality (6.3)
  have hslice : ∀ (i' : Fin n) (φ : EuclideanSpace ℂ (Inp n q)),
      ‖app ((hlUniform (q := q) (horbit μ₂)).knowOp (Ldel (hlKS (horbit μ₂)) i')) φ‖ ^ 2 ≤
        ((horbit (splitOff μ₂ i)).card / (horbit μ₂).card) *
          ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOp
            (hlKS (horbit (splitOff μ₂ i)))) φ‖ ^ 2 := by
    intro i' φ
    rw [norm_knowOp_sq _ (prob_hlUniform_nonneg _), norm_knowOp_sq _ (prob_hlUniform_nonneg _)]
    simp only [typeProb_hlUniform]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    -- the sums over the two orbits
    set f2 : horbit μ₂ → ℝ := fun μ =>
      ‖app ((hlUniform (q := q) (horbit μ₂)).knowOpT (Ldel (hlKS (horbit μ₂)) i') μ) φ‖ ^ 2
      with hf2
    set g : HPart n → ℝ := fun x => if hx : x ∈ horbit (splitOff μ₂ i) then
      ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOpT
        (hlKS (horbit (splitOff μ₂ i))) ⟨x, hx⟩) φ‖ ^ 2 else 0 with hg
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      simp only [hg]
      split_ifs <;> positivity
    have hf2le : ∀ μ : horbit μ₂, f2 μ ≤ if i' ∈ μ.1.2 then g (splitOff μ.1 i') else 0 := by
      intro μ
      by_cases hi' : i' ∈ μ.1.2
      · rw [if_pos hi']
        have hx := splitOff_mem_horbit μ₂ i hhl hi μ.1 μ.2 i' hi'
        simp only [hg, dif_pos hx, hf2]
        exact hT i' μ hi' φ
      · rw [if_neg hi']
        -- `L^{∂i'}_μ = ∅`
        simp only [hf2]
        rw [fourier_expand φ]
        rw [show hlUniform (q := q) (horbit μ₂) = relaxedProblem (q := q)
          (fun μ : horbit μ₂ => μ.1.1) (fun _ => 1 / ((horbit μ₂).card : ℝ))
          (fun μ ρ => μ.1.2 = ρ) from rfl]
        rw [norm_knowOpT (q := q) _ _ _ μ (by positivity)]
        apply le_of_eq
        refine Finset.sum_eq_zero (fun τ _ => ?_)
        have hempty : SsetL μ.1.1 (Ldel (hlKS (horbit μ₂)) i' μ) τ = ∅ := by
          ext σ
          simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro _ hS
          simp only [Ldel, hlKS, hlL, Set.mem_setOf_eq] at hS
          apply hS.1
          intro x hx
          have := hS.2 hx
          rw [Finset.mem_insert] at this
          rcases this with h | h
          · exact absurd (h ▸ hx) hi'
          · exact h
        rw [hempty, Finset.sum_empty, norm_zero]
        norm_num
    have hsum : ∑ μ : horbit μ₂, f2 μ ≤ ∑ μ' : horbit (splitOff μ₂ i),
        ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOpT
          (hlKS (horbit (splitOff μ₂ i))) μ') φ‖ ^ 2 := by
      calc ∑ μ : horbit μ₂, f2 μ
          ≤ ∑ μ : horbit μ₂, (if i' ∈ μ.1.2 then g (splitOff μ.1 i') else 0) :=
            Finset.sum_le_sum (fun μ _ => hf2le μ)
        _ = ∑ μ ∈ Finset.univ.filter (fun μ : horbit μ₂ => i' ∈ μ.1.2), g (splitOff μ.1 i') := by
            rw [Finset.sum_filter]
        _ = ∑ x ∈ (Finset.univ.filter (fun μ : horbit μ₂ => i' ∈ μ.1.2)).image
              (fun μ : horbit μ₂ => splitOff μ.1 i'), g x := by
            rw [Finset.sum_image]
            intro x hx y hy hxy
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
            exact Subtype.ext (splitOff_inj x.1 y.1 (horb x.1 x.2).1 (horb y.1 y.2).1 i' hx hy hxy)
        _ ≤ ∑ x ∈ horbit (splitOff μ₂ i), g x := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hg0 x)
            intro x hx
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            obtain ⟨μ, hμ, rfl⟩ := hx
            exact splitOff_mem_horbit μ₂ i hhl hi μ.1 μ.2 i' hμ
        _ = ∑ μ' : horbit (splitOff μ₂ i),
              ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOpT
                (hlKS (horbit (splitOff μ₂ i))) μ') φ‖ ^ 2 := by
            rw [← Finset.sum_coe_sort]
            refine Finset.sum_congr rfl (fun μ' _ => ?_)
            simp only [hg, dif_pos μ'.2]
    calc 1 / ((horbit μ₂).card : ℝ) * ∑ μ : horbit μ₂, f2 μ
        ≤ 1 / ((horbit μ₂).card : ℝ) * ∑ μ' : horbit (splitOff μ₂ i),
          ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOpT
            (hlKS (horbit (splitOff μ₂ i))) μ') φ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((horbit (splitOff μ₂ i)).card / (horbit μ₂).card) *
          (1 / ((horbit (splitOff μ₂ i)).card : ℝ) * ∑ μ' : horbit (splitOff μ₂ i),
          ‖app ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOpT
            (hlKS (horbit (splitOff μ₂ i))) μ') φ‖ ^ 2) := by
          field_simp
  -- assemble over the slices of `ψ`
  have hsq : ‖app ((hlUniform (q := q) (horbit μ₂)).psiDel (W := W) (hlKS (horbit μ₂))) ψ‖ ^ 2 ≤
      ((horbit (splitOff μ₂ i)).card / (horbit μ₂).card) *
        ‖app (liftA ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOp
          (hlKS (horbit (splitOff μ₂ i))))) ψ‖ ^ 2 := by
    rw [norm_psiDel_sq, norm_liftA_sq, Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hslice a.1.1 _)
  have hc : (0 : ℝ) ≤ (horbit (splitOff μ₂ i)).card / (horbit μ₂).card := by positivity
  have hrhs : (Real.sqrt ((horbit (splitOff μ₂ i)).card / (horbit μ₂).card) *
      ‖app (liftA ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOp
        (hlKS (horbit (splitOff μ₂ i))))) ψ‖) ^ 2 =
      ((horbit (splitOff μ₂ i)).card / (horbit μ₂).card) *
        ‖app (liftA ((hlUniform (q := q) (horbit (splitOff μ₂ i))).knowOp
          (hlKS (horbit (splitOff μ₂ i))))) ψ‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc]
  rw [← hrhs] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
