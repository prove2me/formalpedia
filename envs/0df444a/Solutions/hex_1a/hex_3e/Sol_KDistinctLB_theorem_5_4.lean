-- Prove2me | solution 1 for KDistinctLB.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:25:42.235245+00:00
-- url     : https://prove2.me/submissions/9072a2cf-901c-4916-86d1-a373d2c5b2aa

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Theorems.hex_23.hex_a0.Thm_KDistinctLB_lemma_5_3

open Classical

open KDistinctLB

namespace KD54

variable {n q : ℕ} [NeZero q]

/-! ### Fourier preliminaries -/

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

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

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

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

lemma coef_vanish (t : ℕ) (φ : EuclideanSpace ℂ (Inp n q)) (hφ : φ ∈ Xle n q t) (σ' : Inp n q)
    (hσ' : t < (supp σ').card) : ∑ y, star (KDistinctLB.fourier σ' y) * φ y = 0 := by
  induction hφ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨σ, hσ, rfl⟩ := hv
    have hne : σ' ≠ σ := by
      intro h
      rw [h] at hσ'
      omega
    have hterm : ∀ y, star (KDistinctLB.fourier σ' y) * KDistinctLB.fourier σ y =
        star ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ * ((Real.sqrt ((q : ℝ) ^ n) : ℂ))⁻¹ *
          (star (zeta q (∑ k, σ' k * y k)) * zeta q (∑ k, σ k * y k)) := by
      intro y
      simp only [KDistinctLB.fourier, PiLp.toLp_apply, star_mul']
      ring
    simp only [hterm, ← Finset.mul_sum, char_orth, if_neg hne, mul_zero]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have : ∑ y, star (KDistinctLB.fourier σ' y) * (c * x y) =
        c * ∑ y, star (KDistinctLB.fourier σ' y) * x y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    rw [this, hx, mul_zero]

lemma Mrho_contr {M I R : Type*} [Fintype M] [Fintype I] [Fintype R]
    (P : HiddenProblem n q M I R) (ρ : R) (v : EuclideanSpace ℂ I) :
    ‖app (P.Mrho ρ) v‖ ≤ ‖v‖ := by
  have h : ∀ j, ‖app (P.Mrho ρ) v j‖ ≤ ‖v j‖ := by
    intro j
    rw [app_apply]
    simp only [HiddenProblem.Mrho, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      split_ifs <;> simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · simp
  have h2 : ‖app (P.Mrho ρ) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]
    exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp h2


/-! ### Permutations of partitions -/

lemma mem_orbit {μ ν : Setoid (Fin n)} : ν ∈ orbit μ ↔ ∃ π : Equiv.Perm (Fin n), permPart π μ = ν := by
  simp [orbit]

lemma permPart_mul (π τ : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    permPart (π * τ) μ = permPart π (permPart τ μ) := by
  unfold permPart
  ext x y
  simp only [Setoid.comap_rel, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma blockSet_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (j : Fin n) :
    blockSet (permPart π μ) (blk (permPart π μ) (π j)) = (blockSet μ (blk μ j)).map π.toEmbedding := by
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, blockSet, Finset.mem_filter,
    Finset.mem_univ, true_and, blk, Quotient.eq]
  unfold permPart
  rw [Setoid.comap_rel, Equiv.symm_apply_apply]
  constructor
  · intro hy
    exact ⟨π.symm y, hy, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Equiv.symm_apply_apply]
    exact hx

lemma numBlocks_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (ℓ : ℕ) :
    numBlocksOfSize μ ℓ ≤ numBlocksOfSize (permPart π μ) ℓ := by
  unfold numBlocksOfSize
  refine Finset.card_le_card_of_injOn (fun B => blk (permPart π μ) (π (Quotient.out B))) ?_ ?_
  · intro B hB
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    unfold blockSize at hB ⊢
    rw [blockSet_perm, Finset.card_map, blk, Quotient.out_eq]
    exact hB
  · intro B _ B' _ hBB
    have h1 : permPart π μ (π (Quotient.out B)) (π (Quotient.out B')) := Quotient.exact hBB
    unfold permPart at h1
    rw [Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
    rw [← Quotient.out_eq B, ← Quotient.out_eq B']
    exact Quotient.sound h1

noncomputable def singletons (μ : Setoid (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun b => blockSet μ (blk μ b) = {b}

lemma mem_singletons (μ : Setoid (Fin n)) (b : Fin n) :
    b ∈ singletons μ ↔ blockSet μ (blk μ b) = {b} := by
  simp [singletons]

lemma singleton_rel (μ : Setoid (Fin n)) (b : Fin n) (hb : b ∈ singletons μ) (y : Fin n) :
    μ y b ↔ y = b := by
  rw [mem_singletons] at hb
  have : y ∈ blockSet μ (blk μ b) ↔ y ∈ ({b} : Finset (Fin n)) := by rw [hb]
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    blk, Quotient.eq] at this
  exact this

lemma card_singletons (μ : Setoid (Fin n)) : (singletons μ).card = numBlocksOfSize μ 1 := by
  unfold numBlocksOfSize
  refine Finset.card_bij (fun b _ => blk μ b) ?_ ?_ ?_
  · intro b hb
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold blockSize
    rw [(mem_singletons μ b).mp hb, Finset.card_singleton]
  · intro b hb b' hb' h
    exact ((singleton_rel μ b hb b').mp (Quotient.eq.mp h.symm)).symm
  · intro B hB
    have hB2 : (blockSet μ B).card = 1 := (Finset.mem_filter.mp hB).2
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hB2
    have hbB : b ∈ blockSet μ B := by rw [hb]; exact Finset.mem_singleton_self b
    have hbB2 : blk μ b = B := (Finset.mem_filter.mp hbB).2
    refine ⟨b, ?_, hbB2⟩
    rw [mem_singletons, hbB2, hb]


/-! ### Permuted indices -/

/-- The index type of the relaxed register `Y` of `kEqOrbit k μ₀`. -/
abbrev PI (μ₀ : Setoid (Fin n)) (q : ℕ) : Type :=
  RelaxedIdx (fun μ : orbit μ₀ => (id μ.1 : Setoid (Fin n))) q

lemma orbit_perm_mem (μ₀ : Setoid (Fin n)) (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n))
    (hμ : μ ∈ orbit μ₀) : permPart π μ ∈ orbit μ₀ := by
  obtain ⟨σ, rfl⟩ := mem_orbit.mp hμ
  exact mem_orbit.mpr ⟨π * σ, permPart_mul π σ μ₀⟩

lemma perm_rel (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x y : Fin n) :
    (permPart π μ) x y ↔ μ (π.symm x) (π.symm y) := by
  unfold permPart
  rw [Setoid.comap_rel]

lemma blk_perm_iff (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x y : Fin n) :
    blk (permPart π μ) x = blk (permPart π μ) y ↔ blk μ (π.symm x) = blk μ (π.symm y) := by
  constructor
  · intro h
    exact Quotient.sound ((perm_rel π μ x y).mp (Quotient.exact h))
  · intro h
    exact Quotient.sound ((perm_rel π μ x y).mpr (Quotient.exact h))

/-- The bijection of blocks induced by `π`. -/
noncomputable def qE (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) :
    Quotient (permPart π μ) ≃ Quotient μ :=
  Quotient.congr π.symm (fun x y => perm_rel π μ x y)

lemma qE_blk (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (x : Fin n) :
    qE π μ (blk (permPart π μ) x) = blk μ (π.symm x) := rfl

/-- The index `π(μ, τ) = (π(μ), τ ∘ π⁻¹)`. -/
noncomputable def permIdx (μ₀ : Setoid (Fin n)) (π : Equiv.Perm (Fin n)) (p : PI μ₀ q) :
    PI μ₀ q :=
  ⟨⟨permPart π p.1.1, orbit_perm_mem μ₀ π p.1.1 p.1.2⟩, fun B => p.2 (qE π p.1.1 B)⟩

/-- The value `τ(B_x)` of `τ` on the block of `x`. -/
def tt (μ₀ : Setoid (Fin n)) (p : PI μ₀ q) (x : Fin n) : ZMod q := p.2 (blk p.1.1 x)

lemma tt_perm (μ₀ : Setoid (Fin n)) (π : Equiv.Perm (Fin n)) (p : PI μ₀ q) (x : Fin n) :
    tt μ₀ (permIdx μ₀ π p) x = tt μ₀ p (π.symm x) := rfl

lemma permIdx_inj (μ₀ : Setoid (Fin n)) (π : Equiv.Perm (Fin n)) (p₁ p₂ : PI μ₀ q)
    (h : permIdx μ₀ π p₁ = permIdx μ₀ π p₂) : p₁ = p₂ := by
  obtain ⟨⟨μ₁, hμ₁⟩, τ₁⟩ := p₁
  obtain ⟨⟨μ₂, hμ₂⟩, τ₂⟩ := p₂
  have h1 : permPart π μ₁ = permPart π μ₂ := congrArg (fun r => r.1.1) h
  have hμ : μ₁ = μ₂ := by
    ext x y
    have := congrArg (fun r : Setoid (Fin n) => r (π x) (π y)) h1
    simp only [perm_rel, Equiv.symm_apply_apply] at this
    exact Iff.of_eq this
  subst hμ
  have h2 := (Sigma.mk.inj_iff.mp h).2
  have h3 : (fun B => τ₁ (qE π μ₁ B)) = (fun B => τ₂ (qE π μ₁ B)) := eq_of_heq h2
  have hτ : τ₁ = τ₂ := by
    funext B
    have := congrFun h3 ((qE π μ₁).symm B)
    simpa using this
  subst hτ
  rfl

lemma suppB_perm_le (μ₀ : Setoid (Fin n)) (π : Equiv.Perm (Fin n)) (p : PI μ₀ q) :
    (suppB (id (permIdx μ₀ π p).1.1) (permIdx μ₀ π p).2).card ≤
      (suppB (id p.1.1) p.2).card := by
  refine Finset.card_le_card_of_injOn (fun B => qE π p.1.1 B) ?_ ?_
  · intro B hB
    simp only [suppB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB ⊢
    exact hB
  · intro B _ B' _ h
    exact (qE π p.1.1).injective h

/-! ### Membership in `S⁻[μ, τ]` -/

lemma memS_iff (μ₀ : Setoid (Fin n)) (k : ℕ) (p : PI μ₀ q) (σ : Inp n q) :
    σ ∈ SsetL (id p.1.1) (Lminus (kEqKS k (orbit μ₀)) p.1) p.2 ↔
      ∀ x, (∑ i ∈ blockSet p.1.1 (blk p.1.1 x), σ i) = tt μ₀ p x ∧
        ((supp σ).filter (fun i => blk p.1.1 i = blk p.1.1 x)).card < k := by
  simp only [SsetL, Finset.mem_filter, Finset.mem_univ, true_and, Lminus, kEqKS,
    Set.mem_compl_iff, kEqL, Set.mem_setOf_eq, id]
  constructor
  · rintro ⟨h1, h2⟩ x
    refine ⟨?_, ?_⟩
    · have := congrFun h1 (blk p.1.1 x)
      simpa [tauOf, tt] using this
    · by_contra hc
      push Not at hc
      exact h2 ⟨blk p.1.1 x, hc⟩
  · intro h
    refine ⟨?_, ?_⟩
    · funext B
      obtain ⟨x, rfl⟩ := Quotient.exists_rep B
      exact (h x).1
    · rintro ⟨B, hB⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep B
      have h2 := (h x).2
      exact absurd hB (not_le.mpr h2)

lemma filter_perm (π : Equiv.Perm (Fin n)) (μ : Setoid (Fin n)) (σ : Inp n q) (y : Fin n) :
    (supp σ).filter (fun i => blk (permPart π μ) i = blk (permPart π μ) (π y)) =
      ((supp (fun j => σ (π j))).filter (fun j => blk μ j = blk μ y)).map π.toEmbedding := by
  ext i
  simp only [Finset.mem_filter, supp, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    blk_perm_iff, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

lemma memS_perm (μ₀ : Setoid (Fin n)) (k : ℕ) (π : Equiv.Perm (Fin n)) (p : PI μ₀ q)
    (σ : Inp n q) :
    σ ∈ SsetL (id (permIdx μ₀ π p).1.1) (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ π p).1)
        (permIdx μ₀ π p).2 ↔
      (fun i => σ (π i)) ∈ SsetL (id p.1.1) (Lminus (kEqKS k (orbit μ₀)) p.1) p.2 := by
  rw [memS_iff, memS_iff]
  have key : ∀ y, ((∑ i ∈ blockSet (permIdx μ₀ π p).1.1 (blk (permIdx μ₀ π p).1.1 (π y)), σ i) =
        tt μ₀ (permIdx μ₀ π p) (π y) ∧
        ((supp σ).filter (fun i => blk (permIdx μ₀ π p).1.1 i =
          blk (permIdx μ₀ π p).1.1 (π y))).card < k) ↔
      ((∑ j ∈ blockSet p.1.1 (blk p.1.1 y), σ (π j)) = tt μ₀ p y ∧
        ((supp (fun j => σ (π j))).filter (fun j => blk p.1.1 j = blk p.1.1 y)).card < k) := by
    intro y
    have e1 : blockSet (permIdx μ₀ π p).1.1 (blk (permIdx μ₀ π p).1.1 (π y)) =
        (blockSet p.1.1 (blk p.1.1 y)).map π.toEmbedding := blockSet_perm π p.1.1 y
    rw [e1, Finset.sum_map, tt_perm, Equiv.symm_apply_apply]
    have e2 := filter_perm π p.1.1 σ y
    change (supp σ).filter (fun i => blk (permPart π p.1.1) i = blk (permPart π p.1.1) (π y)) = _
      at e2
    show _ ↔ _
    simp only [Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have : ((supp σ).filter (fun i => blk (permPart π p.1.1) i =
          blk (permPart π p.1.1) (π y))).card < k := h2
      rw [e2, Finset.card_map] at this
      exact this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show ((supp σ).filter (fun i => blk (permPart π p.1.1) i =
          blk (permPart π p.1.1) (π y))).card < k
      rw [e2, Finset.card_map]
      exact h2
  constructor
  · intro h y
    exact (key y).mp (h (π y))
  · intro h x
    have := (key (π.symm x)).mpr (h (π.symm x))
    rwa [Equiv.apply_symm_apply] at this

/-! ### The pairing involution -/

section Pair

variable (ρ D : Finset (Fin n))

/-- A bijection `ρ → D` for `|ρ| = |D|`. -/
noncomputable def pairE (h : ρ.card = D.card) : {x // x ∈ ρ} ≃ {x // x ∈ D} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h])

/-- The involution exchanging `ρ` and `D` along `pairE` (identity elsewhere). -/
noncomputable def psiF (x : Fin n) : Fin n :=
  if h : ρ.card = D.card then
    if hx : x ∈ ρ then ((pairE ρ D h ⟨x, hx⟩ : {x // x ∈ D}) : Fin n)
    else if hy : x ∈ D then (((pairE ρ D h).symm ⟨x, hy⟩ : {x // x ∈ ρ}) : Fin n) else x
  else x

/-- Exchange `a ↔ ψ(a)` for `a ∈ S`. -/
noncomputable def eF (S : Finset (Fin n)) (x : Fin n) : Fin n :=
  if x ∈ S ∨ psiF ρ D x ∈ S then psiF ρ D x else x

variable {ρ D}

lemma psiF_mem_D (h : ρ.card = D.card) {x : Fin n} (hx : x ∈ ρ) : psiF ρ D x ∈ D := by
  unfold psiF
  rw [dif_pos h, dif_pos hx]
  exact (pairE ρ D h ⟨x, hx⟩).2

lemma psiF_of_mem_ρ (h : ρ.card = D.card) {x : Fin n} (hx : x ∈ ρ) :
    psiF ρ D x = ((pairE ρ D h ⟨x, hx⟩ : {x // x ∈ D}) : Fin n) := by
  unfold psiF
  rw [dif_pos h, dif_pos hx]

lemma psiF_of_mem_D (h : ρ.card = D.card) (hdisj : Disjoint ρ D) {x : Fin n} (hx : x ∈ D) :
    psiF ρ D x = (((pairE ρ D h).symm ⟨x, hx⟩ : {x // x ∈ ρ}) : Fin n) := by
  have hxρ : x ∉ ρ := Finset.disjoint_right.mp hdisj hx
  unfold psiF
  rw [dif_pos h, dif_neg hxρ, dif_pos hx]

lemma psiF_mem_ρ (h : ρ.card = D.card) (hdisj : Disjoint ρ D) {x : Fin n} (hx : x ∈ D) :
    psiF ρ D x ∈ ρ := by
  rw [psiF_of_mem_D h hdisj hx]
  exact ((pairE ρ D h).symm ⟨x, hx⟩).2

lemma psiF_out (h : ρ.card = D.card) {x : Fin n} (hx : x ∉ ρ) (hy : x ∉ D) :
    psiF ρ D x = x := by
  unfold psiF
  rw [dif_pos h, dif_neg hx, dif_neg hy]

lemma psiF_invol (h : ρ.card = D.card) (hdisj : Disjoint ρ D) (x : Fin n) :
    psiF ρ D (psiF ρ D x) = x := by
  by_cases hx : x ∈ ρ
  · have h1 : psiF ρ D x ∈ D := psiF_mem_D h hx
    have e3 : (⟨psiF ρ D x, h1⟩ : {x // x ∈ D}) = pairE ρ D h ⟨x, hx⟩ :=
      Subtype.ext (psiF_of_mem_ρ h hx)
    rw [psiF_of_mem_D h hdisj h1, e3, Equiv.symm_apply_apply]
  · by_cases hy : x ∈ D
    · have h1 : psiF ρ D x ∈ ρ := psiF_mem_ρ h hdisj hy
      have e3 : (⟨psiF ρ D x, h1⟩ : {x // x ∈ ρ}) = (pairE ρ D h).symm ⟨x, hy⟩ :=
        Subtype.ext (psiF_of_mem_D h hdisj hy)
      rw [psiF_of_mem_ρ h h1, e3, Equiv.apply_symm_apply]
    · rw [psiF_out h hx hy, psiF_out h hx hy]

lemma eF_invol (h : ρ.card = D.card) (hdisj : Disjoint ρ D) (S : Finset (Fin n)) :
    Function.Involutive (eF ρ D S) := by
  intro x
  unfold eF
  by_cases hc : x ∈ S ∨ psiF ρ D x ∈ S
  · rw [if_pos hc]
    have hc' : psiF ρ D x ∈ S ∨ psiF ρ D (psiF ρ D x) ∈ S := by
      rw [psiF_invol h hdisj]
      exact hc.symm
    rw [if_pos hc', psiF_invol h hdisj]
  · rw [if_neg hc, if_neg hc]

variable (ρ D) in
/-- `e_S` as a permutation. -/
noncomputable def ePerm (S : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  if h : ρ.card = D.card ∧ Disjoint ρ D then
    Function.Involutive.toPerm (eF ρ D S) (eF_invol h.1 h.2 S)
  else 1

lemma ePerm_apply (h : ρ.card = D.card) (hdisj : Disjoint ρ D) (S : Finset (Fin n)) (x : Fin n) :
    ePerm ρ D S x = eF ρ D S x := by
  unfold ePerm
  rw [dif_pos ⟨h, hdisj⟩]
  rfl

lemma ePerm_symm_apply (h : ρ.card = D.card) (hdisj : Disjoint ρ D) (S : Finset (Fin n))
    (x : Fin n) : (ePerm ρ D S).symm x = eF ρ D S x := by
  unfold ePerm
  rw [dif_pos ⟨h, hdisj⟩, Function.Involutive.toPerm_symm]
  rfl

lemma eF_empty (x : Fin n) : eF ρ D ∅ x = x := by
  simp [eF]

lemma eF_of_mem (S : Finset (Fin n)) {a : Fin n} (ha : a ∈ S) : eF ρ D S a = psiF ρ D a := by
  unfold eF
  rw [if_pos (Or.inl ha)]

lemma eF_psi (h : ρ.card = D.card) (hdisj : Disjoint ρ D) (S : Finset (Fin n)) {a : Fin n}
    (ha : a ∈ S) : eF ρ D S (psiF ρ D a) = a := by
  unfold eF
  rw [if_pos (Or.inr (by rw [psiF_invol h hdisj]; exact ha)), psiF_invol h hdisj]

lemma eF_fix (h : ρ.card = D.card) (hdisj : Disjoint ρ D) {S : Finset (Fin n)} (hS : S ⊆ ρ)
    {a : Fin n} (ha : a ∈ ρ) (haS : a ∉ S) : eF ρ D S a = a := by
  unfold eF
  have h1 : psiF ρ D a ∉ S := by
    intro h2
    exact Finset.disjoint_left.mp hdisj (hS h2) (psiF_mem_D h ha)
  rw [if_neg (by tauto)]

lemma eF_mem (h : ρ.card = D.card) (hdisj : Disjoint ρ D) (S : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ ρ ∨ x ∈ D) : eF ρ D S x ∈ ρ ∨ eF ρ D S x ∈ D := by
  unfold eF
  split_ifs
  · rcases hx with hx | hx
    · exact Or.inr (psiF_mem_D h hx)
    · exact Or.inl (psiF_mem_ρ h hdisj hx)
  · exact hx

/-- Exchanging an extra pair on which `σ` vanishes does not change `σ ∘ e_S`. -/
lemma eF_insert (h : ρ.card = D.card) (hdisj : Disjoint ρ D) {S : Finset (Fin n)} (hS : S ⊆ ρ)
    {a₀ : Fin n} (ha₀ : a₀ ∈ ρ) (ha₀S : a₀ ∉ S) (σ : Inp n q) (h1 : σ a₀ = 0)
    (h2 : σ (psiF ρ D a₀) = 0) (i : Fin n) :
    σ (eF ρ D (insert a₀ S) i) = σ (eF ρ D S i) := by
  have hpa : psiF ρ D a₀ ∉ S := fun hm =>
    Finset.disjoint_left.mp hdisj (hS hm) (psiF_mem_D h ha₀)
  by_cases hi : i = a₀
  · subst hi
    rw [eF_of_mem _ (Finset.mem_insert_self _ _), eF_fix h hdisj hS ha₀ ha₀S, h1, h2]
  by_cases hi' : i = psiF ρ D a₀
  · subst hi'
    rw [eF_psi h hdisj _ (Finset.mem_insert_self _ _), h1]
    unfold eF
    rw [if_neg (by rw [psiF_invol h hdisj]; tauto), h2]
  · have hpi : psiF ρ D i ≠ a₀ := by
      intro he
      apply hi'
      rw [← he, psiF_invol h hdisj]
    unfold eF
    simp only [Finset.mem_insert, hi, hpi, false_or]

end Pair

/-! ### The local alteration of Theorem 5.4 -/

section Alter

variable (μ₀ : Setoid (Fin n)) (k : ℕ) (ρ : KSub n k)

/-- The zero-valued singletons of `(μ, τ)`. -/
noncomputable def Zset (p : PI μ₀ q) : Finset (Fin n) :=
  Finset.univ.filter fun x => blockSet p.1.1 (blk p.1.1 x) = {x} ∧ tt μ₀ p x = 0

/-- The labels `Δ_{μ,τ}`: `k`-sets of zero-valued singletons. -/
noncomputable def Del (p : PI μ₀ q) : Finset (Finset (Fin n)) := (Zset μ₀ p).powersetCard k

/-- The altered pairs `N_{μ,τ,D} = {e_S(μ, τ) : ∅ ≠ S ⊆ ρ}`. -/
noncomputable def Nset (t : ℕ) (p : PI μ₀ q) (D : Finset (Fin n)) : Finset (PI μ₀ q) :=
  if (suppB (id p.1.1) p.2).card ≤ t then
    (ρ.1.powerset.erase ∅).image (fun S => permIdx μ₀ (ePerm ρ.1 D S) p)
  else ∅

/-- `β⁻[μ, τ] = Σ_{σ ∈ S⁻[μ,τ]} α_σ`. -/
noncomputable def bet (α : Inp n q → ℂ) (p : PI μ₀ q) : ℂ :=
  ∑ σ ∈ SsetL (id p.1.1) (Lminus (kEqKS k (orbit μ₀)) p.1) p.2, α σ

variable {μ₀ k ρ}

lemma good_facts (hk : 2 ≤ k) (p : PI μ₀ q) (hpc : kEqCorrect k (id p.1.1) ρ)
    (D : Finset (Fin n)) (hD : D ∈ Del μ₀ k p) :
    ρ.1.card = D.card ∧ Disjoint ρ.1 D ∧
      (∀ d ∈ D, blockSet p.1.1 (blk p.1.1 d) = {d} ∧ tt μ₀ p d = 0) ∧
      ∃ B, ∀ i ∈ ρ.1, blk p.1.1 i = B := by
  obtain ⟨B, hB0⟩ := hpc
  have hB : ∀ i ∈ ρ.1, blk p.1.1 i = B := hB0
  have hDm := Finset.mem_powersetCard.mp hD
  have hDs : ∀ d ∈ D, blockSet p.1.1 (blk p.1.1 d) = {d} ∧ tt μ₀ p d = 0 := by
    intro d hd
    have := hDm.1 hd
    simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  refine ⟨by rw [ρ.2, hDm.2], ?_, hDs, ⟨B, hB⟩⟩
  rw [Finset.disjoint_left]
  intro x hxρ hxD
  have h1 := (hDs x hxD).1
  have hsub : ρ.1 ⊆ blockSet p.1.1 (blk p.1.1 x) := by
    intro i hi
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hB i hi, hB x hxρ]
  rw [h1] at hsub
  have := Finset.card_le_card hsub
  rw [ρ.2, Finset.card_singleton] at this
  omega

/-- Every `σ ∈ S⁻[e_S(μ,τ)]` vanishes on some pair `{a, ψ(a)}`. -/
lemma F1 (hk : 2 ≤ k) (p : PI μ₀ q) (hpc : kEqCorrect k (id p.1.1) ρ) (D : Finset (Fin n))
    (hD : D ∈ Del μ₀ k p) (S : Finset (Fin n)) (σ : Inp n q)
    (hσ : σ ∈ SsetL (id (permIdx μ₀ (ePerm ρ.1 D S) p).1.1)
      (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ (ePerm ρ.1 D S) p).1)
      (permIdx μ₀ (ePerm ρ.1 D S) p).2) :
    ∃ a ∈ ρ.1, σ a = 0 ∧ σ (psiF ρ.1 D a) = 0 := by
  obtain ⟨hcard, hdisj, hDs, B, hB⟩ := good_facts hk p hpc D hD
  rw [memS_perm, memS_iff] at hσ
  have hσ' : ∀ i, σ (ePerm ρ.1 D S i) = σ (eF ρ.1 D S i) := fun i => by
    rw [ePerm_apply hcard hdisj]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∈ ρ.1 := Finset.card_pos.mp (by rw [ρ.2]; omega)
  have hA := (hσ a₀).2
  have hDz : ∀ d ∈ D, σ (eF ρ.1 D S d) = 0 := by
    intro d hd
    have h1 := (hσ d).1
    rw [(hDs d hd).1, Finset.sum_singleton, hσ'] at h1
    rw [h1]
    exact (hDs d hd).2
  by_contra hcon
  push Not at hcon
  have hinv := eF_invol hcard hdisj S
  have hpinv := psiF_invol hcard hdisj
  set g : Fin n → Fin n := fun a => if σ a ≠ 0 then a else psiF ρ.1 D a with hg
  have hg1 : ∀ a ∈ ρ.1, σ (g a) ≠ 0 ∧ (g a ∈ ρ.1 ∨ g a ∈ D) := by
    intro a ha
    by_cases h0 : σ a ≠ 0
    · simp only [hg, if_pos h0]
      exact ⟨h0, Or.inl ha⟩
    · simp only [hg, if_neg h0]
      push Not at h0
      exact ⟨hcon a ha h0, Or.inr (psiF_mem_D hcard ha)⟩
  have hmaps : Set.MapsTo (fun a => eF ρ.1 D S (g a)) ρ.1
      ((supp (fun i => σ (ePerm ρ.1 D S i))).filter
        (fun i => blk p.1.1 i = blk p.1.1 a₀)) := by
    intro a ha
    obtain ⟨hga, hgm⟩ := hg1 a ha
    have hval : σ (ePerm ρ.1 D S (eF ρ.1 D S (g a))) ≠ 0 := by
      rw [hσ', hinv (g a)]
      exact hga
    have hρm : eF ρ.1 D S (g a) ∈ ρ.1 := by
      rcases eF_mem hcard hdisj S hgm with h | h
      · exact h
      · exfalso
        have h0 := hDz _ h
        rw [hinv (g a)] at h0
        exact hga h0
    simp only [Finset.coe_filter, supp, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Finset.mem_filter]
    exact ⟨hval, by rw [hB _ hρm, hB a₀ ha₀]⟩
  have hinj : Set.InjOn (fun a => eF ρ.1 D S (g a)) ρ.1 := by
    intro a ha a' ha' he
    have he' : g a = g a' := hinv.injective he
    by_cases h0 : σ a ≠ 0 <;> by_cases h0' : σ a' ≠ 0
    · simpa only [hg, if_pos h0, if_pos h0'] using he'
    · simp only [hg, if_pos h0, if_neg h0'] at he'
      exact absurd (he' ▸ psiF_mem_D hcard ha') (Finset.disjoint_left.mp hdisj ha)
    · simp only [hg, if_neg h0, if_pos h0'] at he'
      exact absurd (he' ▸ psiF_mem_D hcard ha) (Finset.disjoint_left.mp hdisj ha')
    · simp only [hg, if_neg h0, if_neg h0'] at he'
      exact Function.LeftInverse.injective hpinv he'
  have hcardle := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [ρ.2] at hcardle
  omega

/-- The alternating identity `Σ_{S ⊆ ρ} (-1)^{|S|} β⁻[e_S(μ, τ)] = 0`. -/
lemma alt_sum_zero (hk : 2 ≤ k) (α : Inp n q → ℂ) (p : PI μ₀ q)
    (hpc : kEqCorrect k (id p.1.1) ρ) (D : Finset (Fin n)) (hD : D ∈ Del μ₀ k p) :
    ∑ S ∈ ρ.1.powerset, (-1 : ℂ) ^ S.card * bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p) = 0 := by
  obtain ⟨hcard, hdisj, _, _, _⟩ := good_facts hk p hpc D hD
  have hexp : ∀ S, bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p) =
      ∑ σ, if σ ∈ SsetL (id (permIdx μ₀ (ePerm ρ.1 D S) p).1.1)
        (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ (ePerm ρ.1 D S) p).1)
        (permIdx μ₀ (ePerm ρ.1 D S) p).2 then α σ else 0 := by
    intro S
    unfold bet
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro σ _
  by_cases hex : ∃ S ∈ ρ.1.powerset, σ ∈ SsetL (id (permIdx μ₀ (ePerm ρ.1 D S) p).1.1)
      (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ (ePerm ρ.1 D S) p).1)
      (permIdx μ₀ (ePerm ρ.1 D S) p).2
  · obtain ⟨S₀, _, hσ₀⟩ := hex
    obtain ⟨a₀, ha₀, h1, h2⟩ := F1 hk p hpc D hD S₀ σ hσ₀
    have hnot : a₀ ∉ ρ.1.erase a₀ := Finset.notMem_erase a₀ ρ.1
    have key : ∀ S ∈ (ρ.1.erase a₀).powerset,
        (σ ∈ SsetL (id (permIdx μ₀ (ePerm ρ.1 D (insert a₀ S)) p).1.1)
          (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ (ePerm ρ.1 D (insert a₀ S)) p).1)
          (permIdx μ₀ (ePerm ρ.1 D (insert a₀ S)) p).2 ↔
        σ ∈ SsetL (id (permIdx μ₀ (ePerm ρ.1 D S) p).1.1)
          (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ (ePerm ρ.1 D S) p).1)
          (permIdx μ₀ (ePerm ρ.1 D S) p).2) := by
      intro S hS
      have hS' : S ⊆ ρ.1.erase a₀ := Finset.mem_powerset.mp hS
      have hSρ : S ⊆ ρ.1 := hS'.trans (Finset.erase_subset _ _)
      have ha₀S : a₀ ∉ S := fun h => hnot (hS' h)
      rw [memS_perm, memS_perm]
      have : (fun i => σ (ePerm ρ.1 D (insert a₀ S) i)) = (fun i => σ (ePerm ρ.1 D S i)) := by
        funext i
        rw [ePerm_apply hcard hdisj, ePerm_apply hcard hdisj]
        exact eF_insert hcard hdisj hSρ ha₀ ha₀S σ h1 h2 i
      rw [this]
    rw [← Finset.insert_erase ha₀, Finset.sum_powerset_insert hnot, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro S hS
    have hS' : S ⊆ ρ.1.erase a₀ := Finset.mem_powerset.mp hS
    have ha₀S : a₀ ∉ S := fun h => hnot (hS' h)
    rw [Finset.insert_erase ha₀]
    rw [Finset.card_insert_of_notMem ha₀S, pow_succ]
    by_cases hm : σ ∈ SsetL (id (permIdx μ₀ (ePerm ρ.1 D S) p).1.1)
        (Lminus (kEqKS k (orbit μ₀)) (permIdx μ₀ (ePerm ρ.1 D S) p).1)
        (permIdx μ₀ (ePerm ρ.1 D S) p).2
    · rw [if_pos hm, if_pos ((key S hS).mpr hm)]
      ring
    · rw [if_neg hm, if_neg (fun h => hm ((key S hS).mp h))]
      ring
  · push Not at hex
    apply Finset.sum_eq_zero
    intro S hS
    rw [if_neg (hex S hS), mul_zero]

/-- The local alteration inequality (5.4) with constant `4^k`. -/
lemma h54_lemma (hk : 2 ≤ k) (t : ℕ) (α : Inp n q → ℂ) (p : PI μ₀ q)
    (hpt : (suppB (id p.1.1) p.2).card ≤ t) (hpc : kEqCorrect k (id p.1.1) ρ)
    (D : Finset (Fin n)) (hD : D ∈ Del μ₀ k p) :
    ‖bet μ₀ k α p‖ ^ 2 ≤
      ((2 : ℝ) ^ k * 2 ^ k) * ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 := by
  obtain ⟨hcard, hdisj, _, _, _⟩ := good_facts hk p hpc D hD
  have hz := alt_sum_zero hk α p hpc D hD
  have hempty : (∅ : Finset (Fin n)) ∈ ρ.1.powerset := Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hempty] at hz
  have hb0 : bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D ∅) p) = bet μ₀ k α p := by
    unfold bet
    apply Finset.sum_congr ?_ (fun _ _ => rfl)
    ext σ
    rw [memS_perm]
    have : (fun i => σ (ePerm ρ.1 D ∅ i)) = σ := by
      funext i
      rw [ePerm_apply hcard hdisj, eF_empty]
    rw [this]
  rw [hb0, Finset.card_empty, pow_zero, one_mul] at hz
  set E := ρ.1.powerset.erase ∅ with hE
  have hbeq : bet μ₀ k α p =
      -∑ S ∈ E, (-1 : ℂ) ^ S.card * bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p) := by
    linear_combination hz
  have hN : Nset μ₀ k ρ t p D = E.image (fun S => permIdx μ₀ (ePerm ρ.1 D S) p) := by
    unfold Nset
    rw [if_pos hpt]
  have h1 : ‖bet μ₀ k α p‖ ≤ ∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖ := by
    rw [hbeq, norm_neg]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h2 : (∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖) ^ 2 ≤
      E.card * ∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∀ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖ ^ 2 ≤
      ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 := by
    intro S hS
    rw [hN]
    exact Finset.single_le_sum (f := fun p' => ‖bet μ₀ k α p'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_image_of_mem _ hS)
  have h4 : ∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖ ^ 2 ≤
      E.card * ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 := by
    calc ∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖ ^ 2
        ≤ ∑ _S ∈ E, ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 := Finset.sum_le_sum h3
      _ = E.card * ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hEc : (E.card : ℝ) ≤ 2 ^ k := by
    have : E.card ≤ 2 ^ k := by
      calc E.card ≤ ρ.1.powerset.card := Finset.card_erase_le
        _ = 2 ^ k := by rw [Finset.card_powerset, ρ.2]
    exact_mod_cast this
  have hS0 : 0 ≤ ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
  calc ‖bet μ₀ k α p‖ ^ 2
      ≤ (∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ E.card * ∑ S ∈ E, ‖bet μ₀ k α (permIdx μ₀ (ePerm ρ.1 D S) p)‖ ^ 2 := h2
    _ ≤ E.card * (E.card * ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 hE0
    _ ≤ 2 ^ k * (2 ^ k * ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2) := by
        apply mul_le_mul hEc (mul_le_mul_of_nonneg_right hEc hS0) (by positivity) (by positivity)
    _ = ((2 : ℝ) ^ k * 2 ^ k) * ∑ p' ∈ Nset μ₀ k ρ t p D, ‖bet μ₀ k α p'‖ ^ 2 := by ring

lemma hNP_lemma (t : ℕ) (p : PI μ₀ q) (D : Finset (Fin n)) :
    ∀ p' ∈ Nset μ₀ k ρ t p D, (suppB (id p'.1.1) p'.2).card ≤ t := by
  intro p' hp'
  unfold Nset at hp'
  split_ifs at hp' with h
  · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hp'
    exact (suppB_perm_le μ₀ _ p).trans h
  · simp at hp'

end Alter

/-! ### Counting: the bounds `K` and `K'` -/

section Count

variable {μ₀ : Setoid (Fin n)} {k : ℕ} {ρ : KSub n k}

lemma hK_lemma (c : ℝ) (hsing : c * n ≤ numBlocksOfSize μ₀ 1) (t : ℕ) (p : PI μ₀ q)
    (hpt : (suppB (id p.1.1) p.2).card ≤ t) :
    (⌈c * n⌉₊ - t).choose k ≤ (Del μ₀ k p).card := by
  unfold Del
  rw [Finset.card_powersetCard]
  apply Nat.choose_le_choose
  have hsμ : numBlocksOfSize μ₀ 1 ≤ numBlocksOfSize p.1.1 1 := by
    obtain ⟨π, hπ⟩ := mem_orbit.mp p.1.2
    rw [← hπ]
    exact numBlocks_perm π μ₀ 1
  have hceil : ⌈c * n⌉₊ ≤ numBlocksOfSize μ₀ 1 := Nat.ceil_le.mpr hsing
  rw [← card_singletons p.1.1] at hsμ
  have hZ : Zset μ₀ p = (singletons p.1.1).filter (fun x => tt μ₀ p x = 0) := by
    ext x
    simp only [Zset, singletons, Finset.mem_filter, Finset.mem_univ, true_and]
  have hBad : ((singletons p.1.1).filter (fun x => ¬ tt μ₀ p x = 0)).card ≤ t := by
    refine le_trans ?_ hpt
    refine Finset.card_le_card_of_injOn (fun x => blk p.1.1 x) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx
      simp only [suppB, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact hx.2
    · intro x hx y _ hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe] at hx
      exact ((singleton_rel p.1.1 x hx.1 y).mp (Quotient.exact hxy.symm)).symm
  have hsplit : ((singletons p.1.1).filter (fun x => tt μ₀ p x = 0)).card +
      ((singletons p.1.1).filter (fun x => ¬ tt μ₀ p x = 0)).card = (singletons p.1.1).card :=
    Finset.card_filter_add_card_filter_not _
  rw [hZ]
  omega

lemma blockSet_card_le (b : ℕ) (hb : ∀ B, blockSize μ₀ B ≤ b) (μ : Setoid (Fin n))
    (hμ : μ ∈ orbit μ₀) (x : Fin n) : (blockSet μ (blk μ x)).card ≤ b := by
  obtain ⟨π, rfl⟩ := mem_orbit.mp hμ
  have e : blockSet (permPart π μ₀) (blk (permPart π μ₀) x) =
      (blockSet μ₀ (blk μ₀ (π.symm x))).map π.toEmbedding := by
    have := blockSet_perm π μ₀ (π.symm x)
    rwa [Equiv.apply_symm_apply] at this
  rw [e, Finset.card_map]
  exact hb _

/-- The structure of `D` seen from an altered pair. -/
lemma D_struct (hk : 2 ≤ k) (p : PI μ₀ q) (hpc : kEqCorrect k (id p.1.1) ρ)
    (D : Finset (Fin n)) (hD : D ∈ Del μ₀ k p) (S : Finset (Fin n)) (hS : S ⊆ ρ.1)
    (hSne : S ≠ ∅) :
    (∃ u ∈ ρ.1.biUnion (fun a => blockSet (permPart (ePerm ρ.1 D S) p.1.1)
        (blk (permPart (ePerm ρ.1 D S) p.1.1) a)), u ∈ D) ∨
      ∃ x, D ⊆ blockSet (permPart (ePerm ρ.1 D S) p.1.1)
        (blk (permPart (ePerm ρ.1 D S) p.1.1) x) := by
  obtain ⟨hcard, hdisj, _, B, hB⟩ := good_facts hk p hpc D hD
  have hrel : ∀ x y, blk (permPart (ePerm ρ.1 D S) p.1.1) x =
      blk (permPart (ePerm ρ.1 D S) p.1.1) y ↔
        blk p.1.1 (eF ρ.1 D S x) = blk p.1.1 (eF ρ.1 D S y) := by
    intro x y
    rw [blk_perm_iff, ePerm_symm_apply hcard hdisj, ePerm_symm_apply hcard hdisj]
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
  have haρ : a ∈ ρ.1 := hS ha
  by_cases hall : ρ.1 ⊆ S
  · right
    refine ⟨psiF ρ.1 D a, ?_⟩
    intro d hd
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrel, eF_psi hcard hdisj S ha]
    have hpd : psiF ρ.1 D d ∈ ρ.1 := psiF_mem_ρ hcard hdisj hd
    have hed : eF ρ.1 D S d = psiF ρ.1 D d := by
      unfold eF
      rw [if_pos (Or.inr (hall hpd))]
    rw [hed, hB _ hpd, hB _ haρ]
  · left
    obtain ⟨a', ha'ρ, ha'S⟩ := Finset.not_subset.mp hall
    refine ⟨psiF ρ.1 D a, ?_, psiF_mem_D hcard haρ⟩
    rw [Finset.mem_biUnion]
    refine ⟨a', ha'ρ, ?_⟩
    simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrel, eF_psi hcard hdisj S ha, eF_fix hcard hdisj hS ha'ρ ha'S, hB _ haρ, hB _ ha'ρ]

/-- The number of `k`-subsets of `[n]` containing a given element. -/
lemma card_contain (u : Fin n) (hk : 1 ≤ k) :
    ((Finset.univ.powersetCard k).filter (fun D : Finset (Fin n) => u ∈ D)).card ≤
      n ^ (k - 1) := by
  calc ((Finset.univ.powersetCard k).filter (fun D : Finset (Fin n) => u ∈ D)).card
      ≤ ((Finset.univ : Finset (Fin n)).powersetCard (k - 1)).card := by
        refine Finset.card_le_card_of_injOn (fun D => D.erase u) ?_ ?_
        · intro D hD
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at hD
          simp only [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_erase_of_mem hD.2, hD.1.2]
        · intro D hD D' hD' h
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard] at hD hD'
          have h1 := congrArg (insert u) h
          simp only [Finset.insert_erase hD.2, Finset.insert_erase hD'.2] at h1
          exact h1
    _ = n.choose (k - 1) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ n ^ (k - 1) := Nat.choose_le_pow n (k - 1)

lemma hK'_lemma (hk : 2 ≤ k) (b : ℕ) (hb : ∀ B, blockSize μ₀ B ≤ b) (t : ℕ) (p' : PI μ₀ q) :
    ∑ p ∈ Finset.univ.filter (fun p : PI μ₀ q =>
        (suppB (id p.1.1) p.2).card ≤ t ∧ kEqCorrect k (id p.1.1) ρ),
      ((Del μ₀ k p).filter fun D => p' ∈ Nset μ₀ k ρ t p D).card ≤
        2 ^ k * (k * b * n ^ (k - 1) + n * 2 ^ b) := by
  set μ' := p'.1.1 with hμ'
  have hb' : ∀ x, (blockSet μ' (blk μ' x)).card ≤ b :=
    fun x => blockSet_card_le b hb μ' p'.1.2 x
  set U := ρ.1.biUnion (fun a => blockSet μ' (blk μ' a)) with hU
  set 𝒟 := (Finset.univ.powersetCard k).filter (fun D : Finset (Fin n) =>
    (∃ u ∈ U, u ∈ D) ∨ ∃ x, D ⊆ blockSet μ' (blk μ' x)) with h𝒟
  rw [← Finset.card_sigma]
  set Q := (Finset.univ.filter (fun p : PI μ₀ q =>
        (suppB (id p.1.1) p.2).card ≤ t ∧ kEqCorrect k (id p.1.1) ρ)).sigma
      (fun p => (Del μ₀ k p).filter fun D => p' ∈ Nset μ₀ k ρ t p D) with hQ
  have hsub : Q ⊆ (𝒟 ×ˢ ρ.1.powerset).biUnion (fun DS => Q.filter (fun x =>
      x.2 = DS.1 ∧ permIdx μ₀ (ePerm ρ.1 DS.1 DS.2) x.1 = p')) := by
    intro x hx
    have hx' := hx
    rw [hQ, Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hx'
    obtain ⟨⟨_, hpt, hpc⟩, hD, hN⟩ := hx'
    unfold Nset at hN
    rw [if_pos hpt] at hN
    obtain ⟨S, hSE, hSp⟩ := Finset.mem_image.mp hN
    have hSρ : S ⊆ ρ.1 := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hSE)
    have hSne : S ≠ ∅ := Finset.ne_of_mem_erase hSE
    rw [Finset.mem_biUnion]
    refine ⟨(x.2, S), ?_, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_powerset.mpr hSρ⟩
      rw [h𝒟, Finset.mem_filter]
      have hDm := Finset.mem_powersetCard.mp hD
      refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hDm.2⟩, ?_⟩
      have hst := D_struct hk x.1 hpc x.2 hD S hSρ hSne
      have hμe : permPart (ePerm ρ.1 x.2 S) x.1.1.1 = μ' := by
        rw [hμ', ← hSp]
        rfl
      rw [hμe] at hst
      exact hst
    · rw [Finset.mem_filter]
      exact ⟨hx, rfl, hSp⟩
  have hfib : ∀ DS ∈ 𝒟 ×ˢ ρ.1.powerset, (Q.filter (fun x =>
      x.2 = DS.1 ∧ permIdx μ₀ (ePerm ρ.1 DS.1 DS.2) x.1 = p')).card ≤ 1 := by
    intro DS _
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    have h1 : x.1 = y.1 := permIdx_inj μ₀ _ _ _ (hx.2.2.trans hy.2.2.symm)
    have h2 : x.2 = y.2 := hx.2.1.trans hy.2.1.symm
    exact Sigma.ext h1 (heq_of_eq h2)
  have hU_card : U.card ≤ k * b := by
    calc U.card ≤ ∑ a ∈ ρ.1, (blockSet μ' (blk μ' a)).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ ρ.1, b := Finset.sum_le_sum (fun a _ => hb' a)
      _ = k * b := by rw [Finset.sum_const, ρ.2, smul_eq_mul]
  have h𝒟_card : 𝒟.card ≤ k * b * n ^ (k - 1) + n * 2 ^ b := by
    have hsub2 : 𝒟 ⊆ U.biUnion (fun u => (Finset.univ.powersetCard k).filter
        (fun D : Finset (Fin n) => u ∈ D)) ∪
        Finset.univ.biUnion (fun x => (blockSet μ' (blk μ' x)).powerset) := by
      intro D hD
      rw [h𝒟, Finset.mem_filter] at hD
      rw [Finset.mem_union]
      rcases hD.2 with ⟨u, hu, huD⟩ | ⟨x, hx⟩
      · left
        rw [Finset.mem_biUnion]
        exact ⟨u, hu, Finset.mem_filter.mpr ⟨hD.1, huD⟩⟩
      · right
        rw [Finset.mem_biUnion]
        exact ⟨x, Finset.mem_univ _, Finset.mem_powerset.mpr hx⟩
    calc 𝒟.card ≤ (U.biUnion (fun u => (Finset.univ.powersetCard k).filter
          (fun D : Finset (Fin n) => u ∈ D)) ∪
          Finset.univ.biUnion (fun x => (blockSet μ' (blk μ' x)).powerset)).card :=
          Finset.card_le_card hsub2
      _ ≤ (U.biUnion (fun u => (Finset.univ.powersetCard k).filter
          (fun D : Finset (Fin n) => u ∈ D))).card +
          (Finset.univ.biUnion (fun x => (blockSet μ' (blk μ' x)).powerset)).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ u ∈ U, ((Finset.univ.powersetCard k).filter
          (fun D : Finset (Fin n) => u ∈ D)).card) +
          ∑ x : Fin n, ((blockSet μ' (blk μ' x)).powerset).card :=
          add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ _u ∈ U, n ^ (k - 1)) + ∑ _x : Fin n, 2 ^ b := by
          apply add_le_add
          · exact Finset.sum_le_sum (fun u _ => card_contain u (by omega))
          · apply Finset.sum_le_sum
            intro x _
            rw [Finset.card_powerset]
            exact Nat.pow_le_pow_right (by norm_num) (hb' x)
      _ = U.card * n ^ (k - 1) + n * 2 ^ b := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, smul_eq_mul]
      _ ≤ k * b * n ^ (k - 1) + n * 2 ^ b := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hU_card) _
  calc Q.card ≤ ((𝒟 ×ˢ ρ.1.powerset).biUnion (fun DS => Q.filter (fun x =>
        x.2 = DS.1 ∧ permIdx μ₀ (ePerm ρ.1 DS.1 DS.2) x.1 = p'))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ DS ∈ 𝒟 ×ˢ ρ.1.powerset, (Q.filter (fun x =>
        x.2 = DS.1 ∧ permIdx μ₀ (ePerm ρ.1 DS.1 DS.2) x.1 = p')).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _DS ∈ 𝒟 ×ˢ ρ.1.powerset, 1 := Finset.sum_le_sum hfib
    _ = 𝒟.card * 2 ^ k := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, Finset.card_powerset,
          ρ.2]
    _ ≤ (k * b * n ^ (k - 1) + n * 2 ^ b) * 2 ^ k := Nat.mul_le_mul_right _ h𝒟_card
    _ = 2 ^ k * (k * b * n ^ (k - 1) + n * 2 ^ b) := by ring

end Count

lemma kEqKS_isKS (k : ℕ) (hk : 1 ≤ k) (μ₀ : Setoid (Fin n)) :
    IsKnowledgeSystem (kEqKS k (orbit μ₀)) := by
  intro μ
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB⟩
    simp at hB
    omega
  · rintro S S' hSS' ⟨B, hB⟩
    exact ⟨B, hB.trans (Finset.card_le_card (Finset.filter_subset_filter _ hSS'))⟩

/-- The final arithmetic: `K X² ≤ 4^k K' Y²` with `K ≥ (cn/4)^k / k!` gives `n X² ≤ C Y²`. -/
lemma final_arith (n : ℕ) (hn : (1 : ℝ) ≤ n) (k b : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c)
    (X Y K : ℝ) (hKlow : (c * n / 4) ^ k ≤ (k.factorial : ℝ) * K)
    (h53 : K * X ^ 2 ≤ ((2 : ℝ) ^ k * 2 ^ k) *
      ((2 : ℝ) ^ k * ((k : ℝ) * b * (n : ℝ) ^ (k - 1) + n * 2 ^ b)) * Y ^ 2) :
    (n : ℝ) * X ^ 2 ≤
      ((2 : ℝ) ^ k * 2 ^ k * (2 ^ k * ((k : ℝ) * b + 2 ^ b)) * (k.factorial : ℝ) * (4 / c) ^ k) *
        Y ^ 2 := by
  have hnpos : (0 : ℝ) < n := by linarith
  have hn1 : (n : ℝ) ≤ (n : ℝ) ^ (k - 1) := le_self_pow₀ hn (by omega)
  have hpk : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
  have hY2 : 0 ≤ Y ^ 2 := sq_nonneg _
  have hX2 : 0 ≤ X ^ 2 := sq_nonneg _
  have hK' : (2 : ℝ) ^ k * ((k : ℝ) * b * (n : ℝ) ^ (k - 1) + n * 2 ^ b) ≤
      (2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b) * (n : ℝ) ^ (k - 1) := by
    have h1 : (n : ℝ) * 2 ^ b ≤ (n : ℝ) ^ (k - 1) * 2 ^ b :=
      mul_le_mul_of_nonneg_right hn1 (by positivity)
    have e : (2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b) * (n : ℝ) ^ (k - 1) =
        (2 : ℝ) ^ k * ((k : ℝ) * b * (n : ℝ) ^ (k - 1) + (n : ℝ) ^ (k - 1) * 2 ^ b) := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  set A : ℝ := (2 : ℝ) ^ k * 2 ^ k with hA
  have hA0 : 0 ≤ A := by positivity
  have step1 : K * X ^ 2 ≤ A * ((2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b) * (n : ℝ) ^ (k - 1)) * Y ^ 2 := by
    refine h53.trans ?_
    apply mul_le_mul_of_nonneg_right _ hY2
    exact mul_le_mul_of_nonneg_left hK' hA0
  have step2 : (c * n / 4) ^ k * X ^ 2 ≤ (k.factorial : ℝ) *
      (A * ((2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b) * (n : ℝ) ^ (k - 1)) * Y ^ 2) := by
    calc (c * n / 4) ^ k * X ^ 2 ≤ ((k.factorial : ℝ) * K) * X ^ 2 :=
          mul_le_mul_of_nonneg_right hKlow hX2
      _ = (k.factorial : ℝ) * (K * X ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left step1 (by positivity)
  have e1 : (c * n / 4) ^ k = (c / 4) ^ k * n * (n : ℝ) ^ (k - 1) := by
    have hnk : (n : ℝ) ^ k = n * (n : ℝ) ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [show c * (n : ℝ) / 4 = (c / 4) * n by ring, mul_pow, hnk]
    ring
  rw [e1] at step2
  have step3 : (c / 4) ^ k * n * X ^ 2 ≤ (k.factorial : ℝ) *
      (A * ((2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b)) * Y ^ 2) := by
    have e2 : (c / 4) ^ k * n * (n : ℝ) ^ (k - 1) * X ^ 2 =
        ((c / 4) ^ k * n * X ^ 2) * (n : ℝ) ^ (k - 1) := by ring
    have e3 : (k.factorial : ℝ) * (A * ((2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b) *
        (n : ℝ) ^ (k - 1)) * Y ^ 2) = ((k.factorial : ℝ) *
        (A * ((2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b)) * Y ^ 2)) * (n : ℝ) ^ (k - 1) := by ring
    rw [e2, e3] at step2
    exact le_of_mul_le_mul_right step2 hpk
  have hc4 : (4 / c) ^ k * (c / 4) ^ k = 1 := by
    rw [← mul_pow, show 4 / c * (c / 4) = 1 by field_simp, one_pow]
  have h4c : 0 ≤ (4 / c) ^ k := by positivity
  have step4 := mul_le_mul_of_nonneg_left step3 h4c
  calc (n : ℝ) * X ^ 2 = ((4 / c) ^ k * (c / 4) ^ k) * n * X ^ 2 := by rw [hc4, one_mul]
    _ = (4 / c) ^ k * ((c / 4) ^ k * n * X ^ 2) := by ring
    _ ≤ (4 / c) ^ k * ((k.factorial : ℝ) *
        (A * ((2 : ℝ) ^ k * ((k : ℝ) * b + 2 ^ b)) * Y ^ 2)) := step4
    _ = _ := by rw [hA]; ring

/-- `K = C(⌈cn⌉ - t, k) ≥ (cn/4)^k / k!` when `t ≤ cn/2` and `cn ≥ 8k`. -/
lemma K_lower (c : ℝ) (hc : 0 < c) (n k t : ℕ) (ht : (t : ℝ) ≤ c * n / 2)
    (hcn : 8 * (k : ℝ) ≤ c * n) :
    (c * n / 4) ^ k ≤ (k.factorial : ℝ) * ((⌈c * n⌉₊ - t).choose k : ℝ) := by
  have hceil : c * n ≤ (⌈c * n⌉₊ : ℝ) := Nat.le_ceil _
  have htm : t ≤ ⌈c * n⌉₊ := by
    have : (t : ℝ) ≤ ⌈c * n⌉₊ := by linarith
    exact_mod_cast this
  set m := ⌈c * n⌉₊ - t with hmdef
  have hm : c * n / 2 ≤ (m : ℝ) := by
    have e : (m : ℝ) = (⌈c * n⌉₊ : ℝ) - t := by
      rw [hmdef]
      exact Nat.cast_sub htm
    rw [e]
    linarith
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm2 : (m : ℝ) / 2 ≤ ((m + 1 - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show k ≤ m + 1 by omega), Nat.cast_add, Nat.cast_one]
    have : (2 * k : ℝ) ≤ m := by linarith
    linarith
  have hdf : (m + 1 - k) ^ k ≤ k.factorial * m.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial m k
  have hdfR : ((m + 1 - k : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * (m.choose k : ℝ) := by
    exact_mod_cast hdf
  refine le_trans ?_ hdfR
  apply pow_le_pow_left₀ (by positivity)
  linarith

end KD54

open KD54 in
/-- **Theorem 5.4** (Anti-concentration with singletons; arXiv:2604.05133v2, p. 31). -/
theorem solution :
    ∀ (c : ℝ), 0 < c → ∀ (b k : ℕ), 2 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q],
      ∀ μ₀ : Setoid (Fin n), c * n ≤ numBlocksOfSize μ₀ 1 → (∀ B, blockSize μ₀ B ≤ b) →
      ∀ t : ℕ, (t : ℝ) ≤ c * n / 2 → ∀ (ρ : KSub n k), ∀ φ ∈ Xle n q t,
        ‖app ((kEqOrbit (q := q) k μ₀).Mrho ρ)
            (app ((kEqOrbit (q := q) k μ₀).knowOp (Lminus (kEqKS k (orbit μ₀)))) φ)‖ ≤
          C / Real.sqrt n *
            ‖app ((kEqOrbit (q := q) k μ₀).knowOp (Lminus (kEqKS k (orbit μ₀)))) φ‖ := by
  intro c hc b k hk
  set N1 : ℝ := 8 * k / c with hN1
  set Cst : ℝ := (2 : ℝ) ^ k * 2 ^ k * (2 ^ k * ((k : ℝ) * b + 2 ^ b)) * (k.factorial : ℝ) *
    (4 / c) ^ k with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  refine ⟨Real.sqrt Cst + Real.sqrt N1 + 1, by positivity, ?_⟩
  intro n q _ μ₀ hsing hb t ht ρ φ hφ
  have hkn : k ≤ n := by
    have := Finset.card_le_univ ρ.1
    rw [ρ.2, Fintype.card_fin] at this
    exact this
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  set X := ‖app ((kEqOrbit (q := q) k μ₀).Mrho ρ)
      (app ((kEqOrbit (q := q) k μ₀).knowOp (Lminus (kEqKS k (orbit μ₀)))) φ)‖ with hX
  set Y := ‖app ((kEqOrbit (q := q) k μ₀).knowOp (Lminus (kEqKS k (orbit μ₀)))) φ‖ with hY
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  by_cases hsmall : (n : ℝ) < N1
  · have h1 : X ≤ Y := Mrho_contr _ ρ _
    have h2 : (1 : ℝ) ≤ (Real.sqrt Cst + Real.sqrt N1 + 1) / Real.sqrt n := by
      rw [le_div_iff₀ hsn, one_mul]
      have : Real.sqrt n ≤ Real.sqrt N1 := Real.sqrt_le_sqrt hsmall.le
      linarith [Real.sqrt_nonneg Cst]
    calc X ≤ Y := h1
      _ = 1 * Y := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hY0
  · push Not at hsmall
    set α : Inp n q → ℂ := fun σ => ∑ y, star (KDistinctLB.fourier σ y) * φ y with hαdef
    have hα : ∀ σ, t < (supp σ).card → α σ = 0 := fun σ hσ => coef_vanish t φ hφ σ hσ
    have hφe : φ = ∑ σ, α σ • KDistinctLB.fourier σ := fourier_expand φ
    have h53 := lemma_5_3 (q := q) (orbit μ₀) id (kEqCorrect k) ρ (kEqKS k (orbit μ₀))
      (kEqKS_isKS k (by omega) μ₀) t α hα ((2 : ℝ) ^ k * 2 ^ k) (by positivity)
      (Del μ₀ k) (Nset μ₀ k ρ t)
      (fun p d => hNP_lemma t p d)
      (fun p hpt hpc d hd => h54_lemma hk t α p hpt hpc d hd)
      ((⌈c * n⌉₊ - t).choose k) (2 ^ k * (k * b * n ^ (k - 1) + n * 2 ^ b))
      (fun p hpt _ => hK_lemma c hsing t p hpt)
      (fun p' => hK'_lemma hk b hb t p')
    rw [← hφe] at h53
    change (((⌈c * n⌉₊ - t).choose k : ℕ) : ℝ) * X ^ 2 ≤
      ((2 : ℝ) ^ k * 2 ^ k) * ((2 ^ k * (k * b * n ^ (k - 1) + n * 2 ^ b) : ℕ) : ℝ) * Y ^ 2
      at h53
    push_cast at h53
    -- the size of `K`
    have hcn : 8 * (k : ℝ) ≤ c * n := by
      rw [hN1, div_le_iff₀ hc] at hsmall
      linarith
    have hKlow := K_lower c hc n k t ht hcn
    have hfin := final_arith n hn1 k b hk c hc X Y (((⌈c * n⌉₊ - t).choose k : ℕ) : ℝ) hKlow h53
    rw [← hCst] at hfin
    -- conclude
    have hsq : X ^ 2 ≤ (Real.sqrt Cst / Real.sqrt n * Y) ^ 2 := by
      rw [div_mul_eq_mul_div, div_pow, Real.sq_sqrt hnR.le, mul_pow, Real.sq_sqrt hCst0,
        le_div_iff₀ hnR]
      linarith
    have hZ0 : 0 ≤ Real.sqrt Cst / Real.sqrt n * Y := by positivity
    have hXle : X ≤ Real.sqrt Cst / Real.sqrt n * Y :=
      (pow_le_pow_iff_left₀ hX0 hZ0 two_ne_zero).mp hsq
    refine hXle.trans ?_
    apply mul_le_mul_of_nonneg_right _ hY0
    apply div_le_div_of_nonneg_right _ hsn.le
    linarith [Real.sqrt_nonneg N1]
