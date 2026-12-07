-- Prove2me | solution 1 for RegevRecon.equality_rule
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:57:48.957597+00:00
-- url     : https://prove2.me/submissions/9c1f83bd-a009-4097-86e6-68859b1b6e2b

import Mathlib
import Definitions.hex_8e.hex_db.Def_RegevRecon_BPQMUnitaries

open RegevRecon

lemma RegevRecon_eq_zeta_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    zeta (x + y) = zeta x * zeta y := by
  have h : ∀ z : ZMod p, zeta z = ((ZMod.toCircle z : Circle) : ℂ) := fun z => by
    rw [ZMod.toCircle_apply]; rfl
  rw [h, h, h, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma RegevRecon_eq_gnorm {p : ℕ} [Fact p.Prime] (μ ν : Vec p) (hμ : IsProbVec μ)
    (hν : IsProbVec ν) (a : ZMod p) : ‖gVector μ ν a‖ = Real.sqrt (conv μ ν a) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (a - b)]
  · simp only [gVector, add_sub_cancel, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (mul_nonneg (hμ.1 b) (hν.1 _))]
  · intro c _ hc
    simp only [gVector]
    rw [if_neg (by intro h; apply hc; rw [← h]; ring)]
    simp
  · simp

lemma RegevRecon_eq_inner {p : ℕ} [Fact p.Prime] (x y : EuclideanSpace ℂ (ZMod p × ZMod p)) :
    inner ℂ x y = ∑ j, star (x j) * y j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  rfl

lemma RegevRecon_eq_orth {p : ℕ} [Fact p.Prime] (μ ν : Vec p) (a a' : ZMod p) (h : a ≠ a') :
    inner ℂ (gVector μ ν a) (gVector μ ν a') = 0 := by
  rw [RegevRecon_eq_inner]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [gVector]
  by_cases h1 : x.1 + x.2 = a
  · rw [if_neg (show ¬ x.1 + x.2 = a' by rw [h1]; exact h), mul_zero]
  · rw [if_neg h1]; simp

theorem solution {p : ℕ} [Fact p.Prime] (μ ν : Vec p) (hμ : IsProbVec μ) (hν : IsProbVec ν) :
    ∃ V ∈ Matrix.unitaryGroup (ZMod p × ZMod p) ℂ,
      (∀ a : ZMod p, qditAct V (gVector μ ν a) =
        WithLp.toLp 2 fun x => if x = (a, 0) then ((Real.sqrt (conv μ ν a) : ℝ) : ℂ) else 0) ∧
      ∀ d : ZMod p, qditAct V (qditTensor (messageState μ d) (messageState ν d)) =
        withZero (messageState (conv μ ν) d) := by
  classical
  set E := EuclideanSpace ℂ (ZMod p × ZMod p)
  let g := gVector μ ν
  let v : ZMod p × ZMod p → E := fun i => ((‖g i.1‖⁻¹ : ℝ) : ℂ) • g i.1
  let s : Set (ZMod p × ZMod p) := {i | i.2 = 0 ∧ g i.1 ≠ 0}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    constructor
    · rintro ⟨i, hi1, hi2⟩
      show ‖v i‖ = 1
      simp only [v, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hi2)
    · rintro ⟨i, hi1, hi2⟩ ⟨j, hj1, hj2⟩ hij
      have h1 : i.1 ≠ j.1 := by
        intro h; apply hij; ext1; exact Prod.ext h (hi1.trans hj1.symm)
      show inner ℂ (v i) (v j) = 0
      simp only [v, inner_smul_left, inner_smul_right]
      rw [RegevRecon_eq_orth μ ν _ _ h1]; simp
  have hcard : Module.finrank ℂ E = Fintype.card (ZMod p × ZMod p) := by simp [E]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let V : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ := Matrix.of fun i j => star (b i j)
  have hact : ∀ ψ : E, ∀ i, qditAct V ψ i = inner ℂ (b i) ψ := by
    intro ψ i
    rw [RegevRecon_eq_inner]
    rfl
  have hg : ∀ a : ZMod p, qditAct V (g a) =
      WithLp.toLp 2 fun x => if x = (a, 0) then ((Real.sqrt (conv μ ν a) : ℝ) : ℂ) else 0 := by
    intro a
    ext i
    rw [hact]
    show _ = if i = (a, 0) then ((Real.sqrt (conv μ ν a) : ℝ) : ℂ) else 0
    by_cases h0 : g a = 0
    · have hc : Real.sqrt (conv μ ν a) = 0 := by
        rw [← RegevRecon_eq_gnorm μ ν hμ hν a]; exact norm_eq_zero.2 h0
      rw [h0, inner_zero_right, hc]; simp
    · have hmem : (a, (0 : ZMod p)) ∈ s := ⟨rfl, h0⟩
      have hba := hb _ hmem
      have hgb : g a = ((‖g a‖ : ℝ) : ℂ) • b (a, 0) := by
        rw [hba]
        simp only [v, smul_smul, ← Complex.ofReal_mul]
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]; simp
      rw [hgb, inner_smul_right, b.inner_eq_ite, RegevRecon_eq_gnorm μ ν hμ hν a]
      by_cases hi : i = (a, 0)
      · subst hi; simp
      · simp [hi]
  refine ⟨V, ?_, hg, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply, ← b.inner_eq_ite, RegevRecon_eq_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [V, Matrix.star_apply]
  · intro d
    have hdecomp : qditTensor (messageState μ d) (messageState ν d) =
        ∑ a, zeta (-(a * d)) • g a := by
      ext ⟨x1, x2⟩
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      show ((Real.sqrt (μ x1) : ℝ) : ℂ) * zeta (-(x1 * d)) *
          (((Real.sqrt (ν x2) : ℝ) : ℂ) * zeta (-(x2 * d))) = ∑ a, zeta (-(a * d)) * g a (x1, x2)
      simp only [g, gVector]
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      rw [Real.sqrt_mul (hμ.1 x1), Complex.ofReal_mul]
      have hz : zeta (-((x1 + x2) * d)) = zeta (-(x1 * d)) * zeta (-(x2 * d)) := by
        rw [← RegevRecon_eq_zeta_add]; congr 1; ring
      rw [hz]; ring
    ext i
    have hlin : qditAct V (∑ a, zeta (-(a * d)) • g a) i =
        ∑ a, zeta (-(a * d)) * qditAct V (g a) i := by
      rw [hact, inner_sum]
      simp only [hact, inner_smul_right]
    rw [hdecomp, hlin]
    simp only [hg]
    obtain ⟨i1, i2⟩ := i
    show ∑ a, zeta (-(a * d)) * (if (i1, i2) = (a, 0) then _ else 0) =
      if i2 = 0 then ((Real.sqrt (conv μ ν i1) : ℝ) : ℂ) * zeta (-(i1 * d)) else 0
    by_cases h2 : i2 = 0
    · subst h2
      rw [if_pos rfl, Finset.sum_eq_single i1]
      · simp [mul_comm]
      · intro a _ ha; rw [if_neg (by intro h; exact ha (Prod.ext_iff.1 h).1.symm)]; simp
      · simp
    · rw [if_neg h2]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [if_neg (by intro h; exact h2 (Prod.ext_iff.1 h).2)]; simp
