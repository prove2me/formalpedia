-- Prove2me | solution 1 for ConstructiveMOE.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:56:09.852602+00:00
-- url     : https://prove2.me/submissions/59b8c392-79e7-4f8b-92fc-259ad732bf67

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix
open scoped MatrixOrder ComplexOrder

namespace ConstructiveMOE
namespace Sol41

theorem tensorMap_kraus {n k ι : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype ι]
    (Φ : Matrix n n ℂ → Matrix k k ℂ) (K : ι → Matrix k n ℂ)
    (hΦ : ∀ a b i j, Φ (Matrix.single a b 1) i j = ∑ g, K g i a * star (K g j b))
    (s : ℕ) (X : Matrix (n × Fin s) (n × Fin s) ℂ) :
    tensorMap Φ (id : Matrix (Fin s) (Fin s) ℂ → Matrix (Fin s) (Fin s) ℂ) X =
      ∑ g, (kroneckerMap (· * ·) (K g) (1 : Matrix (Fin s) (Fin s) ℂ)) * X *
        (kroneckerMap (· * ·) (K g) (1 : Matrix (Fin s) (Fin s) ℂ))ᴴ := by
  ext ⟨i, c⟩ ⟨j, e⟩
  simp only [tensorMap, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, hΦ, id,
    Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, one_apply, single_apply,
    smul_eq_mul]
  simp [apply_ite, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]; enter [2, b]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun g _ => ?_
  ring


theorem trace_single_mul {n : Type*} [Fintype n] [DecidableEq n] (P Q : Matrix n n ℂ) (a b : n) :
    (P * Matrix.single a b 1 * Qᴴ).trace = ∑ x, P x a * star (Q x b) := by
  simp [Matrix.trace, Matrix.mul_apply, single_apply, conjTranspose_apply, ite_and]

theorem dampedChannel_isChannel {ι n : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype n] [DecidableEq n]
    (W : ι → Matrix n n ℂ) (F : Matrix n n ℂ) (hW : ∀ s, (W s)ᴴ * W s = 1)
    (hF : F.IsHermitian) (hF1 : (1 - F * F).PosSemidef) : IsChannel (dampedChannel W F) := by
  refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, ?_, fun ρ => ?_⟩
  · ext s t
    simp only [dampedChannel, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul, trace_add]
    split_ifs <;> ring
  · ext s t
    simp only [dampedChannel, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul,
      trace_smul, smul_eq_mul]
    split_ifs <;> ring
  · obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF1.nonneg
    rw [star_eq_conjTranspose] at hC
    set c : ℂ := (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) with hcdef
    have hcc : c * star c = (Fintype.card ι : ℂ)⁻¹ := by
      rw [hcdef, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
      push_cast; rfl
    let K : n ⊕ (ι × n) → Matrix ι n ℂ := fun g => match g with
      | Sum.inl x => Matrix.of fun s a => c * (W s * F) x a
      | Sum.inr (u, x) => Matrix.of fun s a => if s = u then c * C x a else 0
    intro s X hX
    rw [tensorMap_kraus _ K]
    · exact posSemidef_sum _ fun g _ => hX.mul_mul_conjTranspose_same _
    · intro a b i j
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [K, Matrix.of_apply, dampedChannel]
      have e1 : W i * F * Matrix.single a b 1 * F * (W j)ᴴ =
          (W i * F) * Matrix.single a b 1 * (W j * F)ᴴ := by
        rw [conjTranspose_mul, hF.eq, Matrix.mul_assoc _ _ (W j)ᴴ]
      have e2 : ((1 - F * F) * Matrix.single a b 1).trace = ∑ x, C x a * star (C x b) := by
        rw [hC]
        simp [Matrix.trace, Matrix.mul_apply, single_apply, conjTranspose_apply, ite_and, mul_comm]
      rw [e1, trace_single_mul, e2]
      congr 1
      · rw [← hcc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul']; ring
      · split_ifs with hij
        · subst hij
          rw [Finset.sum_eq_single i (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
          simp only [if_true]
          rw [← hcc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_mul']; ring
        · symm
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases hx : i = x
          · subst hx; simp only [if_true, if_neg (Ne.symm hij), star_zero, mul_zero]
          · simp [hx]
  · have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h1 : ∀ s, (W s * F * ρ * F * (W s)ᴴ).trace = (F * F * ρ).trace := by
      intro s
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW s,
        Matrix.one_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
    rw [Matrix.trace]
    simp only [dampedChannel, Matrix.diag_apply, Matrix.of_apply, if_true, h1]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      nsmul_eq_mul, Matrix.sub_mul, trace_sub, Matrix.one_mul]
    field_simp
    ring


theorem lamG_unitary {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ] (g : Γ) :
    (lamG g)ᴴ * lamG g = 1 := by
  ext x y
  simp [lamG, Matrix.mul_apply, conjTranspose_apply, one_apply]
  exact if_congr eq_comm rfl rfl

theorem TA_isHermitian (k m : ℕ) [NeZero k] (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian) :
    (TA k m A).IsHermitian := by
  unfold TA
  rw [IsHermitian, conjTranspose_sum]
  simp only [conjTranspose_sum, apply_ite conjTranspose, conjTranspose_zero, conjTranspose_smul,
    conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h, hA.apply]

theorem Aq_isHermitian {ι : Type*} [Fintype ι] [LinearOrder ι] (q : Pairs ι → ℤ × ℤ) :
    (Aq q).IsHermitian := by
  unfold Aq
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sum]
  congr 1
  · simp [Complex.conj_ofReal]
  · refine Finset.sum_congr rfl fun p _ => ?_
    simp only [conjTranspose_add, conjTranspose_smul, ER, EI, conjTranspose_sub,
      conjTranspose_single, star_one]
    simp only [Complex.star_def, map_intCast, map_div₀, Complex.conj_I, Complex.conj_ofReal,
      map_inv₀]
    congr 1
    · rw [add_comm]
    · rw [← neg_sub, smul_neg, neg_div, neg_smul, neg_neg]


theorem Rdamp_posSemidef (k m η : ℕ) [NeZero k] (L : ℝ) : (Rdamp k m η L).PosSemidef := by
  unfold Rdamp
  refine posSemidef_sum _ fun q _ => ?_
  have hH : ((L : ℂ)⁻¹ • TA k m (Aq q)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (TA_isHermitian k m _ (Aq_isHermitian q)).eq]
    simp [Complex.conj_ofReal]
  have : ((L : ℂ)⁻¹ • TA k m (Aq q)) ^ (2 * m) =
      (((L : ℂ)⁻¹ • TA k m (Aq q)) ^ m)ᴴ * ((L : ℂ)⁻¹ • TA k m (Aq q)) ^ m := by
    rw [conjTranspose_pow, hH.eq, ← pow_add, two_mul]
  rw [this]
  exact posSemidef_conjTranspose_mul_self _

theorem Fdamp_props (k m η : ℕ) [NeZero k] (L : ℝ) :
    (Fdamp k m η L).IsHermitian ∧ (1 - Fdamp k m η L * Fdamp k m η L).PosSemidef := by
  have hR := Rdamp_posSemidef k m η L
  set R := Rdamp k m η L
  have hS : (1 + R).PosDef := PosDef.one.add_posSemidef hR
  have hu : IsUnit (1 + R).det := (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit
  have hFh : (Fdamp k m η L).IsHermitian := hS.inv.isHermitian
  refine ⟨hFh, ?_⟩
  set F := Fdamp k m η L
  have h1 : F * (1 + R) = 1 := nonsing_inv_mul _ hu
  have h2 : (1 + R) * F = 1 := mul_nonsing_inv _ hu
  have key : 1 - F * F = Fᴴ * (R + R + Rᴴ * R) * F := by
    rw [hFh.eq, hR.isHermitian.eq]
    have : R + R + R * R = (1 + R) * (1 + R) - 1 := by noncomm_ring
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc,
      h1, Matrix.one_mul, h2]
  rw [key]
  exact ((hR.add hR).add (posSemidef_conjTranspose_mul_self R)).conjTranspose_mul_mul_same F


end Sol41
end ConstructiveMOE

open ConstructiveMOE ConstructiveMOE.Sol41

theorem solution (k m η : ℕ) [NeZero k] (L : ℝ) (hk : ∃ s : ℕ, 1 ≤ s ∧ k = 2 ^ s) (hm : 1 ≤ m)
    (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < (η : ℝ)) (hL : 3 < L) :
    IsChannel (Phi k m η L) :=
  dampedChannel_isChannel (Ugen k m) (Fdamp k m η L) (fun _ => lamG_unitary _) (Fdamp_props k m η L).1
    (Fdamp_props k m η L).2

