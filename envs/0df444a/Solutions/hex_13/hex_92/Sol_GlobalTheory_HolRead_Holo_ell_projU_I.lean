-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.ell_projU_I
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:20:14.307696+00:00
-- url     : https://prove2.me/submissions/8f5301f3-00fb-4de1-b941-5fb0c9c3aae1

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
theorem solution [NumberField E] [IsCMField E] (X : Data E r) (ℓ : Frame X.Ψ r →L[ℝ] ℂ)
    (h : ∀ (τ : X.Ψ) (c d : Fin r), c < d → ∀ Z ∈ unitLie X, ∀ Z' ∈ unitLie X,
      Z + Complex.I • Z' = unitFr τ c d → ℓ Z + Complex.I * ℓ Z' = 0) (W : Frame X.Ψ r) :
    ℓ (projU X.Ψ r X.p0 (Complex.I • W)) = Complex.I * ℓ (projU X.Ψ r X.p0 W) := by
  have hp : ∀ (W : Frame X.Ψ r) τ a b, projU X.Ψ r X.p0 W τ a b = if b < a then W τ a b else
      if a < b then -((sgn X.p0 a : ℝ) : ℂ) * ((sgn X.p0 b : ℝ) : ℂ) * (starRingEnd ℂ) (W τ b a) else 0 :=
    fun _ _ _ _ => rfl
  have hs : ∀ a : ℕ, ((sgn X.p0 a : ℝ) : ℂ) * ((sgn X.p0 a : ℝ) : ℂ) = 1 := by
    intro a; unfold sgn; split_ifs <;> simp
  have hmem : ∀ W : Frame X.Ψ r, projU X.Ψ r X.p0 W ∈ unitLie X := by
    intro W τ
    ext a b
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply]
    simp only [mat, Matrix.of_apply, hp, Matrix.zero_apply]
    rcases lt_trichotomy a b with hab | hab | hab
    · simp only [hab, if_true, not_lt.2 hab.le, if_false]
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal]
      linear_combination (-(starRingEnd ℂ) (W τ b a) * ((sgn X.p0 b : ℝ) : ℂ)) * hs a
    · subst hab; simp
    · simp only [hab, if_true, not_lt.2 hab.le, if_false]
      simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      linear_combination (-(W τ a b) * ((sgn X.p0 a : ℝ) : ℂ)) * hs b
  have hsm : ∀ (t : ℝ) (Z : Frame X.Ψ r), Z ∈ unitLie X → t • Z ∈ unitLie X := by
    intro t Z hZ τ
    have h := hZ τ
    have hm : mat (t • Z) τ = (t : ℂ) • mat Z τ := by ext a b; simp [mat, Complex.real_smul]
    rw [hm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [← smul_add, h, smul_zero]
  have key : ∀ τ a b, ℓ (projU X.Ψ r X.p0 (Complex.I • unitFr τ a b)) =
      Complex.I * ℓ (projU X.Ψ r X.p0 (unitFr τ a b)) := by
    intro τ a b
    by_cases hba : b < a
    · set A := projU X.Ψ r X.p0 (unitFr τ a b)
      set B := projU X.Ψ r X.p0 (Complex.I • unitFr τ a b)
      set ρ : ℝ := -(sgn X.p0 a * sgn X.p0 b) / 2 with hρ
      have hE : ρ • A + Complex.I • (ρ • B) = unitFr τ b a := by
        funext τ' i j
        simp only [A, B, Pi.add_apply, Pi.smul_apply, hp, unitFr, Complex.real_smul, smul_eq_mul, hρ]
        by_cases h1 : τ' = τ
        · subst h1
          rcases lt_trichotomy i j with hij | hij | hij
          · have := hs a; have := hs b
            by_cases h2 : i = b ∧ j = a
            · obtain ⟨rfl, rfl⟩ := h2
              simp [hij, not_lt.2 hij.le]
              have hi := hs i
              have hj := hs j
              linear_combination ((((sgn X.p0 (j:ℕ)) : ℝ) : ℂ) * (((sgn X.p0 (j:ℕ)) : ℝ) : ℂ)) * hi + hj -
                (((((sgn X.p0 (i:ℕ)) : ℝ) : ℂ) * (((sgn X.p0 (j:ℕ)) : ℝ) : ℂ)) ^ 2 / 2) * Complex.I_sq
            · simp only [hij, not_lt.2 hij.le, if_true, if_false, true_and]
              have : ¬ (j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
              simp [this, h2]
          · subst hij; simp [lt_irrefl]
            intro h1 h2; rw [← h1, ← h2] at hba; exact lt_irrefl _ hba
          · simp only [hij, if_true, true_and]
            have : ¬ (i = b ∧ j = a) := by rintro ⟨rfl, rfl⟩; exact lt_asymm hij hba
            simp only [this, if_false]
            split_ifs <;> simp [Complex.ext_iff]
        · simp [h1]
      have h0 := h τ b a hba (ρ • A) (hsm ρ A (hmem _)) (ρ • B) (hsm ρ B (hmem _)) hE
      rw [ℓ.map_smul, ℓ.map_smul, Complex.real_smul, Complex.real_smul] at h0
      have hρ0 : (ρ : ℂ) ≠ 0 := by
        rw [hρ]; unfold sgn; split_ifs <;> norm_num
      have : (ρ : ℂ) * (ℓ A + Complex.I * ℓ B) = 0 := by linear_combination h0
      have h3 := (mul_eq_zero.1 this).resolve_left hρ0
      linear_combination (-Complex.I) * h3 + ℓ B * Complex.I_sq
    · have hz : ∀ c : ℂ, projU X.Ψ r X.p0 (c • unitFr τ a b) = 0 := by
        intro c
        funext τ' i j
        simp only [hp, Pi.smul_apply, unitFr, smul_eq_mul, Pi.zero_apply]
        split_ifs with h1 h2 h3 h4 <;> first
          | rfl
          | (exfalso; obtain ⟨-, h5, h6⟩ := h2; subst h5 h6; exact hba h1)
          | (exfalso; obtain ⟨-, h5, h6⟩ := h4; subst h5 h6; exact hba h3)
          | simp
      have h1 := hz Complex.I
      have h2 := hz 1
      rw [one_smul] at h2
      simp [h1, h2]
  have hI : ∀ V : Frame X.Ψ r, ℓ (projU X.Ψ r X.p0 (Complex.I • (Complex.I • V))) = -ℓ (projU X.Ψ r X.p0 V) := by
    intro V; rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_neg]
  let g : Frame X.Ψ r →ₗ[ℝ] ℂ :=
    { toFun := fun V => ℓ (projU X.Ψ r X.p0 (Complex.I • V)) - Complex.I * ℓ (projU X.Ψ r X.p0 V)
      map_add' := fun V V' => by simp only [smul_add, map_add]; ring
      map_smul' := fun t V => by
        rw [smul_comm Complex.I t V]
        simp only [map_smul, Complex.real_smul, RingHom.id_apply]; ring }
  have hgE : ∀ τ a b (z : ℂ), g (z • unitFr τ a b) = 0 := by
    intro τ a b z
    have hz : z • unitFr τ a b = z.re • unitFr τ a b + z.im • (Complex.I • unitFr τ a b) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
      congr 1
      exact (Complex.re_add_im z).symm
    have h1 : g (unitFr τ a b) = 0 := by
      show ℓ (projU X.Ψ r X.p0 (Complex.I • unitFr τ a b)) - Complex.I * ℓ (projU X.Ψ r X.p0 (unitFr τ a b)) = 0
      rw [key]; ring
    have h2 : g (Complex.I • unitFr τ a b) = 0 := by
      show ℓ (projU X.Ψ r X.p0 (Complex.I • (Complex.I • unitFr τ a b))) - Complex.I * ℓ (projU X.Ψ r X.p0 (Complex.I • unitFr τ a b)) = 0
      rw [hI, key]
      linear_combination (-ℓ (projU X.Ψ r X.p0 (unitFr τ a b))) * Complex.I_sq
    rw [hz, map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]
  have hW : W = ∑ τ, ∑ a, ∑ b, W τ a b • unitFr τ a b := by
    funext τ' a' b'
    simp only [unitFr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single τ', Finset.sum_eq_single a', Finset.sum_eq_single b']
    · simp
    all_goals first
      | (intro x _ hx; simp [Ne.symm hx])
      | (intro h; exact absurd (Finset.mem_univ _) h)
  have hg : g W = 0 := by
    rw [hW]; simp only [map_sum, hgE, Finset.sum_const_zero]
  have hg' : ℓ (projU X.Ψ r X.p0 (Complex.I • W)) - Complex.I * ℓ (projU X.Ψ r X.p0 W) = 0 := hg
  linear_combination hg'
