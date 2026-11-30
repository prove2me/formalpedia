-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.map_conjT
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:26:40.46018+00:00
-- url     : https://prove2.me/submissions/722b5393-dcc4-4dcc-b4f7-e3a846d89e76

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
open scoped ComplexOrder

section
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}

theorem aux_map_inv (f : L →+* ℂ) (M : Matrix (Fin n) (Fin n) L) (h : M.det ≠ 0) :
    f.mapMatrix M⁻¹ = (f.mapMatrix M)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), map_one]

theorem aux_map_conjT (f : L →+* ℂ) (M : Matrix (Fin n) (Fin n) L) :
    f.mapMatrix (ReciprocityTheory.Aut.conjT (IsCMField.complexConj L : L →+* L) M) = (f.mapMatrix M)ᴴ := by
  ext i j
  show f (IsCMField.complexConj L (M j i)) = star (f (M j i))
  exact IsCMField.complexEmbedding_complexConj L f (M j i)

theorem aux_skew_star (b : Matrix (Fin n) (Fin n) L) :
    ReciprocityTheory.Aut.conjT (IsCMField.complexConj L : L →+* L) (skewL b) = -skewL b := by
  ext i j
  show IsCMField.complexConj L (b j i - IsCMField.complexConj L (b i j))
    = -(b i j - IsCMField.complexConj L (b j i))
  rw [map_sub, IsCMField.complexConj_apply_apply]; ring

theorem aux_skew_unit (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) : (1 + X).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at hv
  have h1 : star v ⬝ᵥ v + star v ⬝ᵥ (X *ᵥ v) = 0 := by rw [← dotProduct_add, hv, dotProduct_zero]
  have h2 : star (star v ⬝ᵥ (X *ᵥ v)) = -(star v ⬝ᵥ (X *ᵥ v)) := by
    have e := Matrix.star_dotProduct_star (X *ᵥ v) (star v)
    rw [star_star] at e
    rw [← e, Matrix.star_mulVec, hX, Matrix.vecMul_neg, neg_dotProduct, ← Matrix.dotProduct_mulVec]
  have h3 : star (star v ⬝ᵥ v) = star v ⬝ᵥ v := by
    have e := Matrix.star_dotProduct_star v (star v)
    rw [star_star] at e
    exact e.symm
  have h4 : star v ⬝ᵥ v = 0 := by
    have e : star v ⬝ᵥ (X *ᵥ v) = -(star v ⬝ᵥ v) := by linear_combination h1
    rw [e, star_neg, h3, neg_neg] at h2
    have : (2 : ℂ) * (star v ⬝ᵥ v) = 0 := by linear_combination -h2
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  exact hv0 (dotProduct_star_self_eq_zero.mp h4)

theorem aux_det_one_add (b : Matrix (Fin n) (Fin n) L) : (1 + skewL b).det ≠ 0 := by
  obtain ⟨f⟩ : Nonempty (L →+* ℂ) := inferInstance
  intro h
  have h1 : (f.mapMatrix (1 + skewL b)).det = 0 := by rw [← RingHom.map_det, h, map_zero]
  rw [map_add, map_one] at h1
  refine aux_skew_unit _ ?_ h1
  rw [← aux_map_conjT, aux_skew_star, map_neg]

theorem aux_det_one_sub (b : Matrix (Fin n) (Fin n) L) : (1 - skewL b).det ≠ 0 := by
  have e : ReciprocityTheory.Aut.conjT (IsCMField.complexConj L : L →+* L) (1 + skewL b) = 1 - skewL b := by
    have h0 := aux_skew_star b
    unfold ReciprocityTheory.Aut.conjT at h0 ⊢
    rw [Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_add,
      Matrix.transpose_one, h0, ← sub_eq_add_neg]
  rw [← e]
  unfold ReciprocityTheory.Aut.conjT
  rw [Matrix.det_transpose]
  have := RingHom.map_det (IsCMField.complexConj L : L →+* L) (1 + skewL b)
  rw [RingHom.mapMatrix_apply] at this
  rw [← this]
  intro h
  exact aux_det_one_add b ((map_eq_zero (IsCMField.complexConj L : L →+* L)).mp h)

theorem aux_det_cay (b : Matrix (Fin n) (Fin n) L) : (cay (skewL b)).det ≠ 0 := by
  unfold cay
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (aux_det_one_sub b) (inv_ne_zero (aux_det_one_add b))

theorem aux_conjT_mul (σ : L →+* L) (A B : Matrix (Fin n) (Fin n) L) :
    ReciprocityTheory.Aut.conjT σ (A * B) = ReciprocityTheory.Aut.conjT σ B * ReciprocityTheory.Aut.conjT σ A := by
  unfold ReciprocityTheory.Aut.conjT
  rw [Matrix.map_mul, Matrix.transpose_mul]

theorem aux_cay_mem (b : Matrix (Fin n) (Fin n) L) :
    cay (skewL b) * ReciprocityTheory.Aut.conjT (IsCMField.complexConj L : L →+* L) (cay (skewL b)) = 1 := by
  set X := skewL b with hXdef
  set σ : L →+* L := (IsCMField.complexConj L : L →+* L) with hσ
  have hp : IsUnit (1 + X).det := isUnit_iff_ne_zero.mpr (aux_det_one_add b)
  have hm : IsUnit (1 - X).det := isUnit_iff_ne_zero.mpr (aux_det_one_sub b)
  have hs : ReciprocityTheory.Aut.conjT σ X = -X := aux_skew_star b
  have cadd : ∀ A B : Matrix (Fin n) (Fin n) L, ReciprocityTheory.Aut.conjT σ (A + B)
      = ReciprocityTheory.Aut.conjT σ A + ReciprocityTheory.Aut.conjT σ B := by
    intro A B; unfold ReciprocityTheory.Aut.conjT; rw [Matrix.map_add _ (map_add _), Matrix.transpose_add]
  have cone : ReciprocityTheory.Aut.conjT σ (1 : Matrix (Fin n) (Fin n) L) = 1 := by
    unfold ReciprocityTheory.Aut.conjT; rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  have c1 : ReciprocityTheory.Aut.conjT σ (1 + X) = 1 - X := by rw [cadd, cone, hs, ← sub_eq_add_neg]
  have c2 : ReciprocityTheory.Aut.conjT σ (1 - X) = 1 + X := by
    have : (1 - X) = 1 + (-X) := sub_eq_add_neg _ _
    have cneg : ReciprocityTheory.Aut.conjT σ (-X) = X := by
      have h0 : ReciprocityTheory.Aut.conjT σ (-X) = -ReciprocityTheory.Aut.conjT σ X := by
        ext i j; show σ (-(X j i)) = -(σ (X j i)); rw [map_neg]
      rw [h0, hs, neg_neg]
    rw [this, cadd, cone, cneg]
  have c3 : ReciprocityTheory.Aut.conjT σ (1 + X)⁻¹ = (1 - X)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← c1, ← aux_conjT_mul, Matrix.nonsing_inv_mul _ hp, cone]
  unfold cay
  rw [aux_conjT_mul, c3, c2]
  have comm : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by noncomm_ring
  have key : (1 + X)⁻¹ * (1 - X)⁻¹ = (1 - X)⁻¹ * (1 + X)⁻¹ := by
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, comm]
  calc (1 - X) * (1 + X)⁻¹ * ((1 - X)⁻¹ * (1 + X))
      = (1 - X) * ((1 + X)⁻¹ * (1 - X)⁻¹) * (1 + X) := by simp only [Matrix.mul_assoc]
    _ = ((1 - X) * (1 - X)⁻¹) * ((1 + X)⁻¹ * (1 + X)) := by rw [key]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hm, Matrix.nonsing_inv_mul _ hp, Matrix.mul_one]

theorem aux_map_skew (b : Matrix (Fin n) (Fin n) L) (w : InfinitePlace L) :
    w.embedding.mapMatrix (skewL b) = skewOf (zOf b) w := by
  ext i j
  show w.embedding (b i j - IsCMField.complexConj L (b j i)) = w.embedding (b i j) - star (w.embedding (b j i))
  rw [map_sub]
  congr 1
  exact IsCMField.complexEmbedding_complexConj L w.embedding (b j i)

theorem aux_map_cay (b : Matrix (Fin n) (Fin n) L) (w : InfinitePlace L) :
    w.embedding.mapMatrix (cay (skewL b)) = cay (skewOf (zOf b) w) := by
  unfold cay
  rw [map_mul, map_sub, map_one, aux_map_inv _ _ (aux_det_one_add b), map_add, map_one, aux_map_skew]

theorem aux_ratPt_cay (b : Matrix (Fin n) (Fin n) L) :
    ratPt (cay (skewL b)) = cpt (fun w => cay (skewOf (zOf b) w)) := by
  funext p
  obtain ⟨τ, i, j⟩ := p
  unfold ratPt cpt
  have key : (InfinitePlace.mk τ).embedding.mapMatrix (cay (skewL b)) i j
      = cay (skewOf (zOf b) (InfinitePlace.mk τ)) i j := by rw [aux_map_cay]
  simp only
  split_ifs with h
  · rw [← key]
    show τ _ = (InfinitePlace.mk τ).embedding _
    rw [← h]
  · rw [← key]
    have h' : (InfinitePlace.mk τ).embedding = ComplexEmbedding.conjugate τ := by
      rcases InfinitePlace.embedding_mk_eq τ with h1 | h1
      · exact absurd h1.symm h
      · exact h1
    show τ _ = star ((InfinitePlace.mk τ).embedding _)
    rw [h', ComplexEmbedding.conjugate_coe_eq]
    simp
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
variable [IsCMField L]
theorem _root_.solution (f : L →+* ℂ) (M : Matrix (Fin n) (Fin n) L) :
    f.mapMatrix (conjT (IsCMField.complexConj L : L →+* L) M) = (f.mapMatrix M)ᴴ  := by
  exact aux_map_conjT f M

