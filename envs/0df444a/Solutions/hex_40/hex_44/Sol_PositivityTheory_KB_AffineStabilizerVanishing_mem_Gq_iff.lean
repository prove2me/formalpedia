-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.mem_Gq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:10.186744+00:00
-- url     : https://prove2.me/submissions/8ec65a5b-311f-41b4-91db-abb31f1e83a6

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
import Theorems.hex_43.hex_6e.Thm_PositivityTheory_KB_AffineStabilizerVanishing_qel_coe
import Theorems.hex_59.hex_b9.Thm_PositivityTheory_KB_AffineStabilizerVanishing_toK_coe
import Theorems.hex_5c.hex_af.Thm_PositivityTheory_KB_AffineStabilizerVanishing_algebraMap_inj
import Theorems.hex_c3.hex_90.Thm_P2M_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff__4cb89c9760e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (N : ℕ) (π : 𝓞 L) (hπ : π ≠ 0) (γ : Gm L N) :
    γ ∈ Gq (toK L N) (qel L N π hπ) ↔
      ∀ i j : Fin N, (j : ℕ) = 0 → (i : ℕ) ≠ 0 → (γ : Matrix (Fin N) (Fin N) (𝓞 L)) i j ∈ Ideal.span {π} := by
  rw [mem_Gq_iff']
  constructor
  · rintro ⟨δ, h⟩ i j hj hi
    have e := congrArg (fun g : GL (Fin N) L => (g : Matrix (Fin N) (Fin N) L) i j) h
    simp only [Units.val_mul, qel_coe, Matrix.mul_diagonal, Matrix.diagonal_mul, hj, hi, if_true,
      if_false, toK_coe, one_mul] at e
    rw [Ideal.mem_span_singleton']
    refine ⟨(δ : Matrix (Fin N) (Fin N) (𝓞 L)) i j, algebraMap_inj ?_⟩
    rw [map_mul]
    exact e
  · intro h
    have hd : ∀ i j : Fin N, (j : ℕ) = 0 ∧ (i : ℕ) ≠ 0 →
        ∃ a : 𝓞 L, a * π = (γ : Matrix (Fin N) (Fin N) (𝓞 L)) i j := fun i j hij =>
      Ideal.mem_span_singleton'.1 (h i j hij.1 hij.2)
    let M : Matrix (Fin N) (Fin N) (𝓞 L) := Matrix.of fun i j =>
      if hij : (j : ℕ) = 0 ∧ (i : ℕ) ≠ 0 then Classical.choose (hd i j hij)
      else if (i : ℕ) = 0 ∧ (j : ℕ) ≠ 0 then π * (γ : Matrix (Fin N) (Fin N) (𝓞 L)) i j
      else (γ : Matrix (Fin N) (Fin N) (𝓞 L)) i j
    have hM : M.map (algebraMap (𝓞 L) L) * diagonal (fun i : Fin N => if (i : ℕ) = 0 then (π : L) else 1) =
        diagonal (fun i : Fin N => if (i : ℕ) = 0 then (π : L) else 1) *
          (γ : Matrix (Fin N) (Fin N) (𝓞 L)).map (algebraMap (𝓞 L) L) := by
      ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, M, Matrix.of_apply]
      by_cases hj : (j : ℕ) = 0 <;> by_cases hi : (i : ℕ) = 0
      · rw [dif_neg (by tauto), if_neg (by tauto), if_pos hj, if_pos hi, mul_comm]
      · rw [dif_pos ⟨hj, hi⟩, if_pos hj, if_neg hi, one_mul]
        have hs := Classical.choose_spec (hd i j ⟨hj, hi⟩)
        calc _ = algebraMap (𝓞 L) L (Classical.choose (hd i j ⟨hj, hi⟩) * π) := by rw [map_mul]
          _ = _ := by rw [hs]
      · rw [dif_neg (by tauto), if_pos ⟨hi, hj⟩, if_neg hj, if_pos hi, mul_one, map_mul]
      · rw [dif_neg (by tauto), if_neg (by tauto), if_neg hj, if_neg hi, mul_one, one_mul]
    have hdet : M.det = (γ : Matrix (Fin N) (Fin N) (𝓞 L)).det := by
      apply algebraMap_inj
      have e := congrArg Matrix.det hM
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm] at e
      have hne : (diagonal (fun i : Fin N => if (i : ℕ) = 0 then (π : L) else 1)).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
        split_ifs
        · exact fun h0 => hπ (algebraMap_inj (by simpa using h0))
        · exact one_ne_zero
      have e' := mul_left_cancel₀ hne e
      rw [RingHom.map_det, RingHom.map_det]
      exact e'
    have hu : IsUnit M.det := hdet ▸ Matrix.isUnits_det_units γ
    refine ⟨⟨M, M⁻¹, Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu⟩, ?_⟩
    apply Units.ext
    simp only [Units.val_mul, qel_coe]
    exact hM
end PositivityTheory.KB.AffineStabilizerVanishing
