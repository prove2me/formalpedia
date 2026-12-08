-- Prove2me | solution 1 for ConstTimeSurgeryHGP.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:38:13.341276+00:00
-- url     : https://prove2.me/submissions/7e50cfe6-e7b2-42af-a89f-f7e5b3497868

import Mathlib

theorem solution {M t : ℕ} (b : Fin t → Fin M → ZMod 2) (hb : LinearIndependent (ZMod 2) b) :
    Module.finrank (ZMod 2) (LinearMap.ker (Matrix.of b).mulVecLin) = M - t ∧
      ∀ (nC mC mD nD : ℕ) (j : Fin t) (x : Fin M → ZMod 2),
        x ∈ LinearMap.ker (Matrix.of b).mulVecLin →
        ∀ (c : Fin nC → ZMod 2) (dbar : Fin mD → ZMod 2) (g : Fin nC) (l : Fin mD),
          (Sum.elim (fun q : (Fin M × Fin nC) × Fin mD =>
              x q.1.1 * (Pi.single g 1 : Fin nC → ZMod 2) q.1.2 * dbar q.2)
              (0 : (Fin M × Fin mC) × Fin nD → ZMod 2)) ⬝ᵥ
            (Sum.elim (fun q : (Fin M × Fin nC) × Fin mD =>
              b j q.1.1 * c q.1.2 * (Pi.single l 1 : Fin mD → ZMod 2) q.2)
              (0 : (Fin M × Fin mC) × Fin nD → ZMod 2)) = 0 := by
  constructor
  · have hrank : (Matrix.of b).rank = t := by
      rw [Matrix.rank_eq_finrank_span_row]
      convert finrank_span_eq_card hb using 1
      · rfl
      · simp
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.of b).mulVecLin
    rw [← Matrix.rank, hrank, Module.finrank_fin_fun] at hrn
    omega
  · intro nC mC mD nD j x hx c dbar g l
    have hxj : ∑ i, b j i * x i = 0 := by
      have h := congrFun (LinearMap.mem_ker.mp hx) j
      simpa [Matrix.mulVec, dotProduct] using h
    rw [sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
    simp only [dotProduct, Fintype.sum_prod_type, Pi.single_apply]
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    calc ∑ i, x i * dbar l * (b j i * c g) = (∑ i, b j i * x i) * (c g * dbar l) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hxj, zero_mul]
