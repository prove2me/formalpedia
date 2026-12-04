-- Prove2me | solution 1 for TrDegJac.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:35:34.876396+00:00
-- url     : https://prove2.me/submissions/33761a26-3868-493e-b3d0-455f1deee70a

import Mathlib

theorem solution {F : Type*} [Field F] {n : ℕ} (B S : Set (MvPolynomial (Fin n) F))
    (hBfin : B.Finite) (hSfin : S.Finite)
    (hB : IsTranscendenceBasis F ((↑) : B → MvPolynomial (Fin n) F))
    (hS : AlgebraicIndependent F ((↑) : S → MvPolynomial (Fin n) F))
    (hcard : S.ncard < B.ncard) :
    ∃ q ∈ B, q ∉ S ∧
      AlgebraicIndependent F
        ((↑) : ↥(insert q S : Set (MvPolynomial (Fin n) F)) → MvPolynomial (Fin n) F) := by
  have hBi : (AlgebraicIndependent.matroid F (MvPolynomial (Fin n) F)).Indep B :=
    (AlgebraicIndependent.matroid_isBase_iff.mpr hB).indep
  have hSi : (AlgebraicIndependent.matroid F (MvPolynomial (Fin n) F)).Indep S := hS
  have hlt : S.encard < B.encard := by
    rw [← hSfin.cast_ncard_eq, ← hBfin.cast_ncard_eq]
    exact_mod_cast hcard
  obtain ⟨q, ⟨hqB, hqS⟩, hins⟩ := hSi.augment hBi hlt
  exact ⟨q, hqB, hqS, hins⟩
