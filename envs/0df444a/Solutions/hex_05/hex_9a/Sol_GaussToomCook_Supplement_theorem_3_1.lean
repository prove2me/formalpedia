-- Prove2me | solution 1 for GaussToomCook.Supplement.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:40:54.075149+00:00
-- url     : https://prove2.me/submissions/4d625bca-001e-4b7c-98fc-cbab46001c4e

import Mathlib
import Definitions.hex_37.hex_39.Def_GaussToomCook_IsEvalPoints
import Definitions.hex_8c.hex_c4.Def_GaussToomCook_vandMatrix
import Definitions.hex_73.hex_5e.Def_GaussToomCook_Supplement_tcPoly

open MvPolynomial
open GaussToomCook.Supplement

namespace P2M_059af0f5

lemma aeval_tcPoly {S : Type*} [CommRing S] (k : ℕ) (A : Fin k → ℤ) (x y : S) :
    aeval ![x, y] (tcPoly k A) = ∑ j : Fin k, (A j : S) * (x ^ (j : ℕ) * y ^ (k - 1 - j)) := by
  simp [tcPoly, aeval_monomial, Finsupp.prod_add_index', pow_add]

lemma eval_tcPoly (k : ℕ) (A : Fin k → ℤ) (x y : ℤ) :
    eval ![x, y] (tcPoly k A) = ∑ j : Fin k, A j * (x ^ (j : ℕ) * y ^ (k - 1 - j)) := by
  simp [tcPoly, eval_monomial, Finsupp.prod_add_index', pow_add]

lemma prodCoeff_eq (k : ℕ) (A B : Fin k → ℤ) (m : Fin (2 * k - 1)) :
    prodCoeff k A B m = ∑ j : Fin k, ∑ j' : Fin k, if (j : ℕ) + j' = m then A j * B j' else 0 := by
  unfold prodCoeff tcPoly
  rw [Finset.sum_mul_sum, coeff_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coeff_sum]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  rw [monomial_mul, coeff_monomial]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (fun f => f 0) h
    simp at this
    omega
  · intro h
    ext i
    fin_cases i <;> simp <;> omega

lemma sum_prodCoeff {S : Type*} [CommRing S] (k : ℕ) (A B : Fin k → ℤ) (x y : S) :
    ∑ m : Fin (2 * k - 1), (x ^ (m : ℕ) * y ^ (2 * k - 1 - 1 - m)) * ((prodCoeff k A B m : ℤ) : S) =
      aeval ![x, y] (tcPoly k A) * aeval ![x, y] (tcPoly k B) := by
  rw [aeval_tcPoly, aeval_tcPoly, Finset.sum_mul_sum]
  simp_rw [prodCoeff_eq]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j' _ => ?_)
  have hj := j.isLt
  have hj' := j'.isLt
  rw [Fintype.sum_eq_single ⟨(j : ℕ) + j', by omega⟩]
  · rw [if_pos (by simp)]
    have h1 : 2 * k - 1 - 1 - ((j : ℕ) + j') = (k - 1 - j) + (k - 1 - j') := by omega
    rw [h1, pow_add, pow_add]
    ring
  · intro m hm
    rw [if_neg]
    · simp
    · intro h
      apply hm
      ext
      simp [h]

end P2M_059af0f5

open P2M_059af0f5

theorem solution (k : ℕ) (hk : 0 < k) (r s : ℕ) (e : Fin r ⊕ (Fin s ⊕ Fin s) ≃ Fin (2 * k - 1))
    (T : Fin (2 * k - 1) → GaussianInt × GaussianInt) (hT : GaussToomCook.IsEvalPoints k T)
    (R : Fin r → ℤ × ℤ) (S : Fin s → GaussianInt × GaussianInt)
    (hR : ∀ i, T (e (Sum.inl i)) = (((R i).1 : GaussianInt), ((R i).2 : GaussianInt)))
    (hS : ∀ i, T (e (Sum.inr (Sum.inl i))) = S i)
    (hSbar : ∀ i, T (e (Sum.inr (Sum.inr i))) = (star (S i).1, star (S i).2))
    (M : ℤ) (hM : 0 < M) (a b : ℤ) (A B : Fin k → ℤ)
    (ha : a = ∑ j : Fin k, A j * M ^ (j : ℕ)) (hb : b = ∑ j : Fin k, B j * M ^ (j : ℕ)) :
    (∀ c : Fin (2 * k - 1) → ℂ,
        (∀ x : Fin r ⊕ (Fin s ⊕ Fin s),
            ∑ j, GaussianInt.toComplex (GaussToomCook.vandMatrix k T (e x) j) * c j =
              match x with
              | Sum.inl i =>
                  ((eval ![(R i).1, (R i).2] (tcPoly k A) *
                      eval ![(R i).1, (R i).2] (tcPoly k B) : ℤ) : ℂ)
              | Sum.inr (Sum.inl i) =>
                  GaussianInt.toComplex
                    (aeval ![(S i).1, (S i).2] (tcPoly k A) * aeval ![(S i).1, (S i).2] (tcPoly k B))
              | Sum.inr (Sum.inr i) =>
                  starRingEnd ℂ (GaussianInt.toComplex
                    (aeval ![(S i).1, (S i).2] (tcPoly k A) *
                      aeval ![(S i).1, (S i).2] (tcPoly k B)))) ↔
          ∀ j, c j = ((prodCoeff k A B j : ℤ) : ℂ)) ∧
      ∑ j : Fin (2 * k - 1), prodCoeff k A B j * M ^ (j : ℕ) = a * b := by
  have hV : ∀ i j, GaussToomCook.vandMatrix k T i j =
      (T i).1 ^ (j : ℕ) * (T i).2 ^ (2 * k - 1 - 1 - (j : ℕ)) := by
    intro i j
    simp only [GaussToomCook.vandMatrix, Matrix.projVandermonde_apply, Fin.val_rev]
    congr 2
    omega
  have key : ∀ x y : GaussianInt, ∑ j : Fin (2 * k - 1),
      GaussianInt.toComplex (x ^ (j : ℕ) * y ^ (2 * k - 1 - 1 - (j : ℕ))) *
        ((prodCoeff k A B j : ℤ) : ℂ) =
      GaussianInt.toComplex (aeval ![x, y] (tcPoly k A) * aeval ![x, y] (tcPoly k B)) := by
    intro x y
    rw [← sum_prodCoeff, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [map_mul, map_intCast]
  have hex : ∀ x : Fin r ⊕ (Fin s ⊕ Fin s),
      ∑ j, GaussianInt.toComplex (GaussToomCook.vandMatrix k T (e x) j) *
          ((prodCoeff k A B j : ℤ) : ℂ) =
        match x with
        | Sum.inl i =>
            ((eval ![(R i).1, (R i).2] (tcPoly k A) *
                eval ![(R i).1, (R i).2] (tcPoly k B) : ℤ) : ℂ)
        | Sum.inr (Sum.inl i) =>
            GaussianInt.toComplex
              (aeval ![(S i).1, (S i).2] (tcPoly k A) * aeval ![(S i).1, (S i).2] (tcPoly k B))
        | Sum.inr (Sum.inr i) =>
            starRingEnd ℂ (GaussianInt.toComplex
              (aeval ![(S i).1, (S i).2] (tcPoly k A) *
                aeval ![(S i).1, (S i).2] (tcPoly k B))) := by
    rintro (i | i | i)
    · simp only [hV, hR]
      rw [key, ← map_intCast GaussianInt.toComplex]
      congr 1
      rw [eval_tcPoly, eval_tcPoly, aeval_tcPoly, aeval_tcPoly]
      push_cast
      rfl
    · simp only [hV, hS]
      rw [key]
    · simp only [hV, hSbar]
      rw [key, ← GaussianInt.toComplex_star]
      congr 1
      rw [aeval_tcPoly, aeval_tcPoly, aeval_tcPoly, aeval_tcPoly]
      simp [star_sum, star_mul', star_pow, star_intCast]
  have hdet : (GaussToomCook.vandMatrix k T).det ≠ 0 := by
    rw [GaussToomCook.vandMatrix, Matrix.det_projVandermonde]
    refine Finset.prod_ne_zero_iff.mpr (fun i _ => Finset.prod_ne_zero_iff.mpr (fun j hj => ?_))
    exact hT.2 j i (ne_of_gt (Finset.mem_Ioi.mp hj))
  have hdetC : ((GaussianInt.toComplex).mapMatrix (GaussToomCook.vandMatrix k T)).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h
    apply hdet
    apply GaussianInt.toComplex_injective
    rw [h, map_zero]
  refine ⟨fun c => ⟨fun hc => ?_, fun hc => ?_⟩, ?_⟩
  · have hsub : Matrix.mulVec ((GaussianInt.toComplex).mapMatrix (GaussToomCook.vandMatrix k T))
        (c - fun j => ((prodCoeff k A B j : ℤ) : ℂ)) = 0 := by
      funext i
      obtain ⟨x, rfl⟩ := e.surjective i
      simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
        Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      rw [hc x, hex x, sub_self]
    have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetC hsub
    intro j
    have := congrFun h0 j
    simpa [sub_eq_zero] using this
  · have hc' : c = fun j => ((prodCoeff k A B j : ℤ) : ℂ) := funext hc
    subst hc'
    exact hex
  · have := sum_prodCoeff k A B M (1 : ℤ)
    rw [aeval_tcPoly, aeval_tcPoly] at this
    simp only [one_pow, mul_one, Int.cast_id] at this
    rw [ha, hb, ← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
