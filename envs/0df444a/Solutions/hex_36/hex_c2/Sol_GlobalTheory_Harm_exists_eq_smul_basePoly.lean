-- Prove2me | solution 1 for GlobalTheory.Harm.exists_eq_smul_basePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:11:07.278332+00:00
-- url     : https://prove2.me/submissions/364436c0-27b9-4aba-ba10-37a72ae0b8fd

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_Harm_HighestUnique_eval_mul_prod_eq
import Theorems.hex_63.hex_a6.Thm_GlobalTheory_Harm_HighestUnique_notMem_vars
import Theorems.hex_07.hex_6f.Thm_GlobalTheory_Harm_HighestUnique_exists_eq_mul_prod_minors
import Theorems.hex_c4.hex_ae.Thm_GlobalTheory_Capelli_colOp_apply
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_Capelli_mixedOp_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_74.hex_06.Thm_GlobalTheory_Harm_eval_basePoly
import Theorems.hex_95.hex_56.Thm_GlobalTheory_Harm_mem_rowHighest_iff_of_charZero
import Theorems.hex_94.hex_f4.Thm_GlobalTheory_Harm_partOf_antitone
import Theorems.hex_94.hex_ae.Thm_P2M_GlobalTheory_Harm_rowAddX_eq_bind__2385c0e98267
import Theorems.hex_ea.hex_1a.Thm_P2M_GlobalTheory_Harm_rowAddY_eq_bind__bbd0821ef053
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open HighestUnique
namespace GlobalTheory.Harm
theorem _root_.solution {K T : Type*} [Field K] [CharZero K] [Fintype T] {p q n : ℕ}
    (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) {P : Poly K T p q (Fin n)}
    (hP : P ∈ rowHighest K c c') (κ : T → Fin n → ℤ) (hκ : ∀ t, Antitone (κ t))
    (hup : ∀ t (k l : Fin n), k < l →
      ∑ a, X (xVar t a k) * pderiv (xVar t a l) P - ∑ b, X (yVar t b l) * pderiv (yVar t b k) P = 0)
    (hwt : ∀ t (k : Fin n),
      ∑ a, X (xVar t a k) * pderiv (xVar t a k) P - ∑ b, X (yVar t b k) * pderiv (yVar t b k) P =
        (κ t k : K) • P) :
    ∃ r : K, P = r • basePoly K h c c' := by
  classical
  obtain ⟨hh, hrx, hry, hix, hiy⟩ := mem_rowHighest_iff_of_charZero.1 hP
  simp only [rowAddX_eq_bind₁] at hix
  simp only [rowAddY_eq_bind₁] at hiy
  let z : T → Fin p × Fin n → Var T p q (Fin n) := fun t w => xVar t w.1 w.2
  let y : T → Fin q × Fin n → Var T p q (Fin n) := fun t w => yVar t w.1 w.2
  have hz : ∀ t, Function.Injective (z t) := fun t u w e => by simpa [z, Prod.ext_iff] using e
  have hy : ∀ t, Function.Injective (y t) := fun t u w e => by simpa [y, Prod.ext_iff] using e
  have hzy : ∀ t u w, z t u ≠ y t w := fun t u w => by simp [z, y]
  have hv := fun t => notMem_vars h (z t) (hz t) (y t) (hy t) (hzy t) (partOf (c t)) (partOf (c' t))
    (partOf_antitone _) (partOf_antitone _) (hrx t) (hry t) (hix t) (hiy t)
    (fun i j => (laplacian_apply t i j P).symm.trans (hh t i j)) (κ t) (hκ t)
    (fun k l hkl => (mixedOp_apply _ _ _ _ _).trans (hup t k l hkl))
    (fun k => (mixedOp_apply _ _ _ _ _).trans (hwt t k))
  let e : Fin p → Fin n := Fin.castLE (by omega)
  let e' : Fin q → Fin n := fun b => Fin.rev (Fin.castLE (by omega) b)
  have he : ∀ k : Fin n, k ∉ Set.range e → p ≤ k := fun k hk =>
    not_lt.1 fun h' => hk ⟨⟨k, h'⟩, rfl⟩
  have he' : ∀ k : Fin n, k ∉ Set.range e' → (k : ℕ) < n - q := fun k hk =>
    not_le.1 fun h' => hk ⟨⟨n - 1 - k, by have := k.2; omega⟩, by
      ext; have := k.2; simp only [e', Fin.val_rev, Fin.val_castLE]; omega⟩
  have hX := fun t => exists_eq_mul_prod_minors (z t) (hz t) e (Fin.castLE_injective _) (c t)
    (hrx t) (hix t) (fun i k hk => (hv t).1 i k (he k hk)) fun k l hkl => by
      have h₁ := hup t (e k) (e l) hkl
      rw [Finset.sum_eq_zero (f := fun b => X (yVar t b (e l)) * pderiv (yVar t b (e k)) P),
        sub_zero] at h₁
      · exact (colOp_apply _ _ _ _).trans h₁
      · intro b _
        rw [pderiv_eq_zero_of_notMem_vars ((hv t).2 b (e k) ?_), mul_zero]
        have := k.2
        simp only [e, Fin.val_castLE]; omega
  have hY := fun t => exists_eq_mul_prod_minors (y t) (hy t) e'
    (Fin.rev_injective.comp (Fin.castLE_injective _)) (c' t)
    (hry t) (hiy t) (fun i k hk => (hv t).2 i k (he' k hk)) fun k l hkl => by
      have h₁ := hup t (e' l) (e' k) (Fin.rev_lt_rev.2 hkl)
      rw [Finset.sum_eq_zero (f := fun a => X (xVar t a (e' l)) * pderiv (xVar t a (e' k)) P),
        zero_sub, neg_eq_zero] at h₁
      · exact (colOp_apply _ _ _ _).trans h₁
      · intro b _
        rw [pderiv_eq_zero_of_notMem_vars ((hv t).1 b (e' k) ?_), mul_zero]
        have := k.2
        simp only [e', Fin.val_rev, Fin.val_castLE]; omega
  let B : T ⊕ T → Set (Var T p q (Fin n)) := Sum.elim
    (fun t => Set.range fun w : Fin p × Fin p => z t (w.1, e w.2))
    (fun t => Set.range fun w : Fin q × Fin q => y t (w.1, e' w.2))
  let D : T ⊕ T → Poly K T p q (Fin n) := Sum.elim
    (fun t => ∏ i : Fin p, (Matrix.of fun a b : Fin (i.val + 1) =>
      (X (z t (lead i a, e (lead i b))) : Poly K T p q (Fin n))).det ^ c t i)
    (fun t => ∏ i : Fin q, (Matrix.of fun a b : Fin (i.val + 1) =>
      (X (y t (lead i a, e' (lead i b))) : Poly K T p q (Fin n))).det ^ c' t i)
  have hD : ∏ j, D j = basePoly K h c c' := by
    simp only [D, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, basePoly, minorProd, xMinor,
      yMinor, baseCovec, baseVec, xForm_single, yForm_single, ← Finset.prod_mul_distrib]
    rfl
  let x₀ : Var T p q (Fin n) → K := fun v => Sum.elim (baseCovec K h) (baseVec K h) v.2.1 v.2.2
  refine ⟨eval x₀ P, MvPolynomial.funext fun x => ?_⟩
  have key := eval_mul_prod_eq B ?_ D ?_ P ?_ ?_ x₀ x
  · rw [← map_prod, ← map_prod, hD, eval_basePoly, mul_one] at key
    rw [key, smul_eval]
  · rintro (t | t) (t' | t') hne _ ⟨w, rfl⟩ ⟨w', e⟩
    · exact hne (congrArg Sum.inl (congrArg Prod.fst e).symm)
    · simp [z, y] at e
    · simp [z, y] at e
    · exact hne (congrArg Sum.inr (congrArg Prod.fst e).symm)
  · rintro (t | t) x x' hx
    all_goals
      simp only [D, Sum.elim_inl, Sum.elim_inr, map_prod, map_pow, RingHom.map_det]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      ext a b
      simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eval_X]
      exact hx _ ⟨(lead i a, lead i b), rfl⟩
  · rintro (t | t)
    · obtain ⟨Q, hQ, e⟩ := hX t
      exact ⟨Q, by rintro _ ⟨w, rfl⟩; exact hQ w, e⟩
    · obtain ⟨Q, hQ, e⟩ := hY t
      exact ⟨Q, by rintro _ ⟨w, rfl⟩; exact hQ w, e⟩
  · rintro ⟨t, a | b, k⟩ hs
    · by_cases hk : k ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hk
        exact ⟨Sum.inl t, (a, k), rfl⟩
      · exact absurd hs ((hv t).1 a k (he k hk))
    · by_cases hk : k ∈ Set.range e'
      · obtain ⟨k, rfl⟩ := hk
        exact ⟨Sum.inr t, (b, k), rfl⟩
      · exact absurd hs ((hv t).2 b k (he' k hk))
end GlobalTheory.Harm
