-- Prove2me | solution 1 for NCFactorClosure607.Circuits.circuits_for_factors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:08:48.626356+00:00
-- url     : https://prove2.me/submissions/48931d6f-3e73-406f-b586-cf013b2bc93f

import Mathlib
import Theorems.hex_52.hex_3c.Thm_NCFactorClosure607_Circuits_degree_of_product
import Theorems.hex_f8.hex_0a.Thm_NCFactorClosure607_Circuits_reversal_same_size
import Theorems.hex_ed.hex_f5.Thm_NCFactorClosure607_Circuits_removal_of_right_cofactor
import Theorems.hex_3a.hex_e6.Thm_NCFactorClosure607_Circuits_circuit_implementation
import Theorems.hex_65.hex_8c.Thm_NCFactorClosure607_Circuits_Aux_poly_basics
import Theorems.hex_ff.hex_78.Thm_NCFactorClosure607_Circuits_Aux_extractRight_consts

universe u v

open NCFactorClosure607.Circuits

namespace NCFactorClosure607.Circuits.MainProof

theorem reverse_consts {F : Type*} {X : Type*} (C : Circuit F X) :
    C.reverse.consts = C.consts := by
  ext a
  simp only [Circuit.consts, Circuit.reverse, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨g, hg, he⟩
    cases g with
    | const a' =>
      simp only [Gate.reverse, Gate.const.injEq] at he
      subst he; exact hg
    | var x => simp [Gate.reverse] at he
    | add i j => simp [Gate.reverse] at he
    | mul i j => simp [Gate.reverse] at he
  · intro h
    exact ⟨_, h, rfl⟩

theorem size_pos {F : Type*} {X : Type*} (C : Circuit F X) (hC : C.WellFormed) :
    1 ≤ C.size := by
  unfold Circuit.size
  have := hC.1
  rcases h : C.gates with _ | ⟨g, l⟩
  · exact absurd h this
  · simp

theorem right_step (K : ℕ)
    (hK : ∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X)
        (data : CofactorData F X),
        C.WellFormed → 1 ≤ data.b → data.c ≠ 0 →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = data.cofactorMap C.eval ∧
          (extractRight C data).size ≤ K * C.size * data.b ^ 3 ∧
          (extractRight C data).synDeg ≤ C.synDeg)
    (h0 : ∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X) (data : CofactorData F X),
        C.WellFormed → data.b = 0 → data.c ≠ 0 →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = algebraMap F (FreeAlgebra F X) data.c⁻¹ * C.eval ∧
          (extractRight C data).size = C.size + 2 ∧
          (extractRight C data).synDeg ≤ C.synDeg)
    {F : Type u} [Field F] {X : Type v} (C : Circuit F X) (D : ℕ) (hD : 1 ≤ D)
    (hC : C.WellFormed) (g h : FreeAlgebra F X) (he : C.eval = g * h)
    (data : CofactorData F X) (hv : data.ValidFor h) (hbD : data.b ≤ D) :
    (extractRight C data).WellFormed ∧ (extractRight C data).eval = g ∧
      (extractRight C data).size ≤ (K + 3) * C.size * D ^ 3 ∧
      (extractRight C data).synDeg ≤ C.synDeg ∧
      (extractRight C data).consts ⊆ C.consts ∪ data.constSet := by
  have hs := size_pos C hC
  have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow _ _ hD
  have hc : data.c ≠ 0 := hv.2.2.2.1
  by_cases hb : data.b = 0
  · obtain ⟨h1, h2, h3, h4⟩ := h0 F X C data hC hb hc
    refine ⟨h1, ?_, ?_, h4, Aux.extractRight_consts C data⟩
    · have hdeg : ncDeg h = 0 := by rw [← hv.2.1]; exact hb
      have hh := (Aux.poly_basics (F := F) (X := X)).2.2.2 h hdeg
      have hw : data.word = 1 := by
        have : data.word.toList = [] := List.eq_nil_of_length_eq_zero hb
        exact FreeMonoid.toList.injective (by rw [this]; rfl)
      have hcc : data.c = coeff 1 h := by rw [hv.2.2.1, hw]
      rw [h2, he, hh, ← hcc, ← Algebra.commutes, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc,
        map_one, one_mul]
    · rw [h3]
      calc C.size + 2 ≤ 3 * C.size := by omega
        _ ≤ (K + 3) * C.size := Nat.mul_le_mul_right _ (by omega)
        _ = (K + 3) * C.size * 1 := by ring
        _ ≤ (K + 3) * C.size * D ^ 3 := Nat.mul_le_mul_left _ hD3
  · have hb1 : 1 ≤ data.b := Nat.one_le_iff_ne_zero.2 hb
    obtain ⟨h1, h2, h3, h4⟩ := hK F X C data hC hb1 hc
    refine ⟨h1, ?_, ?_, h4, Aux.extractRight_consts C data⟩
    · rw [h2, he]
      exact (removal_of_right_cofactor h data hb1 hv).2 g
    · calc (extractRight C data).size ≤ K * C.size * data.b ^ 3 := h3
        _ ≤ (K + 3) * C.size * D ^ 3 := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega))
          exact Nat.pow_le_pow_left hbD 3

end NCFactorClosure607.Circuits.MainProof

open NCFactorClosure607.Circuits.MainProof

theorem solution :
    ∃ K : ℕ, ∀ (F : Type u) [Field F] (X : Type v) (C : Circuit F X) (D : ℕ),
      C.WellFormed → 1 ≤ D → C.eval ≠ 0 → DegLE C.eval D →
      (∀ g h : FreeAlgebra F X, C.eval = g * h → g ≠ 0 → h ≠ 0 →
        (∀ data : CofactorData F X, data.ValidFor h →
          (extractRight C data).WellFormed ∧
          (extractRight C data).eval = g ∧
          (extractRight C data).size ≤ K * C.size * D ^ 3 ∧
          (extractRight C data).synDeg ≤ C.synDeg ∧
          (extractRight C data).consts ⊆ C.consts ∪ data.constSet) ∧
        (∀ data : CofactorData F X, data.ValidFor (star g) →
          (extractLeft C data).WellFormed ∧
          (extractLeft C data).eval = h ∧
          (extractLeft C data).size ≤ K * C.size * D ^ 3 ∧
          (extractLeft C data).synDeg ≤ C.synDeg ∧
          (extractLeft C data).consts ⊆ C.consts ∪ data.constSet)) ∧
      (∀ a g b : FreeAlgebra F X, C.eval = a * g * b → a ≠ 0 → g ≠ 0 → b ≠ 0 →
        ∀ dataB dataA : CofactorData F X, dataB.ValidFor b → dataA.ValidFor (star a) →
          dataB.b ≤ D ∧ dataA.b ≤ D ∧
          (extractCentral C dataB dataA).WellFormed ∧
          (extractCentral C dataB dataA).eval = g ∧
          (extractCentral C dataB dataA).size ≤ K * C.size * D ^ 6 ∧
          (extractCentral C dataB dataA).synDeg ≤ C.synDeg ∧
          (extractCentral C dataB dataA).consts ⊆
            C.consts ∪ dataB.constSet ∪ dataA.constSet) := by
  obtain ⟨_, ⟨K, hK⟩, h0⟩ := circuit_implementation.{u, v}
  refine ⟨(K + 3) ^ 2, ?_⟩
  intro F _ X C D hC hD _ hdeg
  have hf : ncDeg C.eval ≤ D := (Aux.poly_basics (F := F) (X := X)).2.2.1 _ _ hdeg
  have hstar : ∀ P : FreeAlgebra F X, ncDeg (star P) = ncDeg P :=
    (Aux.poly_basics (F := F) (X := X)).2.1
  have hKK : K + 3 ≤ (K + 3) ^ 2 := by nlinarith
  refine ⟨fun g h he hg hh => ⟨fun data hv => ?_, fun data hv => ?_⟩,
    fun a g b he ha hg hb dataB dataA hvB hvA => ?_⟩
  · have hbD : data.b ≤ D := by
      rw [hv.2.1]
      have := (degree_of_product g h hg hh).2
      rw [← he] at this; omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := right_step K hK h0 C D hD hC g h he data hv hbD
    refine ⟨h1, h2, le_trans h3 ?_, h4, h5⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKK)
  · have hbD : data.b ≤ D := by
      rw [hv.2.1, hstar]
      have := (degree_of_product g h hg hh).2
      rw [← he] at this; omega
    obtain ⟨r1, r2, r3, r4⟩ := reversal_same_size C hC
    have he' : C.reverse.eval = star h * star g := by rw [r2, he, star_mul]
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      right_step K hK h0 C.reverse D hD r1 (star h) (star g) he' data hv hbD
    obtain ⟨q1, q2, q3, q4⟩ := reversal_same_size _ h1
    show (extractRight C.reverse data).reverse.WellFormed ∧
      (extractRight C.reverse data).reverse.eval = h ∧
      (extractRight C.reverse data).reverse.size ≤ (K + 3) ^ 2 * C.size * D ^ 3 ∧
      (extractRight C.reverse data).reverse.synDeg ≤ C.synDeg ∧
      (extractRight C.reverse data).reverse.consts ⊆ C.consts ∪ data.constSet
    refine ⟨q1, by rw [q2, h2, star_star], ?_, by rw [q4, ← r4]; exact h4, ?_⟩
    · rw [q3]; refine le_trans h3 ?_; rw [r3]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKK)
    · rw [reverse_consts]; rw [reverse_consts] at h5; exact h5
  · have hag : a * g ≠ 0 := (degree_of_product a g ha hg).1
    have hdf := (degree_of_product (a * g) b hag hb).2
    have hdag := (degree_of_product a g ha hg).2
    rw [← he] at hdf
    have hbD : dataB.b ≤ D := by rw [hvB.2.1]; omega
    have haD : dataA.b ≤ D := by rw [hvA.2.1, hstar]; omega
    refine ⟨hbD, haD, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := right_step K hK h0 C D hD hC (a * g) b he dataB hvB hbD
    obtain ⟨r1, r2, r3, r4⟩ := reversal_same_size _ h1
    have he' : (extractRight C dataB).reverse.eval = star g * star a := by
      rw [r2, h2, star_mul]
    obtain ⟨k1, k2, k3, k4, k5⟩ :=
      right_step K hK h0 _ D hD r1 (star g) (star a) he' dataA hvA haD
    obtain ⟨q1, q2, q3, q4⟩ := reversal_same_size _ k1
    show (extractRight (extractRight C dataB).reverse dataA).reverse.WellFormed ∧
      (extractRight (extractRight C dataB).reverse dataA).reverse.eval = g ∧
      (extractRight (extractRight C dataB).reverse dataA).reverse.size ≤
        (K + 3) ^ 2 * C.size * D ^ 6 ∧
      (extractRight (extractRight C dataB).reverse dataA).reverse.synDeg ≤ C.synDeg ∧
      (extractRight (extractRight C dataB).reverse dataA).reverse.consts ⊆
        C.consts ∪ dataB.constSet ∪ dataA.constSet
    refine ⟨q1, by rw [q2, k2, star_star], ?_, ?_, ?_⟩
    · rw [q3]; refine le_trans k3 ?_; rw [r3]
      calc (K + 3) * (extractRight C dataB).size * D ^ 3
          ≤ (K + 3) * ((K + 3) * C.size * D ^ 3) * D ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
        _ = (K + 3) ^ 2 * C.size * D ^ 6 := by ring
    · rw [q4]; refine le_trans k4 ?_; rw [r4]; exact h4
    · rw [reverse_consts]; rw [reverse_consts] at k5
      intro x hx
      rcases k5 hx with hx | hx
      · rcases h5 hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
