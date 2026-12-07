-- Prove2me | solution 1 for BipMatchNC.Weighted.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:43:03.983975+00:00
-- url     : https://prove2.me/submissions/f1bcf078-88c1-47a1-829e-8466668a31a1

import Mathlib
import Definitions.hex_5e.hex_a4.Def_BipMatchNC_Weighted_Folded

set_option autoImplicit false

namespace BMW24
open Polynomial Matrix BipMatchNC.Weighted

variable {F : Type*} [Field F]

theorem cm (p q : F[X]) (m n : ℕ) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    simp only
    by_cases ha : m < a
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha), zero_mul]
    · have ham : a ≠ m := fun h => hne (by subst h; simp only [Prod.mk.injEq, true_and]; omega)
      have hb : n < b := by omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb), mul_zero]
  · intro h; exact (h (by simp)).elim

theorem coeff_prod_sum {s : ℕ} (f : Fin s → F[X]) (e : Fin s → ℕ)
    (h : ∀ i, (f i).natDegree ≤ e i) :
    (∏ i, f i).coeff (∑ i, e i) = ∏ i, (f i).coeff (e i) := by
  classical
  have key : ∀ t : Finset (Fin s),
      (∏ i ∈ t, f i).coeff (∑ i ∈ t, e i) = ∏ i ∈ t, (f i).coeff (e i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        cm _ _ _ _ (h a) ?_, ih]
      exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h i)
  exact key Finset.univ

theorem pow_inj_of_order (γ : F) (d : ℕ) (hγ : OrderAtLeast γ (d + 1)) {a b : ℕ}
    (ha : a ≤ d) (hb : b ≤ d) (h : γ ^ a = γ ^ b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exfalso
    have h1 : γ ^ b = γ ^ a * γ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [h1] at h
    have h2 : γ ^ (b - a) = 1 := by
      have hne : γ ^ a ≠ 0 := pow_ne_zero _ hγ.1
      have := mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
      exact this
    exact hγ.2 (b - a) (by omega) (by omega) h2
  · exact hab
  · exfalso
    have h1 : γ ^ a = γ ^ b * γ ^ (a - b) := by rw [← pow_add]; congr 1; omega
    rw [h1] at h
    have h2 : γ ^ (a - b) = 1 := by
      have hne : γ ^ b ≠ 0 := pow_ne_zero _ hγ.1
      exact mul_left_cancel₀ hne (h.trans (mul_one _).symm)
    exact hγ.2 (a - b) (by omega) (by omega) h2

theorem natDegree_W_le (γ : F) {s : ℕ} (p : Fin s → F[X]) (j i : Fin s) :
    (foldedWronskian γ p j i).natDegree ≤ (p i).natDegree := by
  unfold foldedWronskian
  calc ((p i).comp (C (γ ^ (j : ℕ)) * X)).natDegree
      ≤ (p i).natDegree * (C (γ ^ (j : ℕ)) * X).natDegree := natDegree_comp_le
    _ ≤ (p i).natDegree * 1 := by
        apply Nat.mul_le_mul_left
        exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    _ = (p i).natDegree := mul_one _

theorem distinct_case (γ : F) (d : ℕ) (hγ : OrderAtLeast γ (d + 1)) {s : ℕ} (p : Fin s → F[X])
    (hp0 : ∀ i, p i ≠ 0) (hdeg : ∀ i, (p i).natDegree ≤ d)
    (hinj : Function.Injective (fun i => (p i).natDegree)) :
    (foldedWronskian γ p).det ≠ 0 := by
  classical
  set e : Fin s → ℕ := fun i => (p i).natDegree with he
  have hc : (foldedWronskian γ p).det.coeff (∑ i, e i) =
      (∏ i, (p i).leadingCoeff) * (vandermonde (fun i => γ ^ e i)).det := by
    rw [det_apply, finsetSum_coeff, ← det_transpose (vandermonde _), det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Units.smul_def, coeff_smul,
      coeff_prod_sum _ e (fun i => natDegree_W_le γ p (σ i) i)]
    simp only [foldedWronskian, comp_C_mul_X_coeff, transpose_apply, vandermonde_apply]
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [he]
    simp only [leadingCoeff]
    rw [← pow_mul, ← pow_mul, mul_comm (σ i : ℕ)]
  intro hdet
  rw [hdet, coeff_zero] at hc
  have h1 : (∏ i, (p i).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => leadingCoeff_ne_zero.2 (hp0 i))
  have h2 : (vandermonde (fun i => γ ^ e i)).det ≠ 0 := by
    rw [det_vandermonde_ne_zero_iff]
    intro a b hab
    exact hinj (pow_inj_of_order γ d hγ (hdeg a) (hdeg b) hab)
  exact mul_ne_zero h1 h2 hc.symm

theorem hard (γ : F) (d : ℕ) (hγ : OrderAtLeast γ (d + 1)) {s : ℕ} :
    ∀ n, ∀ p : Fin s → F[X], (∑ i, (p i).natDegree) = n → LinearIndependent F p →
      (∀ i, (p i).natDegree ≤ d) → (foldedWronskian γ p).det ≠ 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hli hdeg
    by_cases hinj : Function.Injective (fun i => (p i).natDegree)
    · exact distinct_case γ d hγ p (fun i => hli.ne_zero i) hdeg hinj
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, k, hne, hik⟩ := hinj
      have hpi : p i ≠ 0 := hli.ne_zero i
      have hpk : p k ≠ 0 := hli.ne_zero k
      set c : F := (p k).leadingCoeff / (p i).leadingCoeff with hc
      set q : Fin s → F[X] := Function.update p k (p k - C c * p i) with hq
      have hki : k ≠ i := fun h => hik h.symm
      -- determinant unchanged
      have hW : foldedWronskian γ q =
          updateCol (foldedWronskian γ p) k
            (fun j => foldedWronskian γ p j k + (-C c) • foldedWronskian γ p j i) := by
        ext j l
        by_cases hl : l = k
        · subst hl
          simp only [updateCol_self, foldedWronskian, hq, Function.update_self, sub_comp,
            mul_comp, C_comp, smul_eq_mul]
          ring_nf
        · rw [updateCol_ne hl]
          simp only [foldedWronskian, hq, Function.update_of_ne hl]
      have hdet : (foldedWronskian γ q).det = (foldedWronskian γ p).det := by
        rw [hW, det_updateCol_add_smul_self _ hki]
      -- independence of q
      have hliq : LinearIndependent F q := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have e1 : ∑ l, g l • q l = ∑ l, g l • p l + (-(g k * c)) • p i := by
          have : ∀ l, g l • q l = g l • p l + (if l = k then (-(g k * c)) • p i else 0) := by
            intro l
            by_cases hl : l = k
            · rw [hl, if_pos rfl, hq, Function.update_self, smul_sub, smul_eq_C_mul,
                smul_eq_C_mul, smul_eq_C_mul, C_neg, C_mul]
              ring_nf
            · simp only [hq, Function.update_of_ne hl, if_neg hl, add_zero]
          rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib,
            Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ _)]
        have e2 : ∑ x, (Pi.single i (-(g k * c)) : Fin s → F) x • p x = (-(g k * c)) • p i := by
          rw [Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
            (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
        have hsum : ∑ l, (g + Pi.single i (-(g k * c)) : Fin s → F) l • p l = 0 := by
          simp only [Pi.add_apply, add_smul]
          rw [Finset.sum_add_distrib, e2, ← e1]
          exact hg
        have h0 := (Fintype.linearIndependent_iff.1 hli) _ hsum
        intro l
        have hgk : g k = 0 := by
          have := h0 k
          simpa [Pi.single_eq_of_ne hki] using this
        have := h0 l
        by_cases hl : l = i
        · rw [hl] at this ⊢
          simpa [hgk] using this
        · simpa [Pi.single_eq_of_ne hl] using this
      -- degree drop
      have hqk0 : q k ≠ 0 := hliq.ne_zero k
      have hqk : q k = p k - C c * p i := by rw [hq, Function.update_self]
      have hci : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hpk) (leadingCoeff_ne_zero.2 hpi)
      have hdegeq : (C c * p i).degree = (p k).degree := by
        rw [degree_C_mul hci, degree_eq_natDegree hpi, degree_eq_natDegree hpk]
        exact_mod_cast hne
      have hlc : (p k).leadingCoeff = (C c * p i).leadingCoeff := by
        rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.2 hci), hc,
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.2 hpi)]
      have hlt : (q k).natDegree < (p k).natDegree := by
        rw [hqk] at hqk0 ⊢
        exact natDegree_lt_natDegree hqk0 (degree_sub_lt_left hdegeq.symm hpk hlc)
      have hle : ∀ l, (q l).natDegree ≤ (p l).natDegree := by
        intro l
        by_cases hl : l = k
        · subst hl; exact hlt.le
        · rw [hq, Function.update_of_ne hl]
      have hsumlt : (∑ l, (q l).natDegree) < n := by
        rw [← hn]
        exact Finset.sum_lt_sum (fun l _ => hle l) ⟨k, Finset.mem_univ _, hlt⟩
      rw [← hdet]
      exact ih _ hsumlt q rfl hliq (fun l => (hle l).trans (hdeg l))

theorem lemma_2_4' (γ : F) (d s : ℕ) (p : Fin s → F[X])
    (hdeg : ∀ i, (p i).natDegree ≤ d) (hγ : OrderAtLeast γ (d + 1)) :
    LinearIndependent F p ↔ (foldedWronskian γ p).det ≠ 0 := by
  classical
  constructor
  · intro hli
    exact hard γ d hγ _ p rfl hli hdeg
  · intro hdet
    by_contra hli
    rw [Fintype.not_linearIndependent_iff] at hli
    obtain ⟨g, hg, i, hi⟩ := hli
    apply hdet
    rw [← exists_mulVec_eq_zero_iff]
    refine ⟨fun l => C (g l), fun h => hi (by simpa using congrFun h i), ?_⟩
    ext j
    simp only [mulVec, dotProduct, foldedWronskian, Pi.zero_apply]
    have : ∑ l, (p l).comp (C (γ ^ (j : ℕ)) * X) * C (g l) =
        (∑ l, g l • p l).comp (C (γ ^ (j : ℕ)) * X) := by
      rw [← Polynomial.coe_compRingHom_apply, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Polynomial.coe_compRingHom_apply, smul_eq_C_mul, mul_comp, C_comp, mul_comm]
    rw [this, hg, zero_comp]

end BMW24

open Polynomial in
open BipMatchNC.Weighted in
theorem solution {F : Type*} [Field F] (γ : F) (d s : ℕ) (p : Fin s → F[X])
    (hdeg : ∀ i, (p i).natDegree ≤ d) (hγ : OrderAtLeast γ (d + 1)) :
    LinearIndependent F p ↔ (foldedWronskian γ p).det ≠ 0 :=
  BMW24.lemma_2_4' γ d s p hdeg hγ

#print axioms solution
