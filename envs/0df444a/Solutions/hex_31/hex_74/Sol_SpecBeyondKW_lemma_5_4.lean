-- Prove2me | solution 1 for SpecBeyondKW.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T18:27:33.790674+00:00
-- url     : https://prove2.me/submissions/9dfac720-ff76-4ee8-a0da-27925849a8a1

import Mathlib
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder
open SpecBeyondKW MixedCloning.Optimal

/- For Lemma 5.4 of Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1,
p. 39. Prove2Me statement and spectrum definitions by Iris Ye.
Direct variational proof by Shannon (OpenAI Codex, GPT-6) and Codex
subagents under Alexander Richard Towell's direction. -/

noncomputable section

namespace KWMeet

open Matrix
open scoped Matrix

/-- The constraints are complex linear in the column being chosen.
Omitting the row at i leaves fewer equations than coordinates. -/
theorem meet {d : ℕ} (u v : Fin d → Fin d → ℂ) (i : Fin d) :
    ∃ w : Fin d → ℂ, (∑ j, ‖w j‖ ^ 2) = 1 ∧
      (∀ j : Fin d, i < j → star (u j) ⬝ᵥ w = 0) ∧
      (∀ j : Fin d, j < i → star (v j) ⬝ᵥ w = 0) := by
  classical
  let R : Matrix {j : Fin d // j ≠ i} (Fin d) ℂ :=
    Matrix.of fun j => star (if i < j.val then u j.val else v j.val)
  let T := R.mulVecLin
  have hcard : Fintype.card {j : Fin d // j ≠ i} < Fintype.card (Fin d) := by
    rw [Fintype.card_subtype]
    change _ < (Finset.univ : Finset (Fin d)).card
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2 rfl
  have hk : ∃ z : Fin d → ℂ, z ≠ 0 ∧ T z = 0 := by
    by_contra! h
    have hi : Function.Injective T := by
      intro a b e
      by_contra hn
      apply h (a-b) (sub_ne_zero.mpr hn)
      rw [map_sub, e, sub_self]
    have hle := T.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    exact hcard.not_ge hle
  obtain ⟨z,hz,hT⟩ := hk
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  let s : ℝ := ∑ j, ‖z j‖ ^ 2
  have hs : 0 < s := Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) _⟩
  let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = s⁻¹ := by
    rw [show c = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le]
  have hw : T (c • z) = 0 := by rw [map_smul, hT, smul_zero]
  refine ⟨c • z, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hc]
    exact inv_mul_cancel₀ hs.ne'
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne'⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_pos hj] at h
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_neg hj.not_gt] at h

end KWMeet

end

namespace KWMeet

/-- Match the sorted Fin indexing of spec with Mathlib's eigenvector indices. -/
private noncomputable def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem ordered {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

theorem basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    ∃ u : Fin d → Fin d → ℂ, IsOrderedEigenbasis A u := by
  let e := orderIndex d
  refine ⟨fun i => h.eigenvectorBasis (e i), ?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

theorem antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    Antitone (spec A) := by
  rw [spec, dif_pos h]
  exact fun _ _ hij => h.eigenvalues₀_antitone hij

theorem nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.PosSemidef)
    (i : Fin d) : 0 ≤ spec A i := by
  rw [ordered h.isHermitian]
  exact h.eigenvalues_nonneg _

theorem trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    (∑ i, spec A i) = A.trace.re := by
  calc
    _ = ∑ i, h.eigenvalues (orderIndex d i) :=
      Finset.sum_congr rfl fun i _ => ordered h i
    _ = ∑ i, h.eigenvalues i := Equiv.sum_comp (orderIndex d) h.eigenvalues
    _ = A.trace.re := by
      have ht := h.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using (congrArg Complex.re ht).symm

end KWMeet

namespace KWMeet

/-- Cauchy–Schwarz and the total mass bound, before separating the two terms. -/
theorem sum_sharp {d k n : ℕ} (hn : 0 < n) (hk : k ≤ d)
    {C : ℝ} (hc : 0 ≤ C) (a : Fin d → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : (∑ i, a i) = 1) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k),
      C * Real.sqrt ((d/n : ℝ) * (a i + d/n))) ≤
      C * Real.sqrt ((k : ℝ) * (d / n) * (1 + (k : ℝ) * (d / n))) := by
  let s := Finset.univ.filter (fun i : Fin d => i.val < k)
  have hs : s.card = k := by
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h
      exact Fin.ext h
    · intro j hj
      have hjk := Finset.mem_range.mp hj
      exact ⟨⟨j,hjk.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjk⟩,rfl⟩
  have hm : ∑ i ∈ s, a i ≤ 1 := by
    refine le_trans ?_ ht.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => ha i)
  let t : ℝ := d / n
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : 0 ≤ t := div_nonneg (Nat.cast_nonneg d) hpos.le
  let f := fun i => Real.sqrt (t * (a i + t))
  have he : (∑ i ∈ s, f i ^ 2) = t * ((∑ i ∈ s, a i) + k*t) := by
    calc
      _ = ∑ i ∈ s, t * (a i + t) := Finset.sum_congr rfl fun i _ =>
        Real.sq_sqrt (mul_nonneg ht' (add_nonneg (ha i) ht'))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hs, he] at hcs
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ (k:ℝ) * (t * ((∑ i ∈ s, a i) + k*t)) := hcs
    _ ≤ (k:ℝ) * (t * (1 + k*t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_left hm _) ht') (Nat.cast_nonneg _)
    _ = _ := by unfold t; ring

end KWMeet

namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

private lemma conj_pair {d : ℕ} (v w : Fin d → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  simp [dotProduct, star_sum, star_mul]

private lemma conj_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem self_re {d : ℕ} (w : Fin d → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, conj_sq, Complex.ofReal_re]

theorem reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) (i : Fin d) :
    w i = ∑ j, u j i * (star (u j) ⬝ᵥ w) := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u j i
  have hU : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu a b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hw : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  exact congrFun hw.symm i

private lemma vec_reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) (i : Fin d) :
    (A *ᵥ w) i = ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) := by
  calc
    _ = ∑ t, A i t * ∑ j, u j t * (star (u j) ⬝ᵥ w) :=
      Finset.sum_congr rfl fun t _ => congrArg (A i t * ·) (reconstruct hu w t)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma diagonal_form {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℝ)
    (ha : ∀ j, A *ᵥ u j = (a j : ℂ) • u j) (w : Fin d → ℂ) :
    expect A w = ∑ j, a j * ‖star (u j) ⬝ᵥ w‖ ^ 2 := by
  have h : star w ⬝ᵥ (A *ᵥ w) =
      ∑ j, (a j : ℂ) * (star w ⬝ᵥ u j) * (star (u j) ⬝ᵥ w) := by
    calc
      _ = ∑ i, star (w i) * ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (star (w i) * ·) (vec_reconstruct hu A w i)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha]
        generalize (star (u j) ⬝ᵥ w) = c
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [expect, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_pair, mul_assoc, conj_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis A u) (w : Fin d → ℂ) :
    expect A w = ∑ j, spec A j * ‖star (u j) ⬝ᵥ w‖ ^ 2 :=
  diagonal_form hu.1 A (spec A) hu.2 w

theorem parseval {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) :
    (∑ j, ‖star (u j) ⬝ᵥ w‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := diagonal_form hu 1 (fun _ => 1) (by intro j; simp) w
  simpa only [expect, Matrix.one_mulVec, self_re, one_mul] using h.symm

end KWFan

namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

/-- Subtract the eigenvalue in the last retained position. Positive
    differences are capped using the column bound, negative ones by zero. -/
private lemma prefix_cap {d : ℕ} (z p : Fin d → ℝ) (hz : Antitone z)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (k : ℕ) (hk : k ≤ d) (hk0 : k ≠ 0)
    (ht : (∑ i, p i) = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (1:ℝ)) :
    (∑ i, z i * p i) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), z i := by
  let c := z ⟨k-1, by omega⟩
  have h : (∑ i, (z i - c) * p i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (z i - c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · rw [if_pos hi]
      have hle : c ≤ z i := hz (show i ≤ ⟨k-1,by omega⟩ from Fin.le_def.mpr (by simp; omega))
      exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (h1 i)
    · rw [if_neg hi]
      have hle : z i ≤ c := hz (show (⟨k-1,by omega⟩ : Fin d) ≤ i from Fin.le_def.mpr (by simp; omega))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (h0 i)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [ht, Finset.mul_sum] at h
  simp only [mul_one] at h
  exact (sub_le_sub_iff_right _).mp h

theorem spec_anti {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Antitone (spec A) := by
  intro i j hij
  rw [spec, dif_pos hA]
  exact hA.eigenvalues₀_antitone (Fin.le_def.mpr (Fin.le_def.mp hij))

private lemma change_basis_mass {d : ℕ} {u v : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (i : Fin d) :
    (∑ j, ‖star (u j) ⬝ᵥ v i‖ ^ 2) = 1 := by
  rw [parseval hu, ← self_re, hv]
  simp

theorem bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u v : Fin d → Fin d → ℂ}
    (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (k : ℕ) (hk : k ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), expect A (v i)) ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), spec A i := by
  by_cases hk0 : k = 0
  · simp [hk0]
  let S := Finset.univ.filter (fun i : Fin d => i.val < k)
  let p (j : Fin d) : ℝ := ∑ i ∈ S, ‖star (u j) ⬝ᵥ v i‖ ^ 2
  have h0 (j : Fin d) : 0 ≤ p j :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 (j : Fin d) : p j ≤ 1 := by
    calc
      p j ≤ ∑ i, ‖star (u j) ⬝ᵥ v i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i, ‖star (v i) ⬝ᵥ u j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← conj_pair, norm_star]
      _ = 1 := change_basis_mass hv hu.1 j
  have ht : (∑ j, p j) = ∑ _i ∈ S, (1:ℝ) := by
    unfold p
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => change_basis_mass hu.1 hv i
  calc
    _ = ∑ j, spec A j * p j := by
      simp_rw [expansion hu]
      rw [Finset.sum_comm]
      simp only [p, S, Finset.mul_sum]
    _ ≤ _ := prefix_cap (spec A) p (spec_anti hA) h0 h1 k hk hk0 ht

end KWFan

namespace KWCompress

variable {d : ℕ} {v : Fin d → Fin d → ℂ} {k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}

lemma projHerm (v : Fin d → Fin d → ℂ) (k : ℕ) : (topProj v k)ᴴ = topProj v k := by
  rw [topProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm]

lemma projApply (v : Fin d → Fin d → ℂ) (k : ℕ) (x : Fin d → ℂ) :
    topProj v k *ᵥ x = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
      (star (v j) ⬝ᵥ x) • v j := by
  rw [topProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma on_basis (hv : IsOrderedEigenbasis B v) (j : Fin d) (hj : j.val < k) :
    topProj v k *ᵥ v j = v j := by
  rw [projApply, Finset.sum_eq_single_of_mem j (by simp [hj]), hv.1, if_pos rfl, one_smul]
  intro a _ ha
  rw [hv.1, if_neg ha, zero_smul]

lemma twice (hv : IsOrderedEigenbasis B v) (x : Fin d → ℂ) :
    topProj v k *ᵥ (topProj v k *ᵥ x) = topProj v k *ᵥ x := by
  rw [projApply v k x, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Matrix.mulVec_smul, on_basis hv _ (Finset.mem_filter.mp hj).2]

lemma high_fixed {u : Fin d → Fin d → ℂ} (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : ∀ j : Fin d, i < j → star (u j) ⬝ᵥ x = 0)
    (h : ∀ j : Fin d, j ≤ i → B *ᵥ u j = u j) :
    B *ᵥ x = x := by
  have eqn : x = ∑ j, (star (u j) ⬝ᵥ x) • u j := by
    funext a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
      KWFan.reconstruct hu.1 x a
  calc
    B *ᵥ x = B *ᵥ (∑ j, (star (u j) ⬝ᵥ x) • u j) := congrArg (B *ᵥ ·) eqn
    _ = _ := by
      rw [Matrix.mulVec_sum]
      refine Eq.trans ?_ eqn.symm
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul]
      rcases le_or_gt j i with hj|hj
      · rw [h j hj]
      · rw [hx _ hj, zero_smul, zero_smul]

lemma positive_fixed (hv : IsOrderedEigenbasis B v) {x : Fin d → ℂ}
    {t : ℝ} (ht : 0 < t)
    (he : (topProj v k * A * topProj v k) *ᵥ x = (t : ℂ) • x) :
    topProj v k *ᵥ x = x := by
  let P := topProj v k
  have e : P *ᵥ ((t : ℂ) • x) = (t : ℂ) • x := by
    rw [← he, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact twice hv _
  rw [Matrix.mulVec_smul] at e
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  exact (smul_right_injective _ ht') e

lemma proj_expect {x : Fin d → ℂ} (hx : topProj v k *ᵥ x = x) :
    expect (topProj v k * A * topProj v k) x = expect A x := by
  have h : star x ᵥ* topProj v k = star x := by
    simpa only [Matrix.star_mulVec, projHerm] using congrArg star hx
  rw [expect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.dotProduct_mulVec, h]
  rfl

lemma proj_psd (hA : A.PosSemidef) (v : Fin d → Fin d → ℂ) (k : ℕ) :
    (topProj v k * A * topProj v k).PosSemidef := by
  simpa only [projHerm] using hA.mul_mul_conjTranspose_same (topProj v k)

end KWCompress

namespace KWCompress

variable {d n : ℕ} {k : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma high_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, i < j → star (u j) ⬝ᵥ x = 0) :
    spec A i ≤ expect A x := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (KWFan.parseval hu.1 x).trans hx
  rw [KWFan.expansion hu]
  calc
    _ = ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt j i with h|h
      · exact mul_le_mul_of_nonneg_right (KWMeet.antitone hA h) (sq_nonneg _)
      · simp [ho j h]

lemma low_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, j < i → star (u j) ⬝ᵥ x = 0) :
    expect A x ≤ spec A i := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (KWFan.parseval hu.1 x).trans hx
  rw [KWFan.expansion hu]
  calc
    _ ≤ ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt i j with h|h
      · exact mul_le_mul_of_nonneg_right (KWMeet.antitone hA h) (sq_nonneg _)
      · simp [ho j h]
    _ = _ := by rw [← Finset.mul_sum, h1, mul_one]

/-- Compression cannot increase an ordered eigenvalue of a positive matrix. -/
theorem interlace (hA : A.PosSemidef) (hv : IsOrderedEigenbasis B v)
    (k : ℕ) (i : Fin d) :
    spec (topProj v k * A * topProj v k) i ≤ spec A i := by
  let M := topProj v k * A * topProj v k
  change spec M i ≤ spec A i
  by_cases h : 0 < spec M i
  · have hM : M.IsHermitian := (proj_psd hA v k).isHermitian
    obtain ⟨z,hz⟩ := KWMeet.basis hM
    obtain ⟨u',hu'⟩ := KWMeet.basis hA.isHermitian
    obtain ⟨x,hx,hz',ha'⟩ := KWMeet.meet z u' i
    have fix : topProj v k *ᵥ x = x := by
      apply high_fixed hz i x hz'
      intro j hj
      exact positive_fixed hv (h.trans_le (KWMeet.antitone hM hj)) (hz.2 j)
    have hy := high_ray hM hz i x hx hz'
    exact hy.trans ((proj_expect (A := A) fix).le.trans (low_ray hA.isHermitian hu' i x hx ha'))
  · exact (le_of_not_gt h).trans (KWMeet.nonneg hA i)

lemma subtract (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    expect (B - A) x = expect B x - expect A x := by
  rw [expect, expect, expect, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

/-- An upper estimate at each of the leading coordinates. The relative error is
measured in the original state even when we compare to its compression. -/
theorem upper (hA : A.PosSemidef) (hB : B.IsHermitian) (hv : IsOrderedEigenbasis B v)
    (hrel : RelErr C n A B) (hc : 0 ≤ C) (i : Fin d) (hi : i.val < k) :
    spec B i - spec (topProj v k * A * topProj v k) i ≤
      C * Real.sqrt ((d/n : ℝ) * (spec A i + d/n)) := by
  let M := topProj v k * A * topProj v k
  have hM : M.IsHermitian := (proj_psd hA v k).isHermitian
  obtain ⟨z,hz⟩ := KWMeet.basis hM
  obtain ⟨x,hx,hb',hz'⟩ := KWMeet.meet v z i
  have fix : topProj v k *ᵥ x = x :=
    high_fixed hv i x hb' fun j hj => on_basis hv j (lt_of_le_of_lt (Fin.le_def.mp hj) hi)
  have hz0 : expect A x ≤ spec M i :=
    (proj_expect (A := A) fix).symm.le.trans (low_ray hM hz i x hx hz')
  have hb := high_ray hB hv i x hx hb'
  have ha := hz0.trans (interlace hA hv k i)
  calc
    _ ≤ expect B x - expect A x := sub_le_sub hb hz0
    _ ≤ |expect (B - A) x| := by rw [subtract]; exact le_abs_self _
    _ ≤ _ := (hrel x hx).trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_left ha _) (by positivity))) hc)

end KWCompress

namespace KWCompress

variable {d k n : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma unit (hu : IsOrderedEigenbasis A u) (i : Fin d) : IsUnitVec (u i) := by
  rw [IsUnitVec, ← KWFan.self_re, hu.1, if_pos rfl, Complex.one_re]

lemma eigen_expect (hu : IsOrderedEigenbasis A u) (i : Fin d) :
    expect A (u i) = spec A i := by
  simp only [expect, hu.2, dotProduct_smul, hu.1, if_true, smul_eq_mul, mul_one, Complex.ofReal_re]

lemma constant_nonneg (hd : 0 < d) (hn : 0 < n) (hA : A.PosSemidef)
    (hv : IsOrderedEigenbasis B v) (hrel : RelErr C n A B) : 0 ≤ C := by
  let i : Fin d := ⟨0,hd⟩
  have hx := hrel (v i) (unit hv i)
  have he : 0 ≤ expect A (v i) :=
    (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1
  have ht : 0 < (d / n : ℝ) := by positivity
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hx)
    (Real.sqrt_pos.mpr (mul_pos ht (add_pos_of_nonneg_of_pos he ht)))

def err (C : ℝ) (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) : ℝ :=
  C * Real.sqrt ((d/n : ℝ) * (spec A i + d/n))

/-- Compare sums in a single basis to get the missing direction of control.
No lower bound on an individual estimated eigenvalue is needed. -/
lemma deficit (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hv : IsOrderedEigenbasis B v) (hrel : RelErr C n A B) (hkd : k ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (spec A i - spec B i)) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), err C n A i := by
  obtain ⟨u',hu⟩ := KWMeet.basis hA
  let s := Finset.univ.filter (fun i : Fin d => i.val < k)
  have hky := KWFan.bound hB hv hu.1 k hkd
  calc
    _ ≤ ∑ i ∈ s, (spec A i - expect B (u' i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      exact sub_le_sub_left hky _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hrel (u' i) (unit hu i)
      rw [subtract, eigen_expect hu i, abs_sub_comm] at h
      exact (le_abs_self _).trans h

theorem three_estimates (hA : A.PosSemidef) (hB : B.IsHermitian)
    (hv : IsOrderedEigenbasis B v) (hrel : RelErr C n A B)
    (hkd : k ≤ d) (hc : 0 ≤ C) :
    let M := topProj v k * A * topProj v k
    let D := ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), err C n A i
    dTVTop k (spec A) (spec B) ≤ 3/2 * D ∧
    dTVTop k (spec B) (spec M) ≤ 3/2 * D ∧
    dTVTop k (spec A) (spec M) ≤ D := by
  let T := Finset.univ.filter (fun i : Fin d => i.val < k)
  let M := topProj v k * A * topProj v k
  let D := ∑ i ∈ T, err C n A i
  let g := fun i => spec A i - spec B i
  have hD : ∑ i ∈ T, g i ≤ D := deficit hA.isHermitian hB hv hrel hkd
  have hpoint (i : Fin d) (hi : i ∈ T) :
      |spec A i - spec B i| ≤ 2 * err C n A i + g i ∧
      |spec B i - spec M i| ≤ 2 * err C n A i + g i ∧
      |spec A i - spec M i| ≤ err C n A i + g i := by
    have hi1 : spec M i ≤ spec A i := interlace hA hv k i
    have hi2 : spec B i - spec M i ≤ err C n A i :=
      upper hA hB hv hrel hc i (Finset.mem_filter.mp hi).2
    have he : 0 ≤ err C n A i := mul_nonneg hc (Real.sqrt_nonneg _)
    unfold g
    rw [abs_le, abs_le, abs_le]
    exact ⟨⟨by linarith only [he,hi1,hi2],by linarith only [he]⟩,
      ⟨by linarith only [he,hi1],by linarith only [hi1,hi2]⟩,
      ⟨by linarith only [hi1,hi2],by linarith only [hi2]⟩⟩
  have hhalf (x : Fin d → ℝ) (hx : ∀ i ∈ T, x i ≤ 2 * err C n A i + g i) :
      (1/2 : ℝ) * ∑ i ∈ T, x i ≤ 3/2 * D := by
    have h := Finset.sum_le_sum hx
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    change ∑ i ∈ T, x i ≤ 2*D + ∑ i ∈ T, g i at h
    linarith only [h,hD]
  refine ⟨hhalf _ (fun i hi => (hpoint i hi).1),hhalf _ (fun i hi => (hpoint i hi).2.1),?_⟩
  have h := Finset.sum_le_sum (s := T) (fun i hi => (hpoint i hi).2.2)
  rw [Finset.sum_add_distrib] at h
  change ∑ i ∈ T, |spec A i - spec M i| ≤ D + ∑ i ∈ T, g i at h
  change (1/2 : ℝ) * ∑ i ∈ T, |spec A i - spec M i| ≤ D
  linarith only [h,hD]

end KWCompress

namespace KWCompress

/-- A simultaneous version with one common scale and no splitting of the square root. -/
theorem prefix_bound (C : ℝ) (d n : ℕ) (hn : 0 < n) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) (v : Fin d → Fin d → ℂ)
    (hv : IsOrderedEigenbasis ρhat v) :
    let P := topProj v k
    let t : ℝ := k * d / n
    let F : ℝ := C * Real.sqrt (t * (1 + t))
    dTVTop k (spec ρ) (spec ρhat) ≤ 3/2 * F ∧
    dTVTop k (spec ρhat) (spec (P * ρ * P)) ≤ 3/2 * F ∧
    dTVTop k (spec ρ) (spec (P * ρ * P)) ≤ F := by
  have hc := constant_nonneg (lt_of_lt_of_le hk1 hkd) hn hρ.1 hv hrel
  have ht : ∑ i, spec ρ i = 1 := by rw [KWMeet.trace hρ.1.isHermitian, hρ.2, Complex.one_re]
  have h := KWMeet.sum_sharp hn hkd hc (spec ρ) (KWMeet.nonneg hρ.1) ht
  rw [← mul_div_assoc] at h
  obtain ⟨h1,h2,h3⟩ := three_estimates hρ.1 hρhat hv hrel hkd hc
  have he := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 3/2 by norm_num)
  exact ⟨h1.trans he,h2.trans he,h3.trans h⟩

lemma scale (t : ℝ) (h : 0 ≤ t) :
    Real.sqrt (t * (1 + t)) ≤ Real.sqrt (2*t) + 2*t := by
  calc
    _ ≤ Real.sqrt t + t := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      nlinarith only [Real.sq_sqrt h, mul_nonneg h (Real.sqrt_nonneg t)]
    _ ≤ _ := by
      have h2 : t ≤ 2*t := by linarith
      exact add_le_add (Real.sqrt_le_sqrt h2) h2

end KWCompress

theorem solution (C : ℝ) (d n : ℕ) (hn : 0 < n) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    (k : ℕ) (hk1 : 1 ≤ k) (hkd : k ≤ d) (v : Fin d → Fin d → ℂ)
    (hv : IsOrderedEigenbasis ρhat v) :
    let P := topProj v k
    let e : ℝ := 2 * C * (Real.sqrt (2 * k * d / n) + 2 * k * d / n)
    dTVTop k (spec ρ) (spec ρhat) ≤ e ∧ dTVTop k (spec ρhat) (spec (P * ρ * P)) ≤ e ∧
      dTVTop k (spec ρ) (spec (P * ρ * P)) ≤ 2 * e := by
  have hc := KWCompress.constant_nonneg (lt_of_lt_of_le hk1 hkd) hn hρ.1 hv hrel
  obtain ⟨h1,h2,h3⟩ := KWCompress.prefix_bound C d n hn ρ ρhat hρ hρhat hrel k hk1 hkd v hv
  have h := KWCompress.scale (k*d/n) (by positivity)
  rw [← mul_div_assoc (2 : ℝ), ← mul_assoc] at h
  have hs := mul_le_mul_of_nonneg_left h hc
  have ht : 0 ≤ C * (Real.sqrt (2 * k * d / n) + 2 * k * d / n) := by positivity
  dsimp only
  exact ⟨h1.trans (by linarith only [hs,ht]),h2.trans (by linarith only [hs,ht]),
    h3.trans (by linarith only [hs,ht])⟩
