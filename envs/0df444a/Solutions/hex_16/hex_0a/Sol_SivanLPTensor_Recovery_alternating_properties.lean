-- Prove2me | solution 1 for SivanLPTensor.Recovery.alternating_properties
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:15:50.247514+00:00
-- url     : https://prove2.me/submissions/1b9627b9-32d6-4e98-8e39-228e5b4bce32

import Definitions.hex_4b.hex_92.Def_SivanLPTensor_Recovery_geometryModel

open scoped BigOperators
open Matrix Finset SivanLPTensor.Recovery

namespace SivanAltAux

lemma alt_eq_det {I : Type} [Fintype I] {k : ℕ} (E : Matrix I (Fin k) ℝ) (α : Fin k → I) :
    alt E α = det (Matrix.of fun i j => E (α i) j) := by
  rw [← det_transpose, det_apply']
  rfl

lemma remaining_eq {m : ℕ} (k : Fin (m + 2)) (j : Fin (m + 1)) :
    remaining (m + 2) (k.succAbove j) k = List.ofFn (fun s : Fin m => k.succAbove (j.succAbove s)) := by
  have h1 : (remaining (m + 2) (k.succAbove j) k).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have h2 : (List.ofFn (fun s : Fin m => k.succAbove (j.succAbove s))).Pairwise (· < ·) :=
    List.pairwise_ofFn.2 fun a b hab =>
      (Fin.strictMono_succAbove k) ((Fin.strictMono_succAbove j) hab)
  refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd (h.trans h') (lt_irrefl _)) h1 h2 ?_
  rw [List.perm_ext_iff_of_nodup h1.nodup h2.nodup]
  intro a
  simp only [remaining, List.mem_filter, List.mem_finRange, true_and, List.mem_ofFn,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hac, hak⟩
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hak
    have : a' ≠ j := fun h => hac (h ▸ rfl)
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq this
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨fun h => Fin.succAbove_ne j s (Fin.succAbove_right_injective h),
      Fin.succAbove_ne k _⟩

lemma remaining_symm (m : ℕ) (j k : Fin m) : remaining m j k = remaining m k j := by
  unfold remaining
  congr 1
  funext t
  simp [and_comm]

lemma laplace2 {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) :
    det N = ∑ k, ∑ j : Fin (m + 1), (-1 : ℝ) ^ (k.val + j.val + 1) * N (Fin.last (m + 1)) k *
      N (Fin.last m).castSucc (k.succAbove j) *
      det (Matrix.of fun t s : Fin m => N t.castSucc.castSucc (k.succAbove (j.succAbove s))) := by
  rw [det_succ_row N (Fin.last _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [det_succ_row _ (Fin.last _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (-1 : ℝ) ^ ((Fin.last (m + 1)).val + k.val) * (-1) ^ ((Fin.last m).val + j.val) =
      (-1) ^ (k.val + j.val + 1) := by
    rw [← pow_add, Fin.val_last, Fin.val_last,
      show m + 1 + k.val + (m + j.val) = 2 * m + (k.val + j.val + 1) by ring, pow_add, pow_mul]
    norm_num
  simp only [submatrix_apply, Fin.succAbove_last]
  rw [← hs, show Matrix.of (fun t s : Fin m => N t.castSucc.castSucc (k.succAbove (j.succAbove s))) =
      ((N.submatrix Fin.castSucc k.succAbove).submatrix Fin.castSucc j.succAbove) from rfl]
  ring

lemma append_update {m : ℕ} (w : Fin m → Fin (m + 2) → ℝ) (z : Fin 2 → Fin (m + 2) → ℝ)
    (i : Fin m) (c : Fin (m + 2) → ℝ) :
    Fin.append (Function.update w i c) z = Function.update (Fin.append w z) (Fin.castAdd 2 i) c := by
  funext r
  refine Fin.addCases (fun t => ?_) (fun t => ?_) r
  · by_cases h : t = i
    · subst h; simp
    · simp [Function.update_of_ne h, Function.update_of_ne (fun h' => h (Fin.castAdd_inj.1 h'))]
  · rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega),
      Fin.append_right, Fin.append_right]

/-- Determinant with the last two rows fixed, multilinear in the first `m` rows. -/
noncomputable def appendDet {m : ℕ} (u v : Fin (m + 2) → ℝ) :
    MultilinearMap ℝ (fun _ : Fin m => Fin (m + 2) → ℝ) ℝ where
  toFun w := det (Matrix.of (Fin.append w (fun i : Fin 2 => if i = 0 then u else v)))
  map_update_add' w i a b := by
    cases Subsingleton.elim ‹DecidableEq (Fin m)› (instDecidableEqFin m)
    simp only [append_update]
    exact det_updateRow_add _ _ _ _
  map_update_smul' w i c a := by
    cases Subsingleton.elim ‹DecidableEq (Fin m)› (instDecidableEqFin m)
    simp only [append_update]
    exact det_updateRow_smul _ _ _ _

end SivanAltAux

open SivanAltAux in
theorem solution {D d : ℕ} (hd : 1 ≤ d)
    (E : Matrix (Fin D) (Fin (d + 2)) ℝ) :
    (∀ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ,
      alt (E * M) = Matrix.det M • alt E) ∧
    (∀ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ, Matrix.det M ≠ 0 →
      Submodule.span ℝ {alt (E * M)} = Submodule.span ℝ {alt E}) ∧
    ∀ P : Matrix (Fin d) (Fin D) ℝ, contract P (alt E) = minorContraction P E := by
  have h1 : ∀ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ, alt (E * M) = Matrix.det M • alt E := by
    intro M
    funext α
    rw [Pi.smul_apply, smul_eq_mul, alt_eq_det, alt_eq_det, mul_comm, ← det_mul]
    congr 1
  refine ⟨h1, fun M hM => ?_, fun P => ?_⟩
  · rw [h1 M]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hM) _
  -- the contraction is the determinant with rows `P * E`, `E x`, `E y`
  have hA : ∀ x y, contract P (alt E) x y =
      det (Matrix.of (Fin.append (fun t => (P * E) t) (fun i : Fin 2 => if i = 0 then E x else E y))) := by
    intro x y
    have hrow : (fun t => (P * E) t) = fun t => ∑ z, P t z • E z := by
      funext t j; simp [mul_apply, Finset.sum_apply, mul_comm]
    change _ = appendDet (E x) (E y) (fun t => (P * E) t)
    rw [hrow, MultilinearMap.map_sum]
    unfold contract
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, alt_eq_det]
    congr 2
    funext r j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) r
    · simp [Fin.append_left]
    · simp only [of_apply, Fin.append_right]
      split_ifs <;> rfl
  ext x y
  set D : Fin (d + 2) → Fin (d + 2) → ℝ := fun c k => det (deletedMinor P E c k) with hD
  set G : Fin (d + 2) → Fin (d + 2) → ℝ := fun c k =>
    (if c < k then (-1 : ℝ) ^ (c.val + k.val + 1) else (-1) ^ (c.val + k.val)) * D c k * E x c * E y k
    with hG
  have hlast : ∀ (a : Fin d → Fin (d + 2) → ℝ) (b : Fin 2 → Fin (d + 2) → ℝ),
      Fin.append a b (Fin.last (d + 1)) = b 1 := fun a b => Fin.append_right a b 1
  have hlast' : ∀ (a : Fin d → Fin (d + 2) → ℝ) (b : Fin 2 → Fin (d + 2) → ℝ),
      Fin.append a b (Fin.last d).castSucc = b 0 := fun a b => Fin.append_right a b 0
  have hcc : ∀ (a : Fin d → Fin (d + 2) → ℝ) (b : Fin 2 → Fin (d + 2) → ℝ) (t : Fin d),
      Fin.append a b t.castSucc.castSucc = a t := fun a b t => Fin.append_left a b t
  have hL : contract P (alt E) x y = ∑ k, ∑ c, if c = k then 0 else G c k := by
    rw [hA, laplace2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_succAbove _ k, if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (Fin.succAbove_ne k j)]
    simp only [of_apply, hlast, hlast', hcc, hG, hD]
    have hdm : deletedMinor P E (k.succAbove j) k =
        Matrix.of fun t s => (P * E) t (k.succAbove (j.succAbove s)) := by
      unfold deletedMinor
      rw [remaining_eq]
      funext t s
      simp [mul_apply]
    rw [hdm]
    by_cases h : j.castSucc < k
    · rw [if_pos ((Fin.succAbove_lt_iff_castSucc_lt _ _).2 h), Fin.succAbove_of_castSucc_lt _ _ h]
      simp only [Fin.val_castSucc, if_true, one_ne_zero, if_false]
      rw [show k.val + j.val + 1 = j.val + k.val + 1 by ring]
      ring
    · have h' : k ≤ j.castSucc := not_lt.1 h
      rw [if_neg (fun h2 => h ((Fin.succAbove_lt_iff_castSucc_lt _ _).1 h2)),
        Fin.succAbove_of_le_castSucc _ _ h']
      simp only [Fin.val_succ, if_true, one_ne_zero, if_false]
      rw [show k.val + j.val + 1 = j.val + 1 + k.val by ring]
      ring
  have hR : minorContraction P E x y = ∑ k, ∑ c, if c = k then 0 else G c k := by
    have e1 : (∑ k, ∑ c, if c = k then 0 else G c k) =
        ∑ k, ∑ c, ((if c < k then G c k else 0) + (if k < c then G c k else 0)) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => ?_
      rcases lt_trichotomy c k with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    rw [e1]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k c => if c < k then G c k else 0), ← Finset.sum_add_distrib]
    simp only [minorContraction, Matrix.sum_apply, Matrix.smul_apply, altTwo, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : j < k
    · have hsym : D k j = D j k := by
        simp only [hD]; unfold deletedMinor; rw [remaining_symm]
      simp only [h, if_true, not_lt.2 h.le, if_false, hG]
      rw [hsym]
      simp only [hD]
      rw [show k.val + j.val = j.val + k.val by ring, pow_succ]
      ring
    · simp [h]
  rw [hL, hR]
