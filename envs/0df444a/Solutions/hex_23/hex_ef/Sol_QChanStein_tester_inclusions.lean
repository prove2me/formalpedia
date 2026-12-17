-- Prove2me | solution 1 for QChanStein.tester_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:35:48.881368+00:00
-- url     : https://prove2.me/submissions/698a1f07-ac0d-4119-84b6-8c1abb93187f

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein
open RegChannelRenyi

namespace TIaux

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

lemma sum_snoc {α : Type} [Fintype α] {k : ℕ} (f : (Fin (k + 1) → α) → ℂ) :
    ∑ v, f v = ∑ v' : Fin k → α, ∑ x : α, f (Fin.snoc v' x) := by
  rw [← (Fin.snocEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma tp_choi (C : MatrixMap a b ℂ) (hC : IsCPTP C) (x x' : a) :
    ∑ y, choiAB C (x, y) (x', y) = if x = x' then 1 else 0 := by
  have h := hC.2 (Matrix.single x x' 1)
  have e : ∑ y, choiAB C (x, y) (x', y) = (C (Matrix.single x x' 1)).trace := by
    simp only [choiAB, Matrix.of_apply, choi, MatrixMap.choi_matrix, Matrix.trace, Matrix.diag]
  rw [e, h]
  by_cases hxx : x = x'
  · subst hxx; simp
  · rw [if_neg hxx]; exact Matrix.trace_single_eq_of_ne x x' 1 hxx

def ptl {k : ℕ} (M : Matrix (AdaIdx a b k) (AdaIdx a b k) ℂ) : Matrix (Idx a b k) (Idx a b k) ℂ :=
  Matrix.of fun p q => ∑ x : a,
    M (Fin.snoc (α := fun _ => a) p.1 x, p.2) (Fin.snoc (α := fun _ => a) q.1 x, q.2)

def splitE (k : ℕ) : Idx a b k × (a × b) ≃ Idx a b (k + 1) where
  toFun z := (Fin.snoc (α := fun _ => a) z.1.1 z.2.1, Fin.snoc (α := fun _ => b) z.1.2 z.2.2)
  invFun p := ((Fin.init p.1, Fin.init p.2), (p.1 (Fin.last k), p.2 (Fin.last k)))
  left_inv z := by simp
  right_inv p := by simp

lemma sum_split {k : ℕ} (f : Idx a b (k + 1) → ℂ) :
    ∑ p, f p = ∑ p' : Idx a b k, ∑ z : a × b, f (splitE k (p', z)) := by
  rw [← (splitE k).sum_comp, Fintype.sum_prod_type]

lemma trace_kronLastB {k : ℕ} (M : Matrix (AdaIdx a b k) (AdaIdx a b k) ℂ)
    (C : Fin (k + 1) → MatrixMap a b ℂ) (hC : IsCPTP (C (Fin.last k))) :
    (kronLastB M * prodChoi C).trace = (ptl M * prodChoi (fun i => C (Fin.castSucc i))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_split]
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  simp_rw [sum_split (k := k) (f := fun q => kronLastB M _ q * prodChoi C q _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q' _ => ?_)
  simp only [splitE, Equiv.coe_fn_mk, kronLastB, prodChoi, ptl, Matrix.of_apply, Fin.init_snoc,
    Fin.snoc_last, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fintype.sum_prod_type]
  set P := ∏ x, choiAB (C x.castSucc) (q'.1 x, q'.2 x) (p'.1 x, p'.2 x) with hP
  simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm]
  have hx : ∀ x', ∑ y, M (Fin.snoc p'.1 x, p'.2) (Fin.snoc q'.1 x', q'.2) *
      (P * choiAB (C (Fin.last k)) (x', y) (x, y)) =
      M (Fin.snoc p'.1 x, p'.2) (Fin.snoc q'.1 x', q'.2) * P * (if x' = x then 1 else 0) := by
    intro x'
    rw [← tp_choi _ hC x' x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  simp_rw [hx]
  simp

lemma ada_trace (m : ℕ) (R : (k : ℕ) → Matrix (AdaIdx a b k) (AdaIdx a b k) ℂ)
    (hchain : ∀ k < m, ptraceLastA (R (k + 1)) = kronLastB (R k)) (htr : (R 0).trace = 1) :
    ∀ k ≤ m, ∀ C : Fin (k + 1) → MatrixMap a b ℂ, (∀ i, IsCPTP (C i)) →
      (kronLastB (R k) * prodChoi C).trace = 1 := by
  intro k
  induction k with
  | zero =>
    intro _ C hC
    rw [trace_kronLastB _ _ (hC _), ← htr]
    simp [Matrix.trace, Matrix.mul_apply, ptl, prodChoi, Fintype.sum_prod_type, sum_snoc]
  | succ k ih =>
    intro hk C hC
    rw [trace_kronLastB _ _ (hC _)]
    have h1 : ptl (R (k + 1)) = kronLastB (R k) := hchain k (by omega)
    rw [h1]
    exact ih (by omega) _ (fun i => hC _)

def comb (m k : ℕ) (x : Fin (k + 1) → a) (s : {i : Fin (m + 1) // k < i.val} → a) :
    Fin (m + 1) → a :=
  fun i => if h : i.val < k + 1 then x ⟨i.val, h⟩ else s ⟨i, by omega⟩

def marg (m : ℕ) (σ : Matrix (Fin (m + 1) → a) (Fin (m + 1) → a) ℂ) (k : ℕ) :
    Matrix (Fin (k + 1) → a) (Fin (k + 1) → a) ℂ :=
  ∑ s : {i : Fin (m + 1) // k < i.val} → a,
    σ.submatrix (fun x => comb m k x s) (fun x => comb m k x s)

lemma marg_psd (m : ℕ) (σ : Matrix (Fin (m + 1) → a) (Fin (m + 1) → a) ℂ) (hσ : σ.PosSemidef)
    (k : ℕ) : (marg m σ k).PosSemidef :=
  Matrix.posSemidef_sum _ (fun s _ => hσ.submatrix _)

lemma marg_top (m : ℕ) (σ : Matrix (Fin (m + 1) → a) (Fin (m + 1) → a) ℂ) : marg m σ m = σ := by
  haveI hE : IsEmpty {i : Fin (m + 1) // m < i.val} :=
    ⟨fun i => by have h1 := i.1.isLt; have h2 := i.2; omega⟩
  ext x y
  simp only [marg, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_unique]
  have hc : ∀ (z : Fin (m + 1) → a) (s : {i : Fin (m + 1) // m < i.val} → a), comb m m z s = z := by
    intro z s
    funext i
    simp only [comb, dif_pos i.isLt]
  rw [hc, hc]

lemma marg_trace (m : ℕ) (σ : Matrix (Fin (m + 1) → a) (Fin (m + 1) → a) ℂ) :
    (marg m σ 0).trace = σ.trace := by
  let Ψ : (Fin 1 → a) × ({i : Fin (m + 1) // 0 < i.val} → a) ≃ (Fin (m + 1) → a) :=
    { toFun := fun z => comb m 0 z.1 z.2
      invFun := fun u => (fun j => u ⟨j.val, by omega⟩, fun i => u i.1)
      left_inv := by
        intro z
        ext j
        · have hj : j.val < 0 + 1 := j.isLt
          simp only [comb, dif_pos hj]
        · have hj : ¬ (j.1.val < 0 + 1) := by have := j.2; omega
          simp only [comb, dif_neg hj]
      right_inv := by
        intro u
        funext i
        by_cases hi : i.val < 0 + 1
        · simp only [comb, dif_pos hi]
        · simp only [comb, dif_neg hi] }
  simp only [marg, Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [← Ψ.sum_comp, Fintype.sum_prod_type]
  rfl

lemma comb_snoc (m k : ℕ) (hk : k < m) (xa : Fin (k + 1) → a) (x : a)
    (s : {i : Fin (m + 1) // k + 1 < i.val} → a) :
    comb m (k + 1) (Fin.snoc (α := fun _ => a) xa x) s =
      comb m k xa (fun i => if h : i.1.val = k + 1 then x else s ⟨i.1, by have := i.2; omega⟩) := by
  funext i
  by_cases h1 : i.val < k + 1
  · have h2 : i.val < k + 1 + 1 := by omega
    simp only [comb, dif_pos h1, dif_pos h2, Fin.snoc, h1, dif_pos]
    rfl
  · by_cases h3 : i.val = k + 1
    · have h2 : i.val < k + 1 + 1 := by omega
      simp only [comb, dif_neg h1, dif_pos h2, Fin.snoc, h3, lt_irrefl, dif_neg, not_false_eq_true,
        dif_pos]
      rfl
    · have h2 : ¬ i.val < k + 1 + 1 := by omega
      simp only [comb, dif_neg h1, dif_neg h2, h3, dif_neg, not_false_eq_true]

lemma marg_chain (m : ℕ) (σ : Matrix (Fin (m + 1) → a) (Fin (m + 1) → a) ℂ) (k : ℕ) (hk : k < m)
    (xa ya : Fin (k + 1) → a) :
    ∑ x : a, marg m σ (k + 1) (Fin.snoc (α := fun _ => a) xa x) (Fin.snoc (α := fun _ => a) ya x) =
      marg m σ k xa ya := by
  let Φ : a × ({i : Fin (m + 1) // k + 1 < i.val} → a) ≃ ({i : Fin (m + 1) // k < i.val} → a) :=
    { toFun := fun z i => if h : i.1.val = k + 1 then z.1 else z.2 ⟨i.1, by have := i.2; omega⟩
      invFun := fun s' => (s' ⟨⟨k + 1, by omega⟩, by simp⟩, fun i => s' ⟨i.1, by have := i.2; omega⟩)
      left_inv := by
        intro z
        ext j
        · simp
        · have hj : ¬ (j.1.val = k + 1) := by have := j.2; omega
          simp only [dif_neg hj]
      right_inv := by
        intro s'
        funext i
        by_cases hi : i.1.val = k + 1
        · simp only [dif_pos hi]
          congr 1
          apply Subtype.ext
          apply Fin.ext
          simp [hi]
        · simp only [dif_neg hi] }
  simp only [marg, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [← Φ.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => ?_))
  rw [comb_snoc m k hk, comb_snoc m k hk]
  rfl

lemma one_split {k : ℕ} (u v : Fin (k + 1) → b) :
    (1 : Matrix (Fin (k + 1) → b) (Fin (k + 1) → b) ℂ) u v =
      (1 : Matrix (Fin k → b) (Fin k → b) ℂ) (Fin.init u) (Fin.init v) *
        (if u (Fin.last k) = v (Fin.last k) then 1 else 0) := by
  simp only [Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : Fin.init u = Fin.init v
    · have h2 : u (Fin.last k) ≠ v (Fin.last k) := by
        intro h2; apply h; rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, h1, h2]
      simp [h1, h2]
    · simp [h1]

end TIaux

open TIaux in
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) (hn : 1 ≤ n) :
    parTesters a b n ⊆ adaTesters a b n ∧ adaTesters a b n ⊆ genTesters a b n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rintro T ⟨h1, h2, σ, hσ, hσtr, hW⟩
    refine ⟨h1, h2, ?_⟩
    show ∃ R : (k : ℕ) → Matrix (AdaIdx a b k) (AdaIdx a b k) ℂ,
      (∀ k ≤ m, (R k).PosSemidef) ∧
      (∀ k < m, ptraceLastA (R (k + 1)) = kronLastB (R k)) ∧
      (R 0).trace = 1 ∧
      T.1 + T.2 = kronLastB (R m)
    refine ⟨fun k => marg m σ k ⊗ₖ (1 : Matrix (Fin k → b) (Fin k → b) ℂ), ?_, ?_, ?_, ?_⟩
    · intro k _
      exact (marg_psd m σ hσ k).kronecker Matrix.PosSemidef.one
    · intro k hk
      ext p q
      show ∑ x : a, marg m σ (k + 1) (Fin.snoc (α := fun _ => a) p.1 x)
          (Fin.snoc (α := fun _ => a) q.1 x) * (1 : Matrix (Fin (k + 1) → b) (Fin (k + 1) → b) ℂ) p.2 q.2 =
        marg m σ k p.1 q.1 * (1 : Matrix (Fin k → b) (Fin k → b) ℂ) (Fin.init p.2) (Fin.init q.2) *
          (if p.2 (Fin.last k) = q.2 (Fin.last k) then 1 else 0)
      rw [← Finset.sum_mul, marg_chain m σ k hk, one_split, mul_assoc]
    · rw [Matrix.trace_kronecker, marg_trace, hσtr, Matrix.trace_one]
      simp
    · rw [hW]
      ext p q
      show σ p.1 q.1 * (1 : Matrix (Fin (m + 1) → b) (Fin (m + 1) → b) ℂ) p.2 q.2 =
        marg m σ m p.1 q.1 * (1 : Matrix (Fin m → b) (Fin m → b) ℂ) (Fin.init p.2) (Fin.init q.2) *
          (if p.2 (Fin.last m) = q.2 (Fin.last m) then 1 else 0)
      rw [marg_top, one_split, mul_assoc]
  · rintro T ⟨h1, h2, hN⟩
    refine ⟨h1, h2, fun C hC => ?_⟩
    obtain ⟨R, _, hchain, htr, hW⟩ := hN
    rw [hW]
    exact ada_trace m R hchain htr m le_rfl C hC
