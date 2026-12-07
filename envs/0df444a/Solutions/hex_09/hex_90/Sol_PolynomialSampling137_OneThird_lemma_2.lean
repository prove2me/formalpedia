-- Prove2me | solution 1 for PolynomialSampling137.OneThird.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:17:07.173785+00:00
-- url     : https://prove2.me/submissions/3e0876c5-3bd7-4545-9c60-c5fec893abf3

import Mathlib
import Definitions.hex_69.hex_56.Def_PolynomialSampling137_OneThird_AffineCubes

set_option autoImplicit false

namespace PS2
open PolynomialSampling137.OneThird

theorem avg_def {α : Type*} [Fintype α] (g : α → ℝ) :
    uniformAverage g = (∑ x, g x) / Fintype.card α := rfl

theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (g : β → ℝ) :
    uniformAverage (fun a => g (e a)) = uniformAverage g := by
  simp only [avg_def, Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem avg_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (g : α × β → ℝ) :
    uniformAverage g = uniformAverage (fun a => uniformAverage (fun b => g (a, b))) := by
  simp only [avg_def, Fintype.card_prod, Fintype.sum_prod_type, ← Finset.sum_div]
  rw [div_div, Nat.cast_mul, mul_comm (Fintype.card α : ℝ)]

theorem avg_comm {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    uniformAverage (fun a => uniformAverage (fun b => g a b)) =
      uniformAverage (fun b => uniformAverage (fun a => g a b)) := by
  simp only [avg_def, ← Finset.sum_div]
  rw [Finset.sum_comm, div_div, div_div, mul_comm]

theorem avg_shift {s : ℕ} (x : Word s) (g : Word s → ℝ) :
    uniformAverage (fun y : Word s => g (x + y)) = uniformAverage g :=
  avg_equiv (Equiv.addLeft x) g

theorem avg_mul_left {α : Type*} [Fintype α] (c : ℝ) (g : α → ℝ) :
    uniformAverage (fun a => c * g a) = c * uniformAverage g := by
  simp only [avg_def, ← Finset.mul_sum]; ring

theorem avg_nonneg {α : Type*} [Fintype α] (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) :
    0 ≤ uniformAverage g := by
  rw [avg_def]; exact div_nonneg (Finset.sum_nonneg fun a _ => hg a) (Nat.cast_nonneg _)

theorem avg_unique {α : Type*} [Fintype α] [Unique α] (g : α → ℝ) :
    uniformAverage g = g default := by
  simp [avg_def]

/-- Cauchy–Schwarz: `(E A)^2 ≤ E A^2`. -/
theorem avg_sq_le {α : Type*} [Fintype α] [Nonempty α] (A : α → ℝ) :
    (uniformAverage A) ^ 2 ≤ uniformAverage (fun a => A a ^ 2) := by
  simp only [avg_def]
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := A)
  rw [Finset.card_univ] at this
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  calc (∑ x, A x) ^ 2 * Fintype.card α ≤ (Fintype.card α * ∑ x, A x ^ 2) * Fintype.card α :=
        mul_le_mul_of_nonneg_right this hc.le
    _ = (∑ x, A x ^ 2) * (Fintype.card α : ℝ) ^ 2 := by ring

variable {s : ℕ}

/-- `G h x = ∏_v f(x + Σ_j v_j h_j)`. -/
noncomputable def G (t : ℕ) (f : Word s → ℝ) (h : Fin t → Word s) (x : Word s) : ℝ :=
  ∏ v : Word t, f (cubeVertex x h v)

theorem cubeVertex_cons (t : ℕ) (x : Word s) (h0 : Word s) (h : Fin t → Word s) (b : ZMod 2)
    (w : Word t) :
    cubeVertex x (Fin.cons h0 h) (Fin.cons b w) = cubeVertex (x + b • h0) h w := by
  funext k
  simp only [cubeVertex, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem G_succ (t : ℕ) (f : Word s → ℝ) (h0 : Word s) (h : Fin t → Word s) (x : Word s) :
    G (t + 1) f (Fin.cons h0 h) x = G t f h x * G t f h (x + h0) := by
  unfold G
  rw [← Fintype.prod_equiv (Fin.consEquiv (fun _ => ZMod 2))
    (fun p : ZMod 2 × Word t => f (cubeVertex x (Fin.cons h0 h) (Fin.cons p.1 p.2)))
    (fun v => f (cubeVertex x (Fin.cons h0 h) v)) (fun p => rfl)]
  rw [Fintype.prod_prod_type]
  simp only [cubeVertex_cons]
  rw [show (∏ b : ZMod 2, ∏ w : Word t, f (cubeVertex (x + b • h0) h w)) =
      (∏ w : Word t, f (cubeVertex (x + (0 : ZMod 2) • h0) h w)) *
        ∏ w : Word t, f (cubeVertex (x + (1 : ZMod 2) • h0) h w) from
      Fin.prod_univ_two (fun b : ZMod 2 => ∏ w : Word t, f (cubeVertex (x + b • h0) h w))]
  simp

theorem cube_eq (t : ℕ) (f : Word s → ℝ) :
    cubeAverage t f = uniformAverage (fun h : Fin t → Word s =>
      uniformAverage (fun x => G t f h x)) := by
  unfold cubeAverage
  rw [avg_comm]; rfl

theorem cube_succ (t : ℕ) (f : Word s → ℝ) :
    cubeAverage (t + 1) f = uniformAverage (fun h : Fin t → Word s =>
      (uniformAverage (fun x => G t f h x)) ^ 2) := by
  rw [cube_eq]
  -- split h = cons h0 h'
  rw [← avg_equiv (Fin.consEquiv (fun _ => Word s))
    (fun h : Fin (t + 1) → Word s => uniformAverage (fun x => G (t + 1) f h x))]
  rw [avg_prod (fun p : Word s × (Fin t → Word s) =>
    uniformAverage (fun x => G (t + 1) f (Fin.consEquiv (fun _ => Word s) p) x))]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, G_succ]
  rw [avg_comm]
  congr 1; funext h
  have inner : ∀ x : Word s, uniformAverage (fun h0 : Word s => G t f h x * G t f h (x + h0)) =
      uniformAverage (G t f h) * G t f h x := by
    intro x
    rw [avg_mul_left, avg_shift x (G t f h), mul_comm]
  rw [avg_comm (fun (h0 : Word s) (x : Word s) => G t f h x * G t f h (x + h0))]
  simp only [inner, avg_mul_left]
  rw [sq]

theorem cube0 (f : Word s → ℝ) : cubeAverage 0 f = uniformAverage f := by
  unfold cubeAverage
  congr 1; funext x
  rw [avg_unique]
  rw [Fintype.prod_unique]
  congr 1
  funext k; simp [cubeVertex]

theorem main (f : Word s → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∀ t : ℕ, (uniformAverage f) ^ (2 ^ t) ≤ cubeAverage t f := by
  intro t
  induction t with
  | zero => rw [cube0]; simp
  | succ t ih =>
    have h0 : 0 ≤ (uniformAverage f) ^ (2 ^ t) := pow_nonneg (avg_nonneg f hf) _
    rw [cube_succ, pow_succ, pow_mul]
    calc ((uniformAverage f) ^ (2 ^ t)) ^ 2 ≤ (cubeAverage t f) ^ 2 :=
          pow_le_pow_left₀ h0 ih 2
      _ = (uniformAverage (fun h : Fin t → Word s => uniformAverage (fun x => G t f h x))) ^ 2 := by
          rw [cube_eq]
      _ ≤ _ := avg_sq_le _

end PS2

open PolynomialSampling137.OneThird in
theorem solution (s t : ℕ) (ht : 1 ≤ t) (f : Word s → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (uniformAverage f) ^ (2 ^ t) ≤ cubeAverage t f :=
  PS2.main f (fun z => (hf z).1) t
