-- Prove2me | solution 1 for SemisimpleQFT.corollary_4_21
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T10:09:58.811958+00:00
-- url     : https://prove2.me/submissions/f639c527-a01a-44e4-9514-af890bb1373a

import Mathlib
import Definitions.hex_87.hex_dc.Def_SemisimpleQFT_Diagram

open SemisimpleQFT

/-- The labelling of the vertices by `x` (top row) and `y` (bottom row). -/
def ssqLab {n d : ℕ} (x y : Fin n → Fin d) : Vertex n → Fin d :=
  fun v => if v.1 then y v.2 else x v.2

/-- Pairs of row labellings are the same as vertex labellings. -/
def ssqEquiv (n d : ℕ) : (Fin n → Fin d) × (Fin n → Fin d) ≃ (Vertex n → Fin d) where
  toFun p := ssqLab p.1 p.2
  invFun f := (fun i => f (false, i), fun i => f (true, i))
  left_inv p := by ext <;> simp [ssqLab]
  right_inv f := by
    funext v
    rcases v with ⟨b, i⟩
    cases b <;> simp [ssqLab]

lemma ssq_ok_iff {n d : ℕ} (D : Diagram n) (f : Vertex n → Fin d) :
    (∀ u v : Vertex n, D u v → f u = f v) ↔ D ≤ Setoid.ker f := by
  rw [Setoid.le_def]
  exact ⟨fun h _ _ huv => Setoid.ker_def.2 (h _ _ huv), fun h u v huv => Setoid.ker_def.1 (h huv)⟩

/-- Labellings constant on the blocks of `S` correspond to labellings of the blocks. -/
def ssqQuotEquiv {n d : ℕ} (S : Diagram n) :
    {f : Vertex n → Fin d // S ≤ Setoid.ker f} ≃ (Quotient S → Fin d) where
  toFun f := Quotient.lift f.1 fun _ _ h => Setoid.ker_def.1 (f.2 h)
  invFun g := ⟨g ∘ Quotient.mk S, Setoid.le_def.2 fun h =>
    Setoid.ker_def.2 (by simp [Function.comp, Quotient.sound h])⟩
  left_inv f := by ext; rfl
  right_inv g := by funext q; induction q using Quotient.inductionOn; rfl

theorem solution {n : ℕ} (d : ℕ) (D E : Diagram n) :
    Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) = (d : ℂ) ^ cc (join D E) := by
  classical
  have hent : ∀ (S : Diagram n) (x y : Fin n → Fin d),
      schurDiagram d S x y = if S ≤ Setoid.ker (ssqLab x y) then (1 : ℂ) else 0 := by
    intro S x y
    simp only [schurDiagram, Matrix.of_apply]
    rw [← ssq_ok_iff]
    split_ifs with ha hb hb <;> first | rfl | exact absurd ha hb | exact absurd hb ha
  have h1 : Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) =
      ∑ p : (Fin n → Fin d) × (Fin n → Fin d),
        if D ≤ Setoid.ker (ssqLab p.1 p.2) ∧ E ≤ Setoid.ker (ssqLab p.1 p.2) then (1 : ℂ) else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hent,
      apply_ite star, star_one, star_zero, ite_zero_mul_ite_zero, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h2 : ∀ f : Vertex n → Fin d,
      (D ≤ Setoid.ker f ∧ E ≤ Setoid.ker f) ↔ join D E ≤ Setoid.ker f := by
    intro f; rw [join, sup_le_iff]
  rw [h1]
  refine (Fintype.sum_equiv (ssqEquiv n d) _
    (fun f => if join D E ≤ Setoid.ker f then (1 : ℂ) else 0)
    (fun p => if_congr (h2 _) rfl rfl)).trans ?_
  rw [Finset.sum_boole]
  have h3 : (Finset.univ.filter fun f : Vertex n → Fin d => join D E ≤ Setoid.ker f).card =
      d ^ cc (join D E) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (ssqQuotEquiv (d := d) (join D E)), Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_fin, cc]
  rw [h3]
  push_cast
  rfl
