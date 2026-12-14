-- Prove2me | solution 1 for FoxmanQFT.lemma_4_20
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:18:47.741757+00:00
-- url     : https://prove2.me/submissions/a55c6205-f22a-41dc-abb8-cf6560238e11

import Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams

open FoxmanQFT
open SemisimpleQFT

namespace P2M_1f5dd1d1

variable {n : ℕ} {d : ℕ}

/-- The colouring of the closure picture attached to a top labelling `y` (middle row) and a
bottom labelling `x` (rows 0 and 2). -/
def colr (x y : Fin n → Fin d) (a : Fin 3 × Fin n) : Fin d := if a.1 = 1 then y a.2 else x a.2

/-- A colouring of the closure picture compatible with the generating relation. -/
def Compat (D E : Diagram n) (c : Fin 3 × Fin n → Fin d) : Prop :=
  ∀ a b, closureRel D E a b → c a = c b

lemma key_iff (D E : Diagram n) (x y : Fin n → Fin d) :
    ((∀ u v : Vertex n, D u v →
        (if u.1 then x u.2 else y u.2) = (if v.1 then x v.2 else y v.2)) ∧
     (∀ u v : Vertex n, E u v →
        (if u.1 then x u.2 else y u.2) = (if v.1 then x v.2 else y v.2))) ↔
    Compat D E (colr x y) := by
  constructor
  · rintro ⟨hD, hE⟩ a b hab
    rcases hab with (⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩) | ⟨ha0, hb2, hab⟩
    · have := hD (!u.1, u.2) (!v.1, v.2) huv
      rcases u with ⟨b1, i⟩
      rcases v with ⟨b2, j⟩
      cases b1 <;> cases b2 <;> simpa [colr, upper] using this
    · have := hE u v huv
      rcases u with ⟨b1, i⟩
      rcases v with ⟨b2, j⟩
      cases b1 <;> cases b2 <;> simpa [colr, lower] using this
    · simp [colr, ha0, hb2, hab]
  · intro hQ
    refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
    · have h := hQ (upper (!u.1, u.2)) (upper (!v.1, v.2))
        (Or.inl (Or.inl ⟨(!u.1, u.2), (!v.1, v.2), rfl, rfl, by
          show D (!!u.1, u.2) (!!v.1, v.2)
          simpa only [Bool.not_not] using huv⟩))
      rcases u with ⟨b1, i⟩
      rcases v with ⟨b2, j⟩
      cases b1 <;> cases b2 <;> simpa [colr, upper] using h
    · have h := hQ (lower u) (lower v) (Or.inl (Or.inr ⟨u, v, rfl, rfl, huv⟩))
      rcases u with ⟨b1, i⟩
      rcases v with ⟨b2, j⟩
      cases b1 <;> cases b2 <;> simpa [colr, lower] using h

lemma compat_eqv {D E : Diagram n} {c : Fin 3 × Fin n → Fin d} (hc : Compat D E c)
    (a b : Fin 3 × Fin n) (h : Relation.EqvGen (closureRel D E) a b) : c a = c b := by
  induction h with
  | rel x y hxy => exact hc x y hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Compatible colourings are the functions on the set of components. -/
def quotEquiv (D E : Diagram n) :
    {c : Fin 3 × Fin n → Fin d // Compat D E c} ≃ (Quotient (closure D E) → Fin d) where
  toFun c := Quotient.lift c.1 (fun a b h => compat_eqv c.2 a b h)
  invFun f := ⟨fun a => f (Quotient.mk (closure D E) a), fun a b h =>
    congrArg f (Quot.sound (Relation.EqvGen.rel a b h))⟩
  left_inv c := rfl
  right_inv f := by
    funext q
    induction q using Quotient.inductionOn
    rfl

lemma card_compat (D E : Diagram n) :
    Nat.card {c : Fin 3 × Fin n → Fin d // Compat D E c} = d ^ ccClosure D E := by
  unfold ccClosure
  rw [Nat.card_congr (quotEquiv D E), Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d),
    Fintype.card_fin]

lemma colr_recover {D E : Diagram n} {c : Fin 3 × Fin n → Fin d} (hc : Compat D E c) :
    colr (fun k => c (0, k)) (fun k => c (1, k)) = c := by
  funext a
  rcases a with ⟨r, k⟩
  have hr : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide
  rcases hr r with rfl | rfl | rfl
  · unfold colr
    rw [if_neg (show ((0, k) : Fin 3 × Fin n).1 ≠ 1 from (by decide : (0 : Fin 3) ≠ 1))]
  · unfold colr
    rw [if_pos (show ((1, k) : Fin 3 × Fin n).1 = 1 from rfl)]
  · unfold colr
    rw [if_neg (show ((2, k) : Fin 3 × Fin n).1 ≠ 1 from (by decide : (2 : Fin 3) ≠ 1))]
    exact hc (0, k) (2, k) (Or.inr ⟨rfl, rfl, rfl⟩)

/-- Pairs of labellings compatible with both diagrams are the compatible colourings. -/
def pairEquiv (D E : Diagram n) :
    {p : (Fin n → Fin d) × (Fin n → Fin d) // Compat D E (colr p.1 p.2)} ≃
    {c : Fin 3 × Fin n → Fin d // Compat D E c} where
  toFun p := ⟨colr p.1.1 p.1.2, p.2⟩
  invFun c := ⟨(fun k => c.1 (0, k), fun k => c.1 (1, k)), by
    show Compat D E (colr (fun k => c.1 (0, k)) (fun k => c.1 (1, k)))
    rw [colr_recover c.2]
    exact c.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · funext k
      show colr x y (0, k) = x k
      unfold colr
      rw [if_neg (show ((0, k) : Fin 3 × Fin n).1 ≠ 1 from (by decide : (0 : Fin 3) ≠ 1))]
    · funext k
      show colr x y (1, k) = y k
      unfold colr
      rw [if_pos (show ((1, k) : Fin 3 × Fin n).1 = 1 from rfl)]
  right_inv c := Subtype.ext (colr_recover c.2)

open scoped Classical in
lemma trace_eq (D E : Diagram n) :
    Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) =
      ∑ x : Fin n → Fin d, ∑ y : Fin n → Fin d,
        if Compat D E (colr x y) then (1 : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hk := key_iff D E x y
  simp only [schurDiagram, Matrix.of_apply]
  by_cases hD : ∀ u v : Vertex n, D u v →
      (if u.1 then x u.2 else y u.2) = (if v.1 then x v.2 else y v.2) <;>
  by_cases hE : ∀ u v : Vertex n, E u v →
      (if u.1 then x u.2 else y u.2) = (if v.1 then x v.2 else y v.2)
  · rw [ite_cond_eq_true _ _ (eq_true hD), ite_cond_eq_true _ _ (eq_true hE),
      ite_cond_eq_true _ _ (eq_true (hk.mp ⟨hD, hE⟩))]
    simp
  · rw [ite_cond_eq_true _ _ (eq_true hD), ite_cond_eq_false _ _ (eq_false hE),
      ite_cond_eq_false _ _ (eq_false (fun h => hE (hk.mpr h).2))]
    simp
  · rw [ite_cond_eq_false _ _ (eq_false hD), ite_cond_eq_true _ _ (eq_true hE),
      ite_cond_eq_false _ _ (eq_false (fun h => hD (hk.mpr h).1))]
    simp
  · rw [ite_cond_eq_false _ _ (eq_false hD), ite_cond_eq_false _ _ (eq_false hE),
      ite_cond_eq_false _ _ (eq_false (fun h => hD (hk.mpr h).1))]
    simp

end P2M_1f5dd1d1

theorem solution {n : ℕ} (d : ℕ) (D E : Diagram n) :
    Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) =
      (d : ℂ) ^ ccClosure D E := by
  classical
  rw [P2M_1f5dd1d1.trace_eq, ← Nat.cast_pow, ← P2M_1f5dd1d1.card_compat (d := d) D E,
    ← Nat.card_congr (P2M_1f5dd1d1.pairEquiv (d := d) D E), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : P2M_1f5dd1d1.Compat D E (P2M_1f5dd1d1.colr x y) <;> simp [h]
