-- Prove2me | Definitions.hex_30.hex_5d.Def_SQChunk010
-- name    : SQChunk010
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:11:06.101789+00:00
-- url     : https://prove2.me/theorems/305da493-0806-509c-9e4f-fd558d9cb238
-- title:
--   Square exponentiation chunk 10
-- statement:
--   Chunk 10 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk009.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_10.metadata.json.

import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_51.hex_57.Def_SQChunk008
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Spectral.Semiring -/
/-!
# Coefficient tensors on a finite set of named sites

We store a finite sum of pure tensors. Restriction acts by a local matrix
on every summand and compares the resulting coefficient arrays. It need
not preserve the chosen decomposition. Every array has a coordinate
expansion, and two expansions of the same array restrict to each other.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

structure Raw (K S : Type) where
  leg : S → Type
  term : Type
  [fleg : ∀ s, Fintype (leg s)]
  [fterm : Fintype term]
  factor : term → (s : S) → leg s → K

attribute [instance] Raw.fleg Raw.fterm

namespace Raw

variable {K S : Type} [Field K] [Fintype S]

def coeff (A : Raw K S) (x : ∀ s, A.leg s) : K :=
  ∑ i : A.term, ∏ s, A.factor i s (x s)

def Restricts (A B : Raw K S) : Prop :=
  ∃ L : (s : S) → B.leg s → A.leg s → K, ∀ x : ∀ s, B.leg s,
    B.coeff x = ∑ i : A.term, ∏ s, ∑ y : A.leg s, L s (x s) y * A.factor i s y

instance : Zero (Raw K S) :=
  ⟨⟨fun _ => Empty, Empty, fun i => i.elim⟩⟩

instance : One (Raw K S) :=
  ⟨⟨fun _ => Unit, Unit, fun _ _ _ => 1⟩⟩

instance : Add (Raw K S) where
  add A B := ⟨fun s => A.leg s ⊕ B.leg s, A.term ⊕ B.term,
    fun i s => Sum.elim
      (fun j => Sum.elim (A.factor j s) (fun _ => 0))
      (fun j => Sum.elim (fun _ => 0) (B.factor j s)) i⟩

instance : Mul (Raw K S) where
  mul A B := ⟨fun s => A.leg s × B.leg s, A.term × B.term,
    fun i s x => A.factor i.1 s x.1 * B.factor i.2 s x.2⟩

variable {A B C : Raw K S}

/-- Copying or selecting local coordinates is a restriction. -/
theorem Restricts.pullback (f : ∀ s, B.leg s → A.leg s)
    (h : ∀ x, B.coeff x = A.coeff (fun s => f s (x s))) : A.Restricts B := by
  classical
  refine ⟨fun s x y => if y = f s x then 1 else 0, fun x => ?_⟩
  rw [h]
  simp [coeff, ite_mul]

theorem Restricts.refl (A : Raw K S) : A.Restricts A :=
  Restricts.pullback (fun _ x => x) (fun _ => rfl)

theorem expand [DecidableEq S] (A : Raw K S) (v : ∀ s, A.leg s → K) :
    (∑ i : A.term, ∏ s, ∑ y : A.leg s, v s y * A.factor i s y) =
      ∑ y : ∀ s, A.leg s, (∏ s, v s (y s)) * A.coeff y := by
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib, coeff, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Formula independent of the chosen expansions of both arrays. -/
theorem restricts_iff [DecidableEq S] (A B : Raw K S) :
    A.Restricts B ↔
      ∃ L : (s : S) → B.leg s → A.leg s → K, ∀ x : ∀ s, B.leg s,
        B.coeff x = ∑ y : ∀ s, A.leg s, (∏ s, L s (x s) (y s)) * A.coeff y := by
  simp only [Restricts, expand]

theorem Restricts.trans (h : A.Restricts B) (g : B.Restricts C) : A.Restricts C := by
  classical
  obtain ⟨L, hL⟩ := h
  obtain ⟨P, hP⟩ := (restricts_iff B C).mp g
  refine ⟨fun s x z => ∑ y, P s x y * L s y z, fun x => ?_⟩
  rw [hP]
  simp only [hL, Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fintype.prod_sum (fun s y => ∑ z, P s (x s) y * (L s y z * A.factor i s z))]
  apply Finset.prod_congr rfl
  intro s _
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

instance : Setoid (Raw K S) where
  r A B := A.Restricts B ∧ B.Restricts A
  iseqv := ⟨fun A => ⟨.refl A, .refl A⟩, fun h => ⟨h.2, h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

theorem equiv_coeff (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ x, A.coeff x = B.coeff (fun s => f s (x s))) : A ≈ B := by
  refine ⟨Restricts.pullback (fun s => (f s).symm) ?_, Restricts.pullback (fun s => f s) h⟩
  intro x
  simp only [h, Equiv.apply_symm_apply]

theorem relabel (e : A.term ≃ B.term) (f : ∀ s, A.leg s ≃ B.leg s)
    (h : ∀ i s x, A.factor i s x = B.factor (e i) s (f s x)) : A ≈ B := by
  refine equiv_coeff f fun x => ?_
  simp only [coeff, h]
  exact e.sum_comp (fun i => ∏ s, B.factor i s (f s (x s)))

end Raw
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-!
# Direct sums and products of restrictions

Use block diagonal matrices for sums and Kronecker products for products.
The identities concern coefficient arrays and require no termwise
correspondence between the decompositions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] {A B C D : Raw K S}

theorem coeff_mul (A B : Raw K S) (x : ∀ s, (A * B).leg s) :
    (A * B).coeff x = A.coeff (fun s => (x s).1) * B.coeff (fun s => (x s).2) := by
  change (∑ i : A.term × B.term, ∏ s, A.factor i.1 s (x s).1 * B.factor i.2 s (x s).2) = _
  simp only [coeff, Fintype.sum_prod_type, Finset.prod_mul_distrib, Finset.sum_mul_sum]

theorem Restricts.mul (h : A.Restricts B) (g : C.Restricts D) :
    (A * C).Restricts (B * D) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := g
  refine ⟨fun s x y => L s x.1 y.1 * M s x.2 y.2, fun x => ?_⟩
  rw [coeff_mul, hL, hM]
  change _ = ∑ i : A.term × C.term, ∏ s, ∑ y : A.leg s × C.leg s,
    L s (x s).1 y.1 * M s (x s).2 y.2 * (A.factor i.1 s y.1 * C.factor i.2 s y.2)
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-- Equality of coefficient arrays survives extending the factors by zero. -/
theorem extend {I J : Type} [Fintype I] [Fintype J] {Z : S → Type}
    (f : I → (s : S) → Z s → K) (g : J → (s : S) → Z s → K)
    (h : ∀ x : ∀ s, Z s, (∑ i, ∏ s, f i s (x s)) = ∑ j, ∏ s, g j s (x s))
    {u : I → S → K} {v : J → S → K}
    (huv : ∀ s, (∃ z, (∀ i, u i s = f i s z) ∧ (∀ j, v j s = g j s z)) ∨
      ((∀ i, u i s = 0) ∧ (∀ j, v j s = 0))) :
    (∑ i, ∏ s, u i s) = ∑ j, ∏ s, v j s := by
  classical
  by_cases he : ∃ s, (∀ i, u i s = 0) ∧ (∀ j, v j s = 0)
  · obtain ⟨s, hu, hv⟩ := he
    exact (Finset.sum_eq_zero fun i _ => Finset.prod_eq_zero (Finset.mem_univ s) (hu i)).trans
      (Finset.sum_eq_zero fun j _ => Finset.prod_eq_zero (Finset.mem_univ s) (hv j)).symm
  · have hx (s : S) := (huv s).resolve_right fun hs => he ⟨s, hs⟩
    choose x hu hv using hx
    simp only [hu, hv, h]

theorem Restricts.add (h : A.Restricts B) (g : C.Restricts D) :
    (A + C).Restricts (B + D) := by
  obtain ⟨L, hL⟩ := h
  obtain ⟨M, hM⟩ := g
  let N (s : S) : B.leg s ⊕ D.leg s → A.leg s ⊕ C.leg s → K :=
    Sum.elim (fun b => Sum.elim (L s b) (fun _ => 0))
      (fun d => Sum.elim (fun _ => 0) (M s d))
  have left (i : A.term) (s : S) (y : A.leg s ⊕ C.leg s) :
      (A + C).factor (.inl i) s y = Sum.elim (A.factor i s) (fun _ => 0) y := rfl
  have right (i : C.term) (s : S) (y : A.leg s ⊕ C.leg s) :
      (A + C).factor (.inr i) s y = Sum.elim (fun _ => 0) (C.factor i s) y := rfl
  refine ⟨N, fun x => ?_⟩
  change (∑ i : B.term ⊕ D.term, ∏ s, (B + D).factor i s (x s)) =
    ∑ i : A.term ⊕ C.term, ∏ s, ∑ y : A.leg s ⊕ C.leg s,
      N s (x s) y * (A + C).factor i s y
  simp only [Fintype.sum_sum_type, left, right]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine extend B.factor (fun i s z => ∑ y, L s z y * A.factor i s y) hL ?_
    intro s
    cases x s with
    | inl z => exact Or.inl ⟨z, fun _ => rfl, fun _ => by simp [N]⟩
    | inr z => exact Or.inr ⟨fun _ => rfl, fun _ => by simp [N]⟩
  · refine extend D.factor (fun i s z => ∑ y, M s z y * C.factor i s y) hM ?_
    intro s
    cases x s with
    | inl z => exact Or.inr ⟨fun _ => rfl, fun _ => by simp [N]⟩
    | inr z => exact Or.inl ⟨z, fun _ => rfl, fun _ => by simp [N]⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

section
/-!
# Semiring laws up to mutual restriction

Each identity reindexes the terms and the coordinates at every site by
the same sum or product equivalence.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] (A B C : Raw K S)

theorem comm_add : A + B ≈ B + A := by
  refine relabel (Equiv.sumComm _ _) (fun _ => Equiv.sumComm _ _) ?_
  rintro (i | i) s (x | x) <;> rfl

theorem assoc_add : (A + B) + C ≈ A + (B + C) := by
  refine relabel (Equiv.sumAssoc _ _ _) (fun _ => Equiv.sumAssoc _ _ _) ?_
  rintro ((i | i) | i) s ((x | x) | x) <;> rfl

theorem nil_add : 0 + A ≈ A := by
  refine relabel (Equiv.emptySum Empty _) (fun _ => Equiv.emptySum Empty _) ?_
  rintro (i | i)
  · exact i.elim
  rintro s (x | x)
  · exact x.elim
  rfl

theorem comm_mul : A * B ≈ B * A := by
  refine relabel (Equiv.prodComm _ _) (fun _ => Equiv.prodComm _ _) ?_
  intro i s x
  exact mul_comm _ _

theorem assoc_mul : (A * B) * C ≈ A * (B * C) := by
  refine relabel (Equiv.prodAssoc _ _ _) (fun _ => Equiv.prodAssoc _ _ _) ?_
  intro i s x
  exact mul_assoc _ _ _

theorem unit_mul : 1 * A ≈ A := by
  refine relabel (Equiv.punitProd _) (fun _ => Equiv.punitProd _) ?_
  intro i s x
  exact one_mul _

theorem nil_mul : 0 * A ≈ 0 := by
  refine relabel (Equiv.emptyProd _) (fun _ => Equiv.emptyProd _) ?_
  intro i
  exact i.1.elim

theorem distrib_left : A * (B + C) ≈ A * B + A * C := by
  refine relabel (Equiv.prodSumDistrib _ _ _) (fun _ => Equiv.prodSumDistrib _ _ _) ?_
  rintro ⟨i, j | j⟩ s ⟨x, y | y⟩
  · rfl
  · exact mul_zero _
  · exact mul_zero _
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# The restriction semiring on a fixed finite set of sites
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral

/-- Coefficient tensors modulo mutual local linear restriction. -/
def Tensor (K S : Type) [Field K] [Fintype S] :=
  Quotient (inferInstance : Setoid (Raw K S))

namespace Tensor

variable {K S : Type} [Field K] [Fintype S]

def ofRaw (A : Raw K S) : Tensor K S := Quotient.mk _ A

theorem ofRaw_eq {A B : Raw K S} (h : A ≈ B) : ofRaw A = ofRaw B :=
  Quotient.sound h

instance : LE (Tensor K S) :=
  ⟨Quotient.lift₂ (fun a b => b.Restricts a) fun _ _ _ _ h g => propext
    ⟨fun t => g.2.trans (t.trans h.1), fun t => g.1.trans (t.trans h.2)⟩⟩

theorem ofRaw_le (A B : Raw K S) : ofRaw A ≤ ofRaw B ↔ B.Restricts A := Iff.rfl

instance : PartialOrder (Tensor K S) where
  le := (· ≤ ·)
  le_refl A := Quotient.inductionOn A (fun a => Raw.Restricts.refl a)
  le_trans A B C := Quotient.inductionOn₃ A B C fun _ _ _ h g => Raw.Restricts.trans g h
  le_antisymm A B := Quotient.inductionOn₂ A B fun _ _ h g => Quotient.sound ⟨g, h⟩

instance : Zero (Tensor K S) := ⟨ofRaw 0⟩
instance : One (Tensor K S) := ⟨ofRaw 1⟩

instance : Add (Tensor K S) :=
  ⟨Quotient.map₂ (· + ·) fun _ _ h _ _ g => ⟨h.1.add g.1, h.2.add g.2⟩⟩

instance : Mul (Tensor K S) :=
  ⟨Quotient.map₂ (· * ·) fun _ _ h _ _ g => ⟨h.1.mul g.1, h.2.mul g.2⟩⟩

theorem ofRaw_add (A B : Raw K S) : ofRaw (A + B) = ofRaw A + ofRaw B := rfl
theorem ofRaw_mul (A B : Raw K S) : ofRaw (A * B) = ofRaw A * ofRaw B := rfl

private theorem comm_add (A B : Tensor K S) : A + B = B + A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.comm_add a b)

private theorem comm_mul (A B : Tensor K S) : A * B = B * A :=
  Quotient.inductionOn₂ A B fun a b => ofRaw_eq (Raw.comm_mul a b)

private theorem distrib_left (A B C : Tensor K S) : A * (B + C) = A * B + A * C :=
  Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Raw.distrib_left a b c)

instance : CommSemiring (Tensor K S) where
  add := (· + ·)
  mul := (· * ·)
  zero := 0
  one := 1
  nsmul := nsmulRec
  add_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Raw.assoc_add a b c)
  add_comm := comm_add
  zero_add A := Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_add a)
  add_zero A := (comm_add A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_add a))
  mul_assoc A B C := Quotient.inductionOn₃ A B C fun a b c => ofRaw_eq (Raw.assoc_mul a b c)
  mul_comm := comm_mul
  one_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Raw.unit_mul a)
  mul_one A := (comm_mul A 1).trans (Quotient.inductionOn A fun a => ofRaw_eq (Raw.unit_mul a))
  zero_mul A := Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_mul a)
  mul_zero A := (comm_mul A 0).trans (Quotient.inductionOn A fun a => ofRaw_eq (Raw.nil_mul a))
  left_distrib := distrib_left
  right_distrib A B C := by rw [comm_mul, distrib_left, comm_mul C A, comm_mul C B]

theorem add_le_add_right (A B C : Tensor K S) : A ≤ B → A + C ≤ B + C :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Raw.Restricts.add h (.refl c)

theorem mul_le_mul_left (A B C : Tensor K S) : A ≤ B → C * A ≤ C * B :=
  Quotient.inductionOn₃ A B C fun _ _ c h => Raw.Restricts.mul (.refl c) h

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-!
# Finite coefficient tables

The product of local coordinate selectors is a weighted Kronecker delta.
It suffices to put the weight at one site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] [Nonempty S]

open Classical in
private def selector {X : S → Type} (x : ∀ s, X s) (a : K) (s : S) (y : X s) : K :=
  if y = x s then if s = Classical.arbitrary S then a else 1 else 0

open Classical in
private theorem prod_selector {X : S → Type} (x y : ∀ s, X s) (a : K) :
    (∏ s, selector x a s (y s)) = if y = x then a else 0 := by
  by_cases h : y = x
  · subst y
    simp [selector]
  · rw [if_neg h]
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

variable (X : S → Type) [∀ s, Fintype (X s)]

/-- Coordinate expansion of any finite array as a sum of pure tensors. -/
def ofTable (f : (∀ s, X s) → K) : Raw K S := by
  classical
  exact ⟨X, ∀ s, X s, fun i => selector i (f i)⟩

@[simp] theorem coeff_ofTable (f : (∀ s, X s) → K) (x : ∀ s, X s) :
    (ofTable X f).coeff x = f x := by
  classical
  change (∑ i : ∀ s, X s, ∏ s, selector i (f i) s (x s)) = _
  simp [prod_selector]

/-- Selecting a nonzero coefficient and scaling by its inverse recovers the unit. -/
theorem restricts_one (A : Raw K S) (h : ∃ x, A.coeff x ≠ 0) : A.Restricts 1 := by
  classical
  obtain ⟨x, hx⟩ := h
  refine (restricts_iff _ _).mpr ⟨fun s _ => selector x (A.coeff x)⁻¹ s, fun _ => ?_⟩
  change (∑ _ : Unit, ∏ _ : S, (1 : K)) = _
  simp [prod_selector, ite_mul, hx]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Rectangle.Border.WeightedModel -/
/-! # The three tensor legs of a weighted product -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Spectral

variable {F : Type} [Field F] {i j k : ℕ}

def tripleLeg {α : Fin 3 → Sort*} (a : α 0) (b : α 1) (c : α 2) : ∀ t, α t :=
  Fin.cases a (Fin.cases b (Fin.cases c fun t => Fin.elim0 t))

abbrev legs (i j k : ℕ) : Fin 3 → Type := ![Pos i j, Pos i k, Pos k j]

instance legFintype (i j k : ℕ) : ∀ s, Fintype (legs i j k s) :=
  tripleLeg (inferInstanceAs (Fintype (Pos i j))) (inferInstanceAs (Fintype (Pos i k)))
    (inferInstanceAs (Fintype (Pos k j)))

def ungroup (x : ∀ s, legs i j k s) : Coordinates i j k := (x 1, x 2, x 0)

def wtensor (T : Coordinates i j k → F) : Tensor F (Fin 3) :=
  Tensor.ofRaw (Raw.ofTable (legs i j k) (T ∘ ungroup))

def weightedTensor (w : Fin i → Fin j → Fin k → F) := wtensor (coefficients w)

end OAI.LinearAlgebra.MatrixExponent.Rectangle

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums.Model -/
/-!
# A sum of independently weighted products

The site order throughout is output, left input, right input.
The spectral tensor semiring uses direct sum and tensor product.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
open Spectral Filter

structure Shape where
  i : ℕ
  j : ℕ
  k : ℕ
  hi : 0 < i
  hj : 0 < j
  hk : 0 < k

abbrev Weights (F : Type) (v : Shape) := Fin v.i → Fin v.j → Fin v.k → F
abbrev Three (F : Type) [Field F] := Tensor F (Fin 3)

variable {F : Type} [Field F] {n : ℕ}

def rank (A : Three F) : ℕ := sInf {r : ℕ | A ≤ (r : Three F)}

def asymptotic (A : Three F) : ℝ :=
  limUnder atTop fun t : ℕ => (rank (A ^ t) : ℝ) ^ (t : ℝ)⁻¹

def blocks (v : Fin n → Shape) (w : ∀ t, Weights F (v t)) : Three F :=
  ∑ t, weightedTensor (w t)

def unweighted (F : Type) [Field F] (v : Fin n → Shape) : ∀ t, Weights F (v t) :=
  fun _ _ _ _ => 1

def entropy (p : Fin n → ℝ) := -(∑ i, p i * Real.log (p i))

def mean (v : Fin n → Shape) (p : Fin n → ℝ) (q : Shape → ℕ) :=
  ∑ i, p i * Real.log (q (v i))

def objective (L : ℝ → ℝ → ℝ → ℝ) (v : Fin n → Shape) (p : Fin n → ℝ) :=
  entropy p + L (mean v p Shape.i) (mean v p Shape.j) (mean v p Shape.k)

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Spectral.Rank -/
/-!
# Adding trivial sites and closing them with local covectors
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] (U : Type) [Fintype U]

/-- The new sites have one trivial coordinate. -/
def pad (A : Raw K S) : Raw K (S ⊕ U) where
  leg := Sum.elim A.leg fun _ => Unit
  fleg := Sum.rec (fun s => A.fleg s) (fun _ => inferInstanceAs (Fintype Unit))
  term := A.term
  factor i := Sum.rec (A.factor i) fun _ _ => 1

variable {U} [Nonempty S]

abbrev Covectors (A : Raw K (S ⊕ U)) := ∀ u, A.leg (.inr u) → K

/-- Scalar from closing the extra sites, evaluated separately on each term. -/
def scalar (A : Raw K (S ⊕ U)) (v : A.Covectors) (i : A.term) : K :=
  ∏ u, ∑ y, v u y * A.factor i (.inr u) y

open Classical in
def weight (a : K) (s : S) : K := if s = Classical.arbitrary S then a else 1

/-- Closing a term multiplies one of its remaining factors by the scalar. -/
def close (A : Raw K (S ⊕ U)) (v : A.Covectors) : Raw K S where
  leg s := A.leg (.inl s)
  term := A.term
  factor i s x := A.factor i (.inl s) x * weight (A.scalar v i) s

omit [Nonempty S] in
theorem pad_coeff (A : Raw K S) (x : ∀ s, (pad U A).leg s) :
    (pad U A).coeff x = A.coeff (fun s => x (.inl s)) := by
  simp only [coeff, Fintype.prod_sum_type]
  change (∑ i : A.term, (∏ s, A.factor i s (x (.inl s))) * ∏ _ : U, (1 : K)) = _
  simp

theorem close_action (A : Raw K (S ⊕ U)) (v : A.Covectors)
    (w : ∀ s, A.leg (.inl s) → K) :
    (∑ i : (A.close v).term, ∏ s, ∑ y, w s y * (A.close v).factor i s y) =
      ∑ i : A.term, (∏ s, ∑ y, w s y * A.factor i (.inl s) y) * A.scalar v i := by
  classical
  change (∑ i : A.term, ∏ s, ∑ y, w s y * (A.factor i (.inl s) y * weight (A.scalar v i) s)) = _
  simp only [← mul_assoc, ← Finset.sum_mul, Finset.prod_mul_distrib]
  simp [weight]

/-- A restriction to a padded tensor uses one covector per extra site. -/
theorem restricts_pad_iff (A : Raw K (S ⊕ U)) (B : Raw K S) :
    A.Restricts (pad U B) ↔ ∃ v : A.Covectors, (A.close v).Restricts B := by
  constructor
  · rintro ⟨L, h⟩
    let v : A.Covectors := fun u => L (.inr u) ()
    refine ⟨v, fun s => L (.inl s), fun x => ?_⟩
    let x' : ∀ s, (pad U B).leg s := Sum.rec x (fun _ => ())
    refine Eq.trans ?_ (close_action A v (fun s => L (.inl s) (x s))).symm
    have hx := h x'
    rw [pad_coeff] at hx
    simp only [Fintype.prod_sum_type] at hx
    exact hx
  · rintro ⟨v, L, h⟩
    refine ⟨Sum.rec L (fun u _ => v u), fun x => ?_⟩
    refine (pad_coeff B x).trans ((h _).trans ((close_action A v
      (fun s => L s (x (.inl s)))).trans ?_))
    simp only [Fintype.prod_sum_type]
    rfl

omit [Fintype S] [Nonempty S] in
theorem pad_scalar (A : Raw K S) (v : (pad U A).Covectors) (i : A.term) :
    (pad U A).scalar v i = ∏ u, v u () := by
  change U → Unit → K at v
  change (∏ u, ∑ y : Unit, v u y * 1) = _
  simp

theorem pad_restricts_iff (A B : Raw K S) :
    (pad U A).Restricts (pad U B) ↔ A.Restricts B := by
  classical
  rw [restricts_pad_iff]
  constructor
  · rintro ⟨v, h⟩
    suffices A.Restricts ((pad U A).close v) from this.trans h
    refine ⟨fun s x y => if y = x then weight (∏ u, v u ()) s else 0, fun x => ?_⟩
    change (∀ s, A.leg s) at x
    change (∑ i : A.term, ∏ s, A.factor i s (x s) * weight ((pad U A).scalar v i) s) = _
    simp [pad_scalar, mul_comm]
  · intro h
    let v : (pad U A).Covectors := fun _ _ => 1
    have he : ((pad U A).close v) ≈ A := by
      refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => ?_
      change A.term at i
      change A.factor i s x * weight ((pad U A).scalar v i) s = A.factor i s x
      simp [pad_scalar, weight, v]
    exact ⟨v, he.1.trans h⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# Adjoining unit legs

Padding preserves zero, one and products up to mutual restriction.
For sums, one can erase the summand label at every new site.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] (U : Type) [Fintype U]

theorem pad_zero : pad U (0 : Raw K S) ≈ 0 := by
  constructor <;>
    exact ⟨fun _ _ _ => 0, fun _ => Finset.sum_congr rfl fun i _ => Empty.elim i⟩

theorem pad_one : pad U (1 : Raw K S) ≈ 1 := by
  let e (s : S ⊕ U) : (pad U (1 : Raw K S)).leg s ≃ Unit :=
    match s with
    | .inl _ => Equiv.refl Unit
    | .inr _ => Equiv.refl Unit
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x <;> rfl

theorem pad_mul (A B : Raw K S) : pad U (A * B) ≈ pad U A * pad U B := by
  let e (s : S ⊕ U) : (pad U (A * B)).leg s ≃ (pad U A * pad U B).leg s :=
    match s with
    | .inl s => Equiv.refl (A.leg s × B.leg s)
    | .inr _ => (Equiv.punitProd Unit).symm
  refine relabel (Equiv.refl _) e ?_
  rintro i (s | u) x
  · rfl
  · exact (one_mul (1 : K)).symm

theorem pad_add (A B : Raw K S) : (pad U A + pad U B).Restricts (pad U (A + B)) := by
  classical
  let L (s : S ⊕ U) : (pad U (A + B)).leg s → (pad U A + pad U B).leg s → K :=
    match s with
    | .inl s => fun (x y : A.leg s ⊕ B.leg s) => if y = x then 1 else 0
    | .inr _ => fun _ _ => 1
  refine ⟨L, fun x => Finset.sum_congr rfl fun i _ => Finset.prod_congr rfl fun s _ => ?_⟩
  change A.term ⊕ B.term at i
  cases s with
  | inl s =>
    have key (z : A.leg s ⊕ B.leg s) (f : A.leg s ⊕ B.leg s → K) :
        f z = ∑ y, (if y = z then (1 : K) else 0) * f y := by simp [ite_mul]
    exact key (x (.inl s)) ((A + B).factor i s)
  | inr u =>
    change 1 = ∑ y : Unit ⊕ Unit, 1 * (pad U A + pad U B).factor i (.inr u) y
    rw [Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, one_mul]
    cases i
    · exact (add_zero (1 : K)).symm
    · exact (zero_add (1 : K)).symm

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# Arrays and diagonal tensors
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable (K S : Type) [Field K] [Fintype S]

/-- One copy of the scalar unit for each possible value of a common label. -/
def diag (X : Type) [Fintype X] [DecidableEq X] : Raw K S :=
  ⟨fun _ => X, X, fun i _ x => if x = i then 1 else 0⟩

variable {K S}

theorem Restricts.zero (A : Raw K S) [Nonempty S] : A.Restricts 0 :=
  ⟨fun _ x _ => Empty.elim x, fun x => Empty.elim (x (Classical.arbitrary S))⟩

theorem zero_restricts_iff (A : Raw K S) :
    (0 : Raw K S).Restricts A ↔ ∀ x, A.coeff x = 0 := by
  constructor
  · rintro ⟨L, h⟩ x
    rw [h]
    exact Finset.sum_eq_zero (fun i _ => Empty.elim i)
  · intro h
    refine ⟨fun _ _ _ => 0, fun x => ?_⟩
    rw [h]
    exact (Finset.sum_eq_zero (fun i _ => Empty.elim i)).symm

theorem diag_equiv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) : diag K S X ≈ diag K S Y := by
  refine relabel e (fun _ => e) fun i _ x => ?_
  change X at x i
  change (if x = i then (1 : K) else 0) = if e x = e i then 1 else 0
  simp only [e.apply_eq_iff_eq]

theorem diag_sum (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    diag K S (X ⊕ Y) ≈ diag K S X + diag K S Y := by
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  intro i s x
  change X ⊕ Y at x i
  change (if x = i then (1 : K) else 0) = _
  rcases i with i | i <;> rcases x with x | x <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte] <;> rfl

theorem term_bound (A : Raw K S) [DecidableEq A.term] :
    (diag K S A.term).Restricts A := by
  refine ⟨fun s x i => A.factor i s x, fun x => ?_⟩
  change A.coeff x = ∑ i : A.term, ∏ s, ∑ j : A.term,
    A.factor j s (x s) * if j = i then 1 else 0
  simp [coeff, mul_ite]

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# A diagonal restriction cannot increase the number of labels

Assign one label to a single site and a second label to all remaining
sites. This slice of the target diagonal is the identity matrix. The
restriction factors the slice through the source label space.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S : Type} [Field K] [Fintype S] [Nontrivial S]

theorem diag_restricts_le {m n : ℕ}
    (h : (diag K S (Fin n)).Restricts (diag K S (Fin m))) : m ≤ n := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne S
  obtain ⟨L, hL⟩ := h
  change S → Fin m → Fin n → K at L
  change ∀ x : S → Fin m, (∑ i : Fin m, ∏ s, if x s = i then (1 : K) else 0) =
    ∑ i : Fin n, ∏ s, ∑ y : Fin n, L s (x s) y * if y = i then 1 else 0 at hL
  simp [mul_ite] at hL
  let A : Matrix (Fin m) (Fin n) K := L u
  let B : Matrix (Fin n) (Fin m) K := fun k j => ∏ s ∈ Finset.univ.erase u, L s j k
  have hAB : A * B = 1 := by
    ext i j
    let x : S → Fin m := fun s => if s = u then i else j
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = ∑ k : Fin n, ∏ s, L s (x s) k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
        simp only [A, B, x, ↓reduceIte]
        congr 1
        apply Finset.prod_congr rfl
        intro s hs
        rw [if_neg (Finset.ne_of_mem_erase hs)]
      _ = ∑ k : Fin m, ∏ s, if x s = k then (1 : K) else 0 := (hL x).symm
      _ = _ := by
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · simp [x, hij]
          · rw [if_neg hij]
            exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [x, huv.symm, Ne.symm hij])
        · intro k _ hk
          exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [x, Ne.symm hk])
        · simp
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  simpa [hAB] using hr

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

section
/-!
# Closing sums and products

On a direct sum the covector is restricted to each summand. In a
product with a padded tensor only the other tensor is contracted.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Raw

variable {K S U : Type} [Field K] [Fintype S] [Fintype U] [Nonempty S]

theorem close_add (A B : Raw K (S ⊕ U)) (v : (A + B).Covectors) :
    (A + B).close v ≈ A.close (fun u x => v u (.inl x)) + B.close (fun u x => v u (.inr x)) := by
  have hl (i : A.term) :
      (A + B).scalar v (.inl i) = A.scalar (fun u x => v u (.inl x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (A.factor i (.inr u)) (fun _ => 0) y) = _
    simp [Fintype.sum_sum_type]
  have hr (i : B.term) :
      (A + B).scalar v (.inr i) = B.scalar (fun u x => v u (.inr x)) i := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ y : A.leg (.inr u) ⊕ B.leg (.inr u),
      v u y * Sum.elim (fun _ => 0) (B.factor i (.inr u)) y) = _
    simp [Fintype.sum_sum_type]
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro (i | i) s (x | x)
  · exact congrArg (fun a => A.factor i (.inl s) x * weight a s) (hl i)
  · exact zero_mul _
  · exact zero_mul _
  · exact congrArg (fun a => B.factor i (.inl s) x * weight a s) (hr i)

theorem close_mul (A : Raw K S) (B : Raw K (S ⊕ U)) (v : (pad U A * B).Covectors) :
    (pad U A * B).close v ≈ A * B.close (fun u x => v u ((), x)) := by
  refine relabel (Equiv.refl _) (fun _ => Equiv.refl _) ?_
  rintro ⟨i, j⟩ s ⟨x, y⟩
  have h : (pad U A * B).scalar v (i, j) = B.scalar (fun u z => v u ((), z)) j := by
    apply Finset.prod_congr rfl
    intro u _
    change (∑ z : Unit × B.leg (.inr u), v u z * (1 * B.factor j (.inr u) z.2)) = _
    simp [Fintype.sum_prod_type]
    rfl
  change A.factor i s x * B.factor j (.inl s) y * weight ((pad U A * B).scalar v (i, j)) s = _
  rw [h, mul_assoc]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Spectral.Raw
end

/-!
# Natural units and rank bounds

A decomposition with `n` terms is a restriction from the `n`-fold diagonal.
Reflection of the natural order requires at least two sites.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S]

theorem diag_fin (n : ℕ) : ofRaw (Raw.diag K S (Fin n)) = n := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    exact ofRaw_eq (Raw.relabel (Equiv.equivOfIsEmpty (Fin 0) Empty)
      (fun _ => Equiv.equivOfIsEmpty (Fin 0) Empty) (fun i => Fin.elim0 i))
  | succ n ih =>
    have h : ofRaw (Raw.diag K S (Fin 1)) = (1 : Tensor K S) := by
      apply ofRaw_eq
      refine Raw.relabel (Equiv.ofUnique (Fin 1) Unit)
        (fun _ => Equiv.ofUnique (Fin 1) Unit) fun i s x => ?_
      change Fin 1 at x i
      change (if x = i then (1 : K) else 0) = 1
      rw [if_pos (Subsingleton.elim _ _)]
    rw [ofRaw_eq (Raw.diag_equiv finSumFinEquiv.symm), ofRaw_eq (Raw.diag_sum _ _),
      ofRaw_add, ih, h, Nat.cast_succ]

theorem diag_eq_natCast (X : Type) [Fintype X] [DecidableEq X] :
    ofRaw (Raw.diag K S X) = Fintype.card X := by
  rw [ofRaw_eq (Raw.diag_equiv (Fintype.equivFin X)), diag_fin]

theorem le_term_count (A : Raw K S) : ofRaw A ≤ Fintype.card A.term := by
  classical
  rw [← diag_eq_natCast, ofRaw_le]
  exact Raw.term_bound A

theorem exists_bound (A : Tensor K S) : ∃ n : ℕ, A ≤ n :=
  Quotient.inductionOn A fun a => ⟨_, le_term_count a⟩

variable [Nonempty S]

theorem zero_le (A : Tensor K S) : 0 ≤ A :=
  Quotient.inductionOn A fun a => Raw.Restricts.zero a

theorem ofRaw_eq_zero (A : Raw K S) : ofRaw A = 0 ↔ ∀ x, A.coeff x = 0 := by
  rw [← Raw.zero_restricts_iff, ← ofRaw_le]
  exact ⟨le_of_eq, fun h => le_antisymm h (zero_le _)⟩

theorem one_le (A : Tensor K S) : A ≠ 0 → 1 ≤ A := by
  refine Quotient.inductionOn A fun a ha => Raw.restricts_one a ?_
  exact not_forall.mp (fun h => ha ((ofRaw_eq_zero _).mpr h))

instance : Nontrivial (Tensor K S) := by
  refine ⟨1, 0, fun h => ?_⟩
  have he := (ofRaw_eq_zero (1 : Raw K S)).mp h (fun _ => ())
  change (∑ _ : Unit, ∏ _ : S, (1 : K)) = 0 at he
  simp at he

theorem natCast_le {m n : ℕ} (h : m ≤ n) : (m : Tensor K S) ≤ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [Nat.cast_add, add_comm] using
    add_le_add_right 0 (d : Tensor K S) m (zero_le _)

theorem natCast_le_iff [Nontrivial S] (m n : ℕ) : (m : Tensor K S) ≤ n ↔ m ≤ n := by
  refine ⟨?_, natCast_le⟩
  rw [← diag_fin, ← diag_fin, ofRaw_le]
  exact Raw.diag_restricts_le

/-- The coordinate expansion bounds rank by the product of the leg dimensions. -/
theorem le_dimension (A : Raw K S) : ofRaw A ≤ (∏ s, Fintype.card (A.leg s) : ℕ) := by
  classical
  let B := Raw.ofTable A.leg A.coeff
  have he : A ≈ B := Raw.equiv_coeff (fun _ => Equiv.refl _) fun x =>
    (Raw.coeff_ofTable _ _ x).symm
  rw [ofRaw_eq he, ← Fintype.card_pi]
  exact le_term_count B

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Orders after adjoining trivial tensor legs
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable {K S : Type} [Field K] [Fintype S] [Nonempty S] (U : Type) [Fintype U]

def pad : Tensor K S → Tensor K (S ⊕ U) :=
  Quotient.map (Raw.pad U) fun _ _ h =>
    ⟨(Raw.pad_restricts_iff _ _).mpr h.1, (Raw.pad_restricts_iff _ _).mpr h.2⟩

theorem pad_ofRaw (A : Raw K S) : pad U (ofRaw A) = ofRaw (Raw.pad U A) := rfl

theorem pad_le_ofRaw_iff {U : Type} [Fintype U] (s : Tensor K S) (A : Raw K (S ⊕ U)) :
    pad U s ≤ ofRaw A ↔ ∃ v : A.Covectors, s ≤ ofRaw (A.close v) :=
  Quotient.inductionOn s fun a => Raw.restricts_pad_iff A a

theorem pad_close_le (A : Raw K (S ⊕ U)) (v : A.Covectors) :
    pad U (ofRaw (A.close v)) ≤ ofRaw A :=
  (pad_le_ofRaw_iff _ A).mpr ⟨v, le_rfl⟩

theorem padding : Prices.Padding (pad (K := K) (S := S) U) where
  zero := ofRaw_eq (Raw.pad_zero U)
  one := ofRaw_eq (Raw.pad_one U)
  le_iff s t := Quotient.inductionOn₂ s t fun a b => Raw.pad_restricts_iff b a
  mul s t := Quotient.inductionOn₂ s t fun a b => ofRaw_eq (Raw.pad_mul U a b)
  add_le s t := Quotient.inductionOn₂ s t fun a b => Raw.pad_add U a b
  split {s x y} := by
    refine Quotient.inductionOn₂ x y fun A B h => ?_
    obtain ⟨v, hv⟩ := (pad_le_ofRaw_iff s (A + B)).mp h
    rw [ofRaw_eq (Raw.close_add _ _ v), ofRaw_add] at hv
    exact ⟨_, _, pad_close_le U A _, pad_close_le U B _, hv⟩
  factor {s a x} := by
    refine Quotient.inductionOn₂ a x fun A B h => ?_
    obtain ⟨v, hv⟩ := (pad_le_ofRaw_iff s (Raw.pad U A * B)).mp h
    rw [ofRaw_eq (Raw.close_mul _ _ v), ofRaw_mul] at hv
    exact ⟨_, pad_close_le U B _, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Spectral.Wire -/
/-!
# Shared labels and wires

A shared label gives each site in a set the same index. The other sites
have one active coordinate, fixed to zero. Wires are the two-site case.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral
variable (K : Type) [Field K] {S : Type} [Fintype S] [DecidableEq S]

namespace Raw

def port {n : ℕ} (U : Finset S) (s : S) (i : Fin n) : Fin n :=
  if s ∈ U then i else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

def shared (U : Finset S) (n : ℕ) : Raw K S :=
  ⟨fun _ => Fin n, Fin n, fun i s x => if x = port U s i then 1 else 0⟩

abbrev wire (a b : S) (n : ℕ) : Raw K S := shared K {a, b} n

end Raw

namespace Tensor

def shared (U : Finset S) (n : ℕ) : Tensor K S := ofRaw (Raw.shared K U n)

abbrev wire (a b : S) (n : ℕ) : Tensor K S := shared K {a, b} n

theorem shared_all (n : ℕ) : shared K (Finset.univ : Finset S) n = n := by
  rw [← diag_fin]
  apply ofRaw_eq
  exact Raw.relabel (Equiv.refl _) (fun _ => Equiv.refl _) fun i s x => by
    change Fin n at x i
    change (if x = Raw.port Finset.univ s i then (1 : K) else 0) = if x = i then 1 else 0
    simp [Raw.port]

theorem shared_one (U : Finset S) : shared K U 1 = 1 := by
  apply ofRaw_eq
  refine Raw.relabel (Equiv.ofUnique (Fin 1) Unit)
    (fun _ => Equiv.ofUnique (Fin 1) Unit) fun i s x => ?_
  change Fin 1 at i x
  change (if x = Raw.port U s i then (1 : K) else 0) = 1
  rw [if_pos (Subsingleton.elim _ _)]

theorem shared_mul (U : Finset S) (n m : ℕ) :
    shared K U (n * m) = shared K U n * shared K U m := by
  symm
  apply ofRaw_eq
  refine Raw.relabel finProdFinEquiv (fun _ => finProdFinEquiv) fun i s x => ?_
  change Fin n × Fin m at i x
  have he : Raw.port U s (finProdFinEquiv i) =
      finProdFinEquiv (Raw.port U s i.1, Raw.port U s i.2) := by
    unfold Raw.port
    split
    · rfl
    · exact Fin.ext (by simp [finProdFinEquiv])
  change (if x.1 = Raw.port U s i.1 then (1 : K) else 0) *
      (if x.2 = Raw.port U s i.2 then 1 else 0) =
      if finProdFinEquiv x = Raw.port U s (finProdFinEquiv i) then 1 else 0
  simp only [he, Equiv.apply_eq_iff_eq, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]

theorem shared_mono (U : Finset S) (hU : U.Nonempty) {n m : ℕ} (h : n ≤ m) :
    shared K U n ≤ shared K U m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨s, hs⟩ := hU
  apply Raw.Restricts.pullback (fun _ (x : Fin n) => Fin.castAdd d x)
  intro x
  change S → Fin n at x
  change (∑ i : Fin n, ∏ t, if x t = Raw.port U t i then (1 : K) else 0) =
    ∑ i : Fin (n + d), ∏ t, if Fin.castAdd d (x t) = Raw.port U t i then 1 else 0
  rw [Fin.sum_univ_add, Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin d))), add_zero]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro t _
    simp only [Raw.port, Fin.ext_iff]
    split <;> rfl
  · intro i _
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Raw.port, hs, ↓reduceIte, Fin.ext_iff]
    exact if_neg (by simp; omega)

theorem wire_comm (a b : S) (n : ℕ) : wire K a b n = wire K b a n := by
  unfold wire
  rw [Finset.pair_comm]

theorem wire_mono (a b : S) : Monotone (wire K a b) :=
  fun _ _ h => shared_mono K _ (by simp) h

theorem one_le_wire (a b : S) {n : ℕ} (hn : 0 < n) : 1 ≤ wire K a b n := by
  rw [← shared_one K {a, b}]
  exact wire_mono K a b hn

end Tensor
end OAI.LinearAlgebra.MatrixExponent.Spectral

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Spectral.Rule -/
/-! # Local table expansions of simultaneous wire demands -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral
open Classical

/-- Each demand leg has a named bit. A summand may introduce independent
supply bits. Each local table reads only the incident bits. -/
def Packet (K : Type) [Field K] {S E I : Type} {J : I → Type}
    [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]
    (D : E → S × S) (W : (i : I) → J i → S × S) : Prop :=
  ∃ f : (i : I) → S → (E → Bool) → (E → Bool) → (J i → Bool) → K,
    (∀ i v x y u x' y' u',
      (∀ e, (D e).1 = v → x e = x' e) →
      (∀ e, (D e).2 = v → y e = y' e) →
      (∀ e, (W i e).1 = v ∨ (W i e).2 = v → u e = u' e) →
      f i v x y u = f i v x' y' u') ∧
    ∀ x y, (if x = y then (1 : K) else 0) = ∑ i, ∑ u, ∏ v, f i v x y u

end OAI.LinearAlgebra.MatrixExponent.Spectral
end

/-!
# Keeping the local factors of a wire identity

An existence proof can be used to choose a single basic gadget.
Composing gadgets needs the actual factors, since the label of a
derived table can only depend on its own local history.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
open Classical

variable {S E I : Type} {J : I → Type} [Fintype S] [Fintype E] [Fintype I] [∀ i, Fintype (J i)]

structure Rule (K : Type) [Field K] (D : E → S × S) (W : (i : I) → J i → S × S) where
  entry : (i : I) → S → (E → Bool) → (E → Bool) → (J i → Bool) → K
  local' : ∀ i v x y u x' y' u',
    (∀ e, (D e).1 = v → x e = x' e) →
    (∀ e, (D e).2 = v → y e = y' e) →
    (∀ e, (W i e).1 = v ∨ (W i e).2 = v → u e = u' e) →
    entry i v x y u = entry i v x' y' u'
  eval : ∀ x y, (if x = y then (1 : K) else 0) = ∑ i, ∑ u, ∏ v, entry i v x y u

variable {K : Type} [Field K] {D : E → S × S} {W : (i : I) → J i → S × S}

def rule (p : Packet K D W) : Rule K D W := ⟨p.choose, p.choose_spec.1, p.choose_spec.2⟩

theorem Rule.packet (p : Rule K D W) : Packet K D W := ⟨p.entry, p.local', p.eval⟩

/-- Change endpoint notation without transporting the factor array. -/
def Rule.congr {W' : (i : I) → J i → S × S} {D' : E → S × S}
    (p : Rule K D W) (hd : D = D') (hw : W = W') : Rule K D' W' :=
  ⟨p.entry, by rw [← hd, ← hw]; exact p.local', p.eval⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet
end


