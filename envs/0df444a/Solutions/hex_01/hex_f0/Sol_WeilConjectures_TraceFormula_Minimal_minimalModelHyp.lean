-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Minimal.minimalModelHyp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T16:23:41.855395+00:00
-- url     : https://prove2.me/submissions/bd786061-da1f-4d74-9332-a89997d96ee0

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_e0.hex_f3.Def_WeilConjectures_TraceFormula_GaussianEliminationComplex
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Minimal.minimalModelHyp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.TraceFormula

universe u

namespace Elim

variable {R : Type u} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r) {i : ℕ}
  (a : Fin (r (i + 1))) (b : Fin (r i)) (v : R)

variable {a b}

lemma card_Ix_self : Fintype.card (Ix a b i) < r i := by
  have := Fintype.card_subtype_lt (p := keep a b i) (x := b) (by simp [keep_self])
  simpa using this

lemma card_Ix_le (j : ℕ) : Fintype.card (Ix a b j) ≤ r j := by
  have := Fintype.card_subtype_le (keep a b j)
  simpa using this

variable (a b)

variable {C a b v}

variable (hv : v * C.d i a b = 1)
include hv

end Elim

end WeilConjectures.TraceFormula.Minimal
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.TraceFormula

variable {ℓ : ℕ} [Fact ℓ.Prime]

lemma exists_isUnit_of_not_isMinimal {ν : ℕ} {r : ℕ → ℕ} {C : MatCx (ZMod (ℓ ^ (ν + 1))) r}
    (h : ¬ IsMinimal C) : ∃ i, ∃ a : Fin (r (i + 1)), ∃ b : Fin (r i), IsUnit (C.d i a b) := by
  unfold IsMinimal at h
  simp only [not_forall] at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨a, b, hab⟩ : ∃ a b, (C.d i).map (resZ ν) a b ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact hi (Matrix.ext hc)
  exact ⟨i, a, b, isUnit_of_resZ_ne_zero hab⟩

/-- Every bounded matrix complex over Z/ℓ^(ν+1) has a minimal model -/
theorem _root_.solution : MinimalModelHyp ℓ := by
  intro ν N
  suffices H : ∀ (n : ℕ) (r : ℕ → ℕ) (C : MatCx (ZMod (ℓ ^ (ν + 1))) r),
      (∀ i, N < i → r i = 0) → ∑ i ∈ Finset.range (N + 1), r i = n → Nonempty (MinModel C N) from
    fun r C hr ↦ H _ r C hr rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r C hr hn
  by_cases hC : IsMinimal C
  · exact ⟨MinModel.self hr hC⟩
  obtain ⟨i, a, b, hu⟩ := exists_isUnit_of_not_isMinimal hC
  have hv : (hu.unit⁻¹ : (ZMod (ℓ ^ (ν + 1)))ˣ).val * C.d i a b = 1 := hu.val_inv_mul
  have hiN : i < N + 1 := by
    by_contra hh
    have h1 := hr (i + 1) (by omega)
    have h2 := a.isLt
    omega
  have hr' : ∀ j, N < j → Fintype.card (Elim.Ix a b j) = 0 := fun j hj ↦
    Nat.eq_zero_of_le_zero ((Elim.card_Ix_le (a := a) (b := b) j).trans (hr j hj).le)
  have hlt : ∑ j ∈ Finset.range (N + 1), Fintype.card (Elim.Ix a b j) < n := by
    rw [← hn]
    exact Finset.sum_lt_sum (fun j _ ↦ Elim.card_Ix_le (a := a) (b := b) j)
      ⟨i, Finset.mem_range.mpr hiN, Elim.card_Ix_self⟩
  obtain ⟨MM⟩ := ih _ hlt _ (Elim.elimCx C a b _ hv) hr' rfl
  exact ⟨⟨MM.r', MM.r'_eq_zero, MM.M, MM.min, MM.H.trans (Elim.elimHEquiv C a b _ hv)⟩⟩

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

end Weil

end WeilConjectures.TraceFormula.Minimal
end

end
