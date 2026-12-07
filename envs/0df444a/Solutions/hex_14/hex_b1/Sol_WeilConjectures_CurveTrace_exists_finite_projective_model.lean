-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_finite_projective_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:59:19.886915+00:00
-- url     : https://prove2.me/submissions/30002a3b-021e-4990-b0f3-ec6de2d55565

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Shrink
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Order.Minimal
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_db.Def_WeilConjectures_CurveTrace_PerfectFiniteModelAlgebra
import Theorems.hex_5b.hex_02.Thm_WeilConjectures_CurveTrace_exists_finite_term_replacement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.exists_finite_projective_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {A : Type}
  [Ring A]

variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K₀ : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)

/-- Bounded injective complexes with finite cohomology over $\mathbb Z/n[G]$ are perfect -/
theorem _root_.solution
    (hinj : ∀ i, Injective (K₀.X i))
    (hzero : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (K₀.X i))
    (hfinite : ∀ i : ℤ, Finite (K₀.homology i)) :
    ∃ (P : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)
      (_ : HomotopyEquiv P K₀),
        (∀ i, Finite (P.X i)) ∧
          (∀ i, Module.Projective (MonoidAlgebra (ZMod n) G) (P.X i)) ∧
            (∀ i : ℤ, i < 0 ∨ 2 < i → IsZero (P.X i)) := by
  let : Subsingleton (K₀.X (-1)) := ModuleCat.subsingleton_of_isZero (hzero (-1) (by omega))
  let : Finite (K₀.X (0 - 1)) := by simpa using (inferInstance : Finite (K₀.X (-1)))
  let (i : ℤ) : Finite (K₀.homology i) := hfinite i
  obtain ⟨K₁, e₁, hs₁, hf₁, hi₁, _⟩ := exists_finite_term_replacement n G K₀ 0 hinj
    (finite_complex_cycles K₀ 0)
  let : Finite (K₁.X 0) := hf₁
  let : Finite (K₁.X (1 - 1)) := by simpa using hf₁
  let (i : ℤ) : Finite (K₁.homology i) := finite_homotopy_cohomology e₁ i
  obtain ⟨K₂, e₂, hs₂, hf₂, hi₂, _⟩ := exists_finite_term_replacement n G K₁ 1 hi₁
    (finite_complex_cycles K₁ 1)
  let : Finite (K₂.X 0) := finite_split_term e₂ hs₂ 0
  let : Finite (K₂.X 1) := hf₂
  let : Finite (K₂.X (2 - 1)) := by simpa using hf₂
  let (i : ℤ) : Finite (K₂.homology i) := finite_homotopy_cohomology e₂ i
  obtain ⟨P, e₃, hs₃, hf₃, hi₃, _⟩ := exists_finite_term_replacement n G K₂ 2 hi₂
    (finite_complex_cycles K₂ 2)
  let : Finite (P.X 0) := finite_split_term e₃ hs₃ 0
  let : Finite (P.X 1) := finite_split_term e₃ hs₃ 1
  let : Finite (P.X 2) := hf₃
  have hz (i : ℤ) (hi : i < 0 ∨ 2 < i) : IsZero (P.X i) :=
    zero_split_term e₃ hs₃ i (zero_split_term e₂ hs₂ i (zero_split_term e₁ hs₁ i (hzero i hi)))
  have hf (i : ℤ) : Finite (P.X i) := by
    by_cases h₀ : i = 0
    · subst i; infer_instance
    by_cases h₁ : i = 1
    · subst i; infer_instance
    by_cases h₂ : i = 2
    · subst i; infer_instance
    let : Subsingleton (P.X i) := ModuleCat.subsingleton_of_isZero (hz i (by omega))
    infer_instance
  refine ⟨P, e₃.trans (e₂.trans e₁), hf, ?_, hz⟩
  intro i
  let : Finite (P.X i) := hf i
  let : Injective (P.X i) := hi₃ i
  let : Module.Injective (MonoidAlgebra (ZMod n) G) (P.X i) :=
    Module.injective_module_of_injective_object _ _
  exact GroupAlgebra.finite_projective_of_injective_large n G (P.X i)

end WeilConjectures.CurveTrace
end

end
