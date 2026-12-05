-- Prove2me | Definitions.hex_a2.hex_db.Def_WeilConjectures_CurveTrace_PerfectFiniteModelAlgebra
-- name    : WeilConjectures_CurveTrace_PerfectFiniteModelAlgebra
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:38.420345+00:00
-- url     : https://prove2.me/theorems/a2db2456-3a1b-5e42-8941-1712ec2a97a7
-- title:
--   Split homotopy equivalences preserve finiteness
-- statement:
--   For a homotopy equivalence $e:L\to K$ with $e^{-1}\circ e=\mathrm{id}_L$: each $e^i$ is injective, finite and zero terms of $K$ give finite and zero terms of $L$, and finite cohomology transfers along any homotopy equivalence.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_fb.hex_1a.Def_WeilConjectures_CurveTrace_PerfectCancellationAlgebra
import Definitions.hex_a2.hex_30.Def_WeilConjectures_CurveTrace_PerfectFiniteCycles
import Definitions.hex_fc.hex_1a.Def_WeilConjectures_CurveTrace_PerfectSingleCancellation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Split homotopy equivalences preserve finiteness -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {A : Type} [Ring A]
  {K L : CochainComplex (ModuleCat.{1} A) ℤ} (e : HomotopyEquiv L K)
  (he : e.hom ≫ e.inv = 𝟙 L)

include he in
theorem split_term_injective (i : ℤ) : Function.Injective (e.hom.f i) := by
  intro x y hxy
  have h := congrArg (e.inv.f i) hxy
  have hri : e.hom.f i ≫ e.inv.f i = 𝟙 (L.X i) := congrArg (fun f : L ⟶ L => f.f i) he
  simpa only [← ModuleCat.comp_apply, hri, ModuleCat.id_apply] using h

include e he in
theorem finite_split_term (i : ℤ) [Finite (K.X i)] : Finite (L.X i) :=
  Finite.of_injective (e.hom.f i) (split_term_injective e he i)

include e he in
theorem zero_split_term (i : ℤ) (hz : IsZero (K.X i)) : IsZero (L.X i) := by
  rw [IsZero.iff_id_eq_zero]
  have hri : e.hom.f i ≫ e.inv.f i = 𝟙 (L.X i) := congrArg (fun f : L ⟶ L => f.f i) he
  rw [← hri, hz.eq_of_tgt (e.hom.f i) 0, zero_comp]

include e in
theorem finite_homotopy_cohomology (i : ℤ) [Finite (K.homology i)] : Finite (L.homology i) :=
  Finite.of_equiv (K.homology i) (e.toHomologyIso i).symm.toLinearEquiv.toEquiv

variable (n : ℕ) [NeZero n] (G : Type) [Group G] [Finite G]
  (K₀ : CochainComplex (ModuleCat.{1} (MonoidAlgebra (ZMod n) G)) ℤ)

end WeilConjectures.CurveTrace


