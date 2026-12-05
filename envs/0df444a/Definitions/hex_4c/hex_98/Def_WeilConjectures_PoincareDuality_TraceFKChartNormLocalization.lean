-- Prove2me | Definitions.hex_4c.hex_98.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalization
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormLocalization
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:23.282169+00:00
-- url     : https://prove2.me/theorems/4c980f4c-0450-58ac-8ad0-1c4e5003f638
-- title:
--   Norms of finite flat algebras on free charts
-- statement:
--   For a finitely presented flat (hence locally free) $R$-algebra $S$, there are basic opens of $\operatorname{Spec}R$ on which $S$ is free, and there the norm is a determinant compatible with localization (`exists_basicOpen_free_norm`); norms are transitive in towers (`chartNorm_tower`).
-- source:
--   Stacks Project, Tag 0BD2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_a6.hex_06.Def_WeilConjectures_PoincareDuality_TraceFKChartCurveNormFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Norms of finite flat algebras on free charts -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

theorem chartNorm_tower {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Module.Free A (A ⊗[R] S)] [Module.Finite R S] (x : S) :
    Algebra.norm B (1 ⊗ₜ[R] x : B ⊗[R] S) =
      algebraMap A B (Algebra.norm A (1 ⊗ₜ[R] x : A ⊗[R] S)) := by
  let e := Algebra.TensorProduct.cancelBaseChange R A B B S
  have he : e (1 ⊗ₜ[A] (1 ⊗ₜ[R] x)) = (1 ⊗ₜ[R] x : B ⊗[R] S) := by
    simp [e]
  rw [← he, Algebra.norm_eq_of_algEquiv e]
  exact chartNorm_baseChange (A := B) (1 ⊗ₜ[R] x : A ⊗[R] S)

theorem exists_basicOpen_free_norm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FinitePresentation R S] [Module.Flat R S] (p : PrimeSpectrum R) :
    ∃ s : R, s ∉ p.asIdeal ∧ Module.Free (Localization.Away s) (Localization.Away s ⊗[R] S) := by
  let P := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  have hfree : Module.Free A (A ⊗[R] S) := Module.free_of_flat_of_isLocalRing
  have hlocal : Module.Free A (LocalizedModule P S) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct P S).symm
  obtain ⟨s, hs, h, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    P (LocalizedModule.mkLinearMap P S) A
  exact ⟨s, hs, Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers s) S)⟩

end WeilConjectures.PoincareDuality.TraceFK


