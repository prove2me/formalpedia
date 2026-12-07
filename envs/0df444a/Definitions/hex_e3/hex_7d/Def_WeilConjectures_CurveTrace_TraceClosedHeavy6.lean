-- Prove2me | Definitions.hex_e3.hex_7d.Def_WeilConjectures_CurveTrace_TraceClosedHeavy6
-- name    : WeilConjectures_CurveTrace_TraceClosedHeavy6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T06:40:10.949194+00:00
-- url     : https://prove2.me/theorems/e37da745-1f6b-5abd-b560-43efceefaf06
-- title:
--   The closed comparisons with base change are isomorphisms
-- statement:
--   For $i_Z$ finite, `closedShriekPhiAb` and `closedShriekPhiΛ` are isomorphisms, and so is the comparison for the closed part of the trace formula (`closedShriekPhiAb_isIso`, `closedShriekPhiΛ_isIso`, `closedShriekΦΛc_isIso`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 55.3 (tag 0959): finite pushforward commutes with arbitrary base change, p. 84. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_58.hex_39.Def_WeilConjectures_CurveTrace_TraceClosedHeavy5
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed comparisons with base change are isomorphisms -/

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

theorem closedShriekPhiAb_isIso [IsFinite iZ] (G : SmallEtaleAbelianSheaf Z) :
    IsIso (closedShriekPhiAb ι ib ip ιZ S1 iZ π πZ H G) := by
  have := closedShriekPsi_isIso ι ib ip ιZ S1 ((smallEtalePullback πZ).obj G)
  unfold closedShriekPhiAb
  infer_instance

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

theorem closedShriekPhiΛ_isIso [IsFinite iZ] (N : Sheaves Z n) :
    IsIso (closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N) := by
  have := closedShriekPhiAb_isIso ι ib ip ιZ S1 iZ π πZ H ((forgetFunctor Z n).obj N)
  have : IsIso ((forgetFunctor Xb n).map (closedShriekPhiΛ n ι ib ip ιZ S1 iZ π πZ H N)) := by
    rw [closedShriekPhiΛ_forget]
    infer_instance
  exact isIso_of_reflects_iso _ (forgetFunctor Xb n)

variable (σ : Xb ⟶ Xb) [IsIso σ] (σZ : Zb ⟶ Zb) [IsIso σZ] (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh) (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F) (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

theorem closedShriekΦΛc_isIso (N : Sheaves Z n) : IsIso (closedShriekΦΛc n c jX iZ N) :=
  closedShriekPhiΛ_isIso n (compactGeometricInclusion c jX) (closedGeomMap c jX iZ) (closedLift c jX iZ)
    (closedHatIncl c jX iZ) (closedShriek_S1 c jX iZ) iZ (compactGeometricProjection c jX)
    (closedHatProj c jX iZ) (closedLift_isPullback c jX iZ) N

end Closed

end WeilConjectures.CurveTrace.Trace


