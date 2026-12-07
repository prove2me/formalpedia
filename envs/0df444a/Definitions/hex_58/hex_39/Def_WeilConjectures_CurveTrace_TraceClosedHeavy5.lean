-- Prove2me | Definitions.hex_58.hex_39.Def_WeilConjectures_CurveTrace_TraceClosedHeavy5
-- name    : WeilConjectures_CurveTrace_TraceClosedHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:50:37.860931+00:00
-- url     : https://prove2.me/theorems/58390dde-9fe7-5375-9174-a0a7aec4cc4f
-- title:
--   The adjoint closed comparison is an isomorphism
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square. The unit of $i_b^{*}\dashv i_{b*}$ on $\iota_!i_{p*}M$ is an isomorphism, hence so is $\iota_!i_{p*}M\to i_{b*}\iota_{Z!}M$ (`closedShriek_isIso_unit`, `closedShriekPsi_isIso`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.5 (tag 03S6): extension by zero commutes with base change, p. 115. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a4.hex_5c.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_isZero_restr
import Theorems.hex_ff.hex_eb.Thm_WeilConjectures_Etale_isIso_of_openClosed
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The adjoint closed comparison is an isomorphism -/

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

include ιZ S1 in
theorem closedShriek_isIso_unit (M : SmallEtaleAbelianSheaf Zh) :
    IsIso ((smallEtalePullbackPushforwardAdjunction ib).unit.app
      ((shriek ι).obj ((smallEtalePushforward ip).obj M))) := by
  have : IsIso ((restr (jCompl ib)).map ((smallEtalePullbackPushforwardAdjunction ib).unit.app
      ((shriek ι).obj ((smallEtalePushforward ip).obj M)))) :=
    isIso_of_source_target_iso_zero _ (closedShriek_isZero_restr ι ib ip ιZ S1 M).isoZero
      (isZero_restr_pushforward (jCompl ib) ib _).isoZero
  have := isIso_pullback_unit ib ((shriek ι).obj ((smallEtalePushforward ip).obj M))
  exact WeilConjectures.Etale.isIso_of_openClosed ib _

theorem closedShriekPsi_isIso (M : SmallEtaleAbelianSheaf Zh) : IsIso (closedShriekPsi ι ib ip ιZ S1 M) := by
  have := closedShriek_isIso_unit ι ib ip ιZ S1 M
  have := closedShriekTau_isIso ι ib ip ιZ S1 M
  unfold closedShriekPsi
  infer_instance

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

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

end Closed

end WeilConjectures.CurveTrace.Trace


