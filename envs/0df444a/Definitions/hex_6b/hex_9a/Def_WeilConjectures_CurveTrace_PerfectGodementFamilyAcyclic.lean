-- Prove2me | Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
-- name    : WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:54.642295+00:00
-- url     : https://prove2.me/theorems/6b9ab428-5791-5e2f-b962-fe67c8f2c5ab
-- title:
--   Products of skyscrapers are acyclic
-- statement:
--   `integralSheaf X` $=\underline{\mathbb Z}$; products of skyscrapers are acyclic for $\operatorname{Hom}(P,-)$ when the stalks of $P$ are projective, in particular for $\underline{\mathbb Z}$; hence Godement steps are acyclic.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_be.hex_3e.Def_WeilConjectures_CurveTrace_DiscreteFunctorInjectives
import Definitions.hex_de.hex_d2.Def_WeilConjectures_CurveTrace_ExtAcyclicResolution
import Definitions.hex_f0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Products of skyscrapers are acyclic -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian
open WeilConjectures.Etale WeilConjectures.HigherDirectImage.Sp

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{0})

/-- The constant sheaf `ℤ`. -/
abbrev integralSheaf := const X (AddCommGrpCat.of (ULift.{1} ℤ))

theorem family_extAcyclic_of_projective {X : Scheme.{0}} (P : SmallEtaleAbelianSheaf X)
    (hp : ∀ x : Discrete X, Projective (((fibres X).obj P).obj x))
    (M : Discrete X ⥤ Ab.{1}) :
    IsExtAcyclic P ((familySkyscrapers X).obj M) := by
  let : HasExt.{1} (Discrete X ⥤ Ab.{1}) := hasExt_of_enoughInjectives _
  have : Projective ((fibres X).obj P) := inferInstance
  intro q
  let e := extAdj (familyAdjunction X) P M (q + 1)
  have h := extAdj_bijective (familyAdjunction X) P M (q + 1)
  exact ⟨fun a b => h.1 ((Ext.eq_zero_of_projective (e a)).trans
    (Ext.eq_zero_of_projective (e b)).symm)⟩

theorem projective_fibre_integralSheaf (x : Discrete X) :
    Projective (((fibres X).obj (integralSheaf X)).obj x) := by
  let Z := AddCommGrpCat.of (ULift.{1} ℤ)
  have : IsIso (constGerm (geomPt X x.as) Z) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_constGerm (geomPt X x.as) Z)
  exact Projective.of_iso (asIso (constGerm (geomPt X x.as) Z)) projective_ulift_int

theorem family_extAcyclic (M : Discrete X ⥤ Ab.{1}) :
    IsExtAcyclic (integralSheaf X) ((familySkyscrapers X).obj M) :=
  family_extAcyclic_of_projective (integralSheaf X) (projective_fibre_integralSheaf X) M

theorem step_extAcyclic (F : SmallEtaleAbelianSheaf X) :
    IsExtAcyclic (integralSheaf X) ((step X).obj F) :=
  family_extAcyclic X ((fibres X).obj F)

end WeilConjectures.CurveTrace.Godement


