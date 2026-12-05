-- Prove2me | Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:00:59.383869+00:00
-- url     : https://prove2.me/theorems/d4ff7ff3-eba2-50f1-a7cc-43cf18e2c535
-- title:
--   Generic constancy and change of coefficients
-- statement:
--   - `AwayLcc G`: some $a\ne0$ with all $R^q\pi_*G$ finite locally constant over $D(a)$; stable under isomorphism, true for $G=0$, and under shrinking $D(a)$ (`lcc_away_mul`).
--   - `zmodToAb`, `cauchySC`: the map $\mathbb Z/\ell\to M$ sending $1$ to $x$, and the short complex $\mathbb Z/\ell\to M\to M/\langle x\rangle$.
--   - `midFunctor`: $M\mapsto j_!p_*\underline M$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessDevissageMid

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic constancy and change of coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek

set_option backward.isDefEq.respectTransparency.types false

section Away

variable {A : Type} [CommRing A]

/-- Some nonzero `a` such that all `R^q π_* G` are finite locally constant over `D(a)`. -/
def AwayLcc (G : SmallEtaleAbelianSheaf (P1 A)) : Prop :=
  ∃ a : A, a ≠ 0 ∧ ∀ q, IsFiniteLocallyConstant ((smallEtalePullback (ιAway a)).obj
    ((higherDirectImage (P1.π A) q).obj G))

lemma ιAway_mul (a b : A) :
    ιAway (a * b) = Spec.map (CommRingCat.ofHom (RadicialData.ψ (a := a) b)) ≫ ιAway a := by
  rw [ιAway, ιAway, ← Spec.map_comp, ← CommRingCat.ofHom_comp, RadicialData.ψ_comp]

lemma lcc_away_mul {F : SmallEtaleAbelianSheaf (Spec (.of A))} {a : A}
    (h : IsFiniteLocallyConstant ((smallEtalePullback (ιAway a)).obj F)) (b : A) :
    IsFiniteLocallyConstant ((smallEtalePullback (ιAway (a * b))).obj F) :=
  (isFiniteLocallyConstant_iso ((pullbackEqIso (ιAway_mul a b)).app F ≪≫
    (smallEtalePullbackComp _ _).app F)).mpr (isFiniteLocallyConstant_pullback _ h)

lemma lcc_away_mul' {F : SmallEtaleAbelianSheaf (Spec (.of A))} {b : A}
    (h : IsFiniteLocallyConstant ((smallEtalePullback (ιAway b)).obj F)) (a : A) :
    IsFiniteLocallyConstant ((smallEtalePullback (ιAway (a * b))).obj F) := by
  rw [mul_comm]; exact lcc_away_mul h a

lemma awayLcc_iso {G G' : SmallEtaleAbelianSheaf (P1 A)} (e : G ≅ G') (h : AwayLcc G) :
    AwayLcc G' := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun q ↦ (isFiniteLocallyConstant_iso
    ((smallEtalePullback _).mapIso ((higherDirectImage _ q).mapIso e))).mp (h q)⟩

lemma awayLcc_of_isZero [Nontrivial A] {G : SmallEtaleAbelianSheaf (P1 A)} (hG : IsZero G) :
    AwayLcc G :=
  ⟨1, one_ne_zero, fun q ↦ isFiniteLocallyConstant_of_isZero
    ((smallEtalePullback _).map_isZero ((higherDirectImage _ q).map_isZero hG))⟩

variable [IsDomain A]

end Away

section Coeff

/-- The map `ℤ/ℓ → M` sending `1` to `x`. -/
def zmodToAb (M : Ab.{1}) (ℓ : ℕ) (x : ToType M) (hx : ℓ • x = 0) :
    TorsionColim.zmodAb.{0} ℓ ⟶ M :=
  AddCommGrpCat.ofHom ((ZMod.lift ℓ ⟨zmultiplesHom (ToType M) x, by simpa using hx⟩).comp
    AddEquiv.ulift.toAddMonoidHom)

lemma zmodToAb_apply (M : Ab.{1}) (ℓ : ℕ) (x : ToType M) (hx : ℓ • x = 0) (k : ℤ) :
    (zmodToAb M ℓ x hx).hom ⟨(k : ZMod ℓ)⟩ = k • x := by
  simp only [zmodToAb, AddCommGrpCat.hom_ofHom, AddMonoidHom.comp_apply]
  erw [ZMod.lift_coe]
  rfl

/-- The short complex `ℤ/ℓ → M → M / ⟨x⟩`. -/
def cauchySC (M : Ab.{1}) (ℓ : ℕ) (x : ToType M) (hx : ℓ • x = 0) : ShortComplex Ab.{1} :=
  ShortComplex.mk (zmodToAb M ℓ x hx)
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' (zmodToAb M ℓ x hx).hom.range)) (by
      ext y
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩)

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [AlgebraicGeometry.Etale p]
  [AlgebraicGeometry.IsIntegral U'] (n : ℕ) (hn : IsUnit (n : A))

/-- The functor `M ↦ j_! p_* M` from groups to sheaves on `ℙ¹_A`. -/
abbrev midFunctor : Ab.{1} ⥤ SmallEtaleAbelianSheaf (P1 A) :=
  constantSheaf (smallEtaleSiteTopology U') Ab.{1} ⋙ smallEtalePushforward p ⋙ shriek (jCompl i0)

end Coeff

end WeilConjectures.TraceFormula.Finiteness


