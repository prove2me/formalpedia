-- Prove2me | Definitions.hex_10.hex_d0.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopGeometry
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineTopGeometry
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:06:25.580514+00:00
-- url     : https://prove2.me/theorems/10d039d1-4dc7-5b16-918f-296f38e7e019
-- title:
--   Affine space and a projective compactification
-- statement:
--   `polynomialSpace K d` $=\mathbb A^d_K$ is smooth of dimension $d$ and has a locally projective compactification (`polynomialCompactification`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
import Definitions.hex_0b.hex_c5.Def_WeilConjectures_TraceFormula_GlueAffineAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine space and a projective compactification -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.ProjLine

namespace WeilConjectures.PoincareDuality.TraceFK

variable (K : Type) [Field K]

/-- Affine space `𝔸^d_K`. -/
abbrev polynomialSpace (d : ℕ) : Scheme.{0} := Spec (.of (MvPolynomial (Fin d) K))

/-- The structure map `𝔸^d_K ⟶ Spec K`. -/
abbrev polynomialSpaceMap (d : ℕ) : polynomialSpace K d ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))

theorem smooth_polynomialSpaceMap (d : ℕ) :
    SmoothOfRelativeDimension d (polynomialSpaceMap K d) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have h := MvPolynomial.isStandardSmoothOfRelativeDimension_natCard K (Fin d)
  rw [Nat.card_fin] at h
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).mpr h

/-- Locally projective compactifications of `𝔸^d_K`. -/
abbrev PolynomialCompactification (d : ℕ) :=
  {c : Model (polynomialSpaceMap K d) // LocallyProjective K c.p}

set_option backward.isDefEq.respectTransparency.types false in
private theorem locallyProjective_over_field {P : Scheme.{0}} (p : P ⟶ Spec (.of K))
    (h : WeilConjectures.IsProjectiveOver K p) : LocallyProjective K p := by
  obtain ⟨N, a, ha, hπ⟩ := h
  intro x
  let b := pullback.snd (𝟙 (Spec (.of K))) p ≫ a
  have hb : IsClosedImmersion b := inferInstanceAs
    (IsClosedImmersion (pullback.snd (𝟙 (Spec (.of K))) p ≫ a))
  refine ⟨K, inferInstance, inferInstance, inferInstance, 𝟙 _, inferInstance, N, b, hb,
    ⟨x, by simp⟩, ?_⟩
  change (pullback.snd (𝟙 (Spec (.of K))) p ≫ a) ≫ TraceFormula.Additivity.PN.toSpec K N = _
  have ha' : a ≫ TraceFormula.Additivity.PN.toSpec K N = p := hπ
  rw [Category.assoc, ha']
  exact pullback.condition.symm.trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency.types false in
theorem exists_polynomialCompactification (d : ℕ) : Nonempty (PolynomialCompactification K d) := by
  obtain ⟨P, p, hp, j, hj, hcomp, hproj⟩ := TraceFormula.Glue.exists_compactification_affineSpace_aux K d
  let e := AffineSpace.SpecIso (Fin d) (.of K)
  letI : IsOpenImmersion j := hj
  refine ⟨⟨{ P := P, j := e.inv ≫ j, p := p, open_j := inferInstance, proper_p := hp, fac := ?_ },
    locallyProjective_over_field K p hproj⟩⟩
  rw [Category.assoc, hcomp]
  exact AffineSpace.SpecIso_inv_over (.of K)

/-- A chosen locally projective compactification of `𝔸^d_K`. -/
def polynomialCompactification (d : ℕ) : PolynomialCompactification K d :=
  (exists_polynomialCompactification K d).some

end WeilConjectures.PoincareDuality.TraceFK


