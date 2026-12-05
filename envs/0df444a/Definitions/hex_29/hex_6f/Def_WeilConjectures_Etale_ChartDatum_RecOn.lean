-- Prove2me | Definitions.hex_29.hex_6f.Def_WeilConjectures_Etale_ChartDatum_RecOn
-- name    : WeilConjectures_Etale_ChartDatum_RecOn
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:04.180347+00:00
-- url     : https://prove2.me/theorems/296f8efa-b7d6-598d-922d-92e10fad8c7f
-- title:
--   Chart data on open subsets of a compactified variety
-- statement:
--   For a model $(j,p)$ of $U\to\operatorname{Spec}K$ and an open immersion $\iota:W\to U$, a `ChartDatum K d j p ι` is a flat, finitely presented, locally quasi-finite $u:W\to\mathbb A^d_K$ (compatible with the structure maps) with a finite locally projective model $a$, $W$ being Noetherian. `restrict` restricts a chart datum along an open immersion $b:W'\to W$; `canonicalModel j p ι` is the model $(P,\iota j,p)$ of $W\to\operatorname{Spec}K$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.9 b), p. 359; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), II 1.10, pp. 141–142. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_43.hex_77.Def_WeilConjectures_PoincareDuality_TraceFKChartTopGlobalSections
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Chart data on open subsets of a compactified variety -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- A flat, finitely presented, locally quasi-finite chart `u : W ⟶ 𝔸^d_K` over `K`, with a finite locally projective model, on a Noetherian open `W` of `U`. -/
structure ChartDatum (K : Type) [Field K] (d : ℕ) {U P : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Spec (.of K))
    {W : Scheme.{0}} (ι : W ⟶ U) where
  u : W ⟶ Spec (.of (MvPolynomial (Fin d) K))
  [flat : Flat u]
  [lofp : LocallyOfFinitePresentation u]
  [lqf : LocallyQuasiFinite u]
  hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K))) = ι ≫ j ≫ p
  a : Model u
  [fin : IsFinite a.p]
  ha : LocallyProjective K a.p
  [noeth : TopologicalSpace.NoetherianSpace W]

attribute [instance] ChartDatum.flat ChartDatum.lofp ChartDatum.lqf ChartDatum.fin

/-- The restriction of a chart datum along an open immersion `b : W' ⟶ W`. -/
def ChartDatum.restrict {K : Type} [Field K] {d : ℕ} {U P W W' : Scheme.{0}} {j : U ⟶ P} {p : P ⟶ Spec (.of K)}
    {ι : W ⟶ U} (D : ChartDatum K d j p ι) (b : W' ⟶ W) [IsOpenImmersion b] : ChartDatum K d j p (b ≫ ι) :=
  haveI : TopologicalSpace.NoetherianSpace W := D.noeth
  { u := b ≫ D.u
    hu := by rw [Category.assoc, D.hu, Category.assoc]
    a := { P := D.a.P, j := b ≫ D.a.j, p := D.a.p, fac := by rw [Category.assoc, D.a.fac] }
    fin := D.fin
    ha := D.ha
    noeth := b.isOpenEmbedding.isInducing.noetherianSpace }

/-- The model `(P, ι ≫ j, p)` of `W ⟶ Spec K`. -/
def canonicalModel {K : Type} [Field K] {U P W : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K))
    [IsProper p] (ι : W ⟶ U) [IsOpenImmersion ι] : Model (ι ≫ j ≫ p) :=
  { P := P, j := ι ≫ j, p := p, fac := Category.assoc _ _ _ }

end WeilConjectures.Etale


