-- Prove2me | Definitions.hex_5e.hex_ac.Def_WeilConjectures_TraceFormula_CorollaryRqMainHeavy2
-- name    : WeilConjectures_TraceFormula_CorollaryRqMainHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:42:05.637058+00:00
-- url     : https://prove2.me/theorems/5eacaceb-e384-5d76-98b3-fa20f934eff9
-- title:
--   Constructibility of higher direct images along a relative projective line
-- statement:
--   For $K$ perfect, $T$ locally of finite type over $K$, $f:Y\to T$ isomorphic to $\mathbb P^1\times T\to T$ and a constructible torsion $F$ killed by $n$ with $n\ne0$ in $K$: each $R^qf_*F$ is constructible torsion (`isConstructibleTorsion_higherDirectImage_P1W`); hence `RqConstrHyp ℓ` (`rqConstrHyp`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_6a.hex_1f.Thm_WeilConjectures_TraceFormula_Finiteness_isConstructibleTorsion_higherDirectImage_P1
import Definitions.hex_a1.hex_cc.Def_WeilConjectures_TraceFormula_CorollaryRqChartHeavy
import Definitions.hex_8b.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy
import Definitions.hex_a2.hex_0e.Def_WeilConjectures_TraceFormula_CorollaryRqMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructibility of higher direct images along a relative projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Rq

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.TraceFormula.Proj
open WeilConjectures.TraceFormula.Finiteness WeilConjectures.Etale.ProperBaseChangeP1

set_option backward.isDefEq.respectTransparency.types false

section General

variable (K : Type) [Field K] [PerfectField K] {T : Scheme.{0}} (t : T ⟶ Spec (.of K))
  [LocallyOfFiniteType t] {Y : Scheme.{0}} {f : Y ⟶ T} (e : Y ≅ P1W T)
  (he : e.hom ≫ P1W.π T = f) {F : SmallEtaleAbelianSheaf Y} (hF : IsConstructibleTorsion F)
  (n : ℕ) (hn : (n : K) ≠ 0) (hnF : n • 𝟙 F = 0)

include t hF hn hnF he in

theorem isConstructibleTorsion_higherDirectImage_P1W (q : ℕ) :
    IsConstructibleTorsion ((higherDirectImage f q).obj F) := by
  intro U
  let _ : Algebra K Γ(T, U.1) := (chartHom t U).toAlgebra
  have : Algebra.FiniteType K Γ(T, U.1) := chartHom_finiteType t U
  have hnA := isUnit_chart K t n hn U
  let H := (higherDirectImage f q).obj F
  let g := U.2.fromSpec
  let G := (smallEtalePullback (chartLift g ≫ e.inv)).obj F
  have hG : IsConstructibleTorsion G := FiniteFields.Etale.isConstructibleTorsion_pullback _ hF
  have hnG : n • 𝟙 G = 0 := P1Vanish.nsmul_id_pullback _ hnF
  have h1 : IsConstructibleTorsion ((higherDirectImage (P1.π Γ(T, U.1)) q).obj G) :=
    WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_higherDirectImage_P1 K hG n hnA hnG q
  have h2 : IsConstructibleTorsion ((smallEtalePullback g).obj H) :=
    (isConstructibleTorsion_iso (chartBC g e he q F)).mpr h1
  have h3 := FiniteFields.Etale.isConstructibleTorsion_pullback U.2.isoSpec.hom h2
  have hcomp : U.2.isoSpec.hom ≫ g = U.1.ι := by
    simp [g, ← IsAffineOpen.isoSpec_inv_ι]
  let e3 : (smallEtalePullback U.2.isoSpec.hom).obj ((smallEtalePullback g).obj H) ≅
      (smallEtalePullback U.1.ι).obj H :=
    ((smallEtalePullbackComp U.2.isoSpec.hom g).app H).symm ≪≫ eqToIso (by rw [hcomp])
  have : IsAffine U.1.toScheme := U.2
  exact exists_stratification_of_isAffine ((isConstructibleTorsion_iso e3).mp h3)

end General

open ModEll

theorem rqConstrHyp (ℓ : ℕ) : RqConstrHyp ℓ := by
  intro Ω _ _ hℓ N F hF hℓF b
  exact isConstructibleTorsion_higherDirectImage_P1W Ω (ProjSpace.π Ω N) (eSP Ω N)
    (eSP_hom_π Ω N) hF ℓ hℓ hℓF b

end WeilConjectures.TraceFormula.Rq


