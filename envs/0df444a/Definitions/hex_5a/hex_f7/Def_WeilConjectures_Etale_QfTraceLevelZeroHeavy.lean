-- Prove2me | Definitions.hex_5a.hex_f7.Def_WeilConjectures_Etale_QfTraceLevelZeroHeavy
-- name    : WeilConjectures_Etale_QfTraceLevelZeroHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:30:40.432035+00:00
-- url     : https://prove2.me/theorems/5af7f64f-6fa1-55ab-a340-4561f4c1c869
-- title:
--   The degree-zero trace of a finite model at level $\nu$
-- statement:
--   For a model $(j,p)$ whose open part $j$ is open and closed, with $p$ finite and $pj$ flat of finite presentation, `qfTraceLevelZero ℓ j p n hn ν` is the degree-zero trace $R^0(j,p)_!\Lambda_\nu\to\Lambda_\nu$: $\theta_{j,p}:R^0(j,p)_!\cong(pj)_*$, then $(pj)_*$ of $\Lambda\cong(pj)^*\Lambda$, then the finite flat trace of $pj$.\n\n**Formalization Note.** The identification $\theta:R^0(j,p)_!\cong(pj)_*$ for a model whose open part is also closed is written `openFiniteModelZeroIso j p n hn` (with $n=0$ given by `hn`), i.e. the library isomorphism `openFiniteModelHigherZeroIso j p` precomposed with an explicit `eqToIso` so that its source is literally `RfShriek.higher j p n`. This changes only the presentation (the kernel checks the statement much faster), not the mathematical content.
--
--   **Formalization Note.** This bundle holds only this trace; its body is expensive to elaborate, so it is kept apart and the statements that use it import it from here.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–217. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKAffineTopTransport
import Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
import Definitions.hex_c4.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialGeometry
import Definitions.hex_87.hex_2a.Def_WeilConjectures_Etale_OpenFiniteModelZeroIsoHeavy
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The degree-zero trace of a finite model at level $\nu$ -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.Etale

/-- The degree-zero trace `R⁰(j, p)_! Λ_ν ⟶ Λ_ν` of a finite model whose open part is also closed: `openFiniteModelZeroIso`, then `constIso`, then the finite flat trace of `j ≫ p`. -/
def qfTraceLevelZero (ℓ : ℕ) [Fact ℓ.Prime] {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    [IsClosedImmersion j] (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] (n : ℕ)
    (hn : n = 0) (ν : ℕ) :
    (RfShriek.higher j p n).obj ((CurveTr.Dsh ℓ U).obj ν) ⟶ (CurveTr.Dsh ℓ Y).obj ν :=
  (openFiniteModelZeroIso j p n hn).hom.app ((CurveTr.Dsh ℓ U).obj ν) ≫
    (smallEtalePushforward (j ≫ p)).map (constIso (j ≫ p) ((CurveTr.Lseq ℓ).obj ν)).inv ≫
    (finiteFlatTrace (j ≫ p)).hom.app (const Y ((CurveTr.Lseq ℓ).obj ν))

end WeilConjectures.Etale


