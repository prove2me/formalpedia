-- Prove2me | Definitions.hex_76.hex_07.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorsHeavy
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T08:06:40.594832+00:00
-- url     : https://prove2.me/theorems/76074eff-176f-5d5f-a4a5-9f61815d1420
-- title:
--   Generator traces exist
-- statement:
--   Here `compactH j r` $=H^r(P,j_!-)$ is compactly supported cohomology on $U$, and the generator sheaves are $a_!A$ for $a:V\to U$ étale. `generatorTraces`: for $U$ smooth of dimension $d$ in a proper locally projective $P$ over an algebraically closed field, a system of generator traces.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4d.hex_df.Thm_WeilConjectures_Etale_exists_generatorTraces

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator traces exist -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

/-- A system of generator traces for `U` smooth of dimension `d`. -/
def generatorTraces (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] (hproj : TraceFormula.Additivity.LocallyProjective K p)
    (d : ℕ) [SmoothOfRelativeDimension d (j ≫ p)] :
    GeneratorTraces ℓ j d :=
  Classical.choose (WeilConjectures.Etale.exists_generatorTraces ℓ hℓ d j p hproj)

end WeilConjectures.PoincareDuality.TraceFK


