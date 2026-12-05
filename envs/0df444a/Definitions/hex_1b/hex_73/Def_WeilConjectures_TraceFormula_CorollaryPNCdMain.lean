-- Prove2me | Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain
-- name    : WeilConjectures_TraceFormula_CorollaryPNCdMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:44:56.248579+00:00
-- url     : https://prove2.me/theorems/1b73f1e5-3902-53b4-bdd8-3538aa9db1c5
-- title:
--   Comparison of compactly supported cohomology for the open complement of a hyperplane, as a hypothesis
-- statement:
--   `PNHcCompareHyp ℓ`: for every algebraically closed $\Omega$ with $\ell\ne0$ and every $n$, there are a closed immersion $\iota:\mathbb P^n_\Omega\to\mathbb P^{n+1}_\Omega$ and an open immersion $u$ of its complement into $\mathbb P^n_\Omega\times\mathbb P^1_\Omega$ such that for every constructible torsion $G$ on $\mathbb P^{n+1}_\Omega$ killed by $\ell$, $u_!(G|_{\text{complement}})$ is constructible torsion and has the same cohomology as $j_!(G|_{\text{complement}})$ in every degree.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
import Definitions.hex_80.hex_88.Def_WeilConjectures_TraceFormula_CorollaryPNCdLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparison of compactly supported cohomology for the open complement of a hyperplane, as a hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

/-- The complement of a hyperplane in `ℙ^{n+1}` embeds openly in `ℙ^n × ℙ¹` with the same compactly supported cohomology. -/
def PNHcCompareHyp : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω], (ℓ : Ω) ≠ 0 → ∀ n : ℕ,
    ∃ (ι : PS Ω n ⟶ PS Ω (n + 1)) (_ : IsClosedImmersion ι)
      (u : (openCompl ι).toScheme ⟶ SP Ω n) (_ : IsOpenImmersion u),
      ∀ G : SmallEtaleAbelianSheaf (PS Ω (n + 1)), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
        IsConstructibleTorsion ((shriek u).obj ((restr (jCompl ι)).obj G)) ∧
        ∀ i : ℕ, Nonempty (((shriek (jCompl ι)).obj ((restr (jCompl ι)).obj G)).H i ≃
          ((shriek u).obj ((restr (jCompl ι)).obj G)).H i)

end WeilConjectures.TraceFormula.ModEll.PNCd


