-- Prove2me | Definitions.hex_2e.hex_85.Def_WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy1
-- name    : WeilConjectures_TraceFormula_CorollaryPNCdMainHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:46:57.3689+00:00
-- url     : https://prove2.me/theorems/2e854ee0-f14f-591b-8472-d6c8dc2cb899
-- title:
--   Cohomological dimension of a point
-- statement:
--   For $\Omega$ algebraically closed with $\ell\ne0$ and any abelian sheaf $G$ on $\mathbb P^0_\Omega$, $H^i(\mathbb P^0_\Omega,G)=0$ for $i>0$ (`pnCd_zero`).
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_1b.hex_73.Def_WeilConjectures_TraceFormula_CorollaryPNCdMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of a point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

section Induction

variable {ℓ} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)

theorem pnCd_zero (G : SmallEtaleAbelianSheaf (PS Ω 0)) (i : ℕ) (hi : 2 * 0 < i) :
    Subsingleton (G.H i) := by
  let π := ProjSpace.π Ω 0
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have : Subsingleton (((smallEtalePushforward π).obj G).H (i + 1)) :=
    inferInstanceAs (Subsingleton (SmallEtaleCohomology (SK Ω) _ (i + 1)))
  exact (HFiniteEquiv π G (i + 1)).toEquiv.symm.subsingleton

end Induction

end WeilConjectures.TraceFormula.ModEll.PNCd


