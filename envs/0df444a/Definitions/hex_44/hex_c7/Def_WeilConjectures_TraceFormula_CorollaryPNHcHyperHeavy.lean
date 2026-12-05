-- Prove2me | Definitions.hex_44.hex_c7.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcHyperHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:27:57.807808+00:00
-- url     : https://prove2.me/theorems/44c7b349-5763-53a6-96c6-58ae898a7aaa
-- title:
--   The complement of a hyperplane in projective space is affine
-- statement:
--   The open complement of the hyperplane `hyp R n` $:\mathbb P^n_R\to\mathbb P^{n+1}_R$ is an affine scheme (`isAffine_openCompl_hyp`). This companion holds the one proof left out of `CorollaryPNHcHyper`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e8.hex_89.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_openCompl_hyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The complement of a hyperplane in projective space is affine -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] (n : ℕ)


lemma isAffine_openCompl_hyp : IsAffine (openCompl (hyp R n)).toScheme := by
  rw [WeilConjectures.TraceFormula.ModEll.PNHc.openCompl_hyp]
  exact Proj.isAffineOpen_basicOpen _ _ (ProjSpace.X_mem_one R (n + 1) _) one_pos

end WeilConjectures.TraceFormula.ModEll.PNHc


