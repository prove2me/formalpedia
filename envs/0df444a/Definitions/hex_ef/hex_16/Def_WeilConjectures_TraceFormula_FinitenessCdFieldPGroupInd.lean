-- Prove2me | Definitions.hex_ef.hex_16.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupInd
-- name    : WeilConjectures_TraceFormula_FinitenessCdFieldPGroupInd
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:47.137966+00:00
-- url     : https://prove2.me/theorems/ef163882-139e-5b30-98b3-2664cc205038
-- title:
--   A sheaf on a field vanishing after a Galois extension vanishes
-- statement:
--   If $N|_{\operatorname{Spec}M}=0$ for a finite Galois $M/E$, then $N=0$ (`isZero_of_isZero_restr`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A sheaf on a field vanishing after a Galois extension vanishes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]

lemma isZero_of_isZero_restr {N : SmallEtaleAbelianSheaf (SpecK E)}
    (h : IsZero ((restr (jM E M)).obj N)) : IsZero N := by
  have := mono_unit_restrAdj (jM E M) (surjective_jM E M) N
  refine IsZero.of_mono ((restrAdj (jM E M)).unit.app N) ?_
  exact isZero_of_subsingleton_sections fun W ↦ subsingleton_sections_of_isZero h _

end WeilConjectures.TraceFormula.Finiteness


