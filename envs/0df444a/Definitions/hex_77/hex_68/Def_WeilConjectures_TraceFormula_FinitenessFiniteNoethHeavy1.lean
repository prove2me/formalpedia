-- Prove2me | Definitions.hex_77.hex_68.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:20.501524+00:00
-- url     : https://prove2.me/theorems/7768353c-b835-5d3c-babc-52f9a74dad95
-- title:
--   Noetherian induction for stratifications
-- statement:
--   On a noetherian $X$, `GenericStratumStep F` gives a constructible étale stratification on whose strata $F$ is finite locally constant (`exists_stratification_of_generic`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed
import Theorems.hex_12.hex_7e.Thm_WeilConjectures_TraceFormula_Finiteness_lccStrata_of_closeds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Noetherian induction for stratifications -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Noeth

variable {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X)

variable {F}

theorem exists_stratification_of_generic [IsNoetherian X] (hstep : GenericStratumStep F) :
    ∃ S : ConstructibleEtaleStratification X,
      ∀ k, IsFiniteLocallyConstant ((smallEtalePullback (S.map k)).obj F) := by
  obtain ⟨ι, hι, T, t, hi, hf, hd, hu⟩ := WeilConjectures.TraceFormula.Finiteness.lccStrata_of_closeds hstep ⊤
  exact ⟨{
    ι := ι
    stratum := T
    map := t
    map_isImmersion := hi
    range_constructible' := fun i ↦ isConstructible_of_isLocallyClosed (t i).isLocallyClosed_range
    pairwise_disjoint' := hd
    iUnion_range' := hu }, hf⟩

end Noeth

end WeilConjectures.TraceFormula.Finiteness


