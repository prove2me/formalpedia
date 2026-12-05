-- Prove2me | Definitions.hex_bd.hex_dd.Def_WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageTraceHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:24.048163+00:00
-- url     : https://prove2.me/theorems/bdddb99b-d59e-5ef0-9689-f6cd5c8be14a
-- title:
--   The kernel of the trace of a finite étale cover
-- statement:
--   For a finite étale $p:U'\to U$ and a sheaf $L$ on $U$, `traceSC p L` is the short complex $\ker(\mathrm{tr})\to p_*p^*L\xrightarrow{\mathrm{tr}}L$; if $nL=0$ then $n$ kills $\ker(\mathrm{tr})$ (`nsmul_kernel_trace`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The kernel of the trace of a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {U U' : Scheme.{u}} (p : U' ⟶ U) [AlgebraicGeometry.Etale p] [IsFinite p]
  (L : SmallEtaleAbelianSheaf U)

/-- The short complex `ker(trace) ⟶ p_* p^* L ⟶ L` of a finite étale `p`. -/
abbrev traceSC : ShortComplex (SmallEtaleAbelianSheaf U) :=
  ShortComplex.mk (kernel.ι (trace p L)) (trace p L) (kernel.condition _)

theorem nsmul_kernel_trace {n : ℕ} (hnL : n • 𝟙 L = 0) : n • 𝟙 (kernel (trace p L)) = 0 := by
  have : (restr p).Additive := Functor.additive_of_preserves_binary_products _
  have h : n • 𝟙 ((smallEtalePushforward p).obj ((restr p).obj L)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, ← CategoryTheory.Functor.map_id,
      ← Functor.map_nsmul, hnL, Functor.map_zero, Functor.map_zero]
  rw [← cancel_mono (kernel.ι (trace p L)), Preadditive.nsmul_comp, Category.id_comp, zero_comp,
    ← Category.comp_id (kernel.ι (trace p L)), ← Preadditive.comp_nsmul, h, comp_zero]

end WeilConjectures.TraceFormula.Finiteness


