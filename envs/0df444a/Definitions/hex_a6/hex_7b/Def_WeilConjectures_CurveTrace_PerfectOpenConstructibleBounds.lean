-- Prove2me | Definitions.hex_a6.hex_7b.Def_WeilConjectures_CurveTrace_PerfectOpenConstructibleBounds
-- name    : WeilConjectures_CurveTrace_PerfectOpenConstructibleBounds
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:39:06.562964+00:00
-- url     : https://prove2.me/theorems/a67bc12e-309f-5649-8551-05eeae2a4ff1
-- title:
--   The generic point lies in every nonempty open
-- statement:
--   For an integral scheme $X$ and a nonempty open $U$, the generic point $\operatorname{Spec}k(X)\to X$ factors through $U$ (`generic_lift_to_open`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_82.hex_9c.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsion

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic point lies in every nonempty open -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] (U : X.Opens)

theorem generic_lift_to_open [Nonempty U] :
    ∃ g : Spec X.functionField ⟶ U.toScheme, g ≫ U.ι = genericMap X := by
  have hr : Set.range (genericMap X) ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    have hw : genericMap X w = genericPoint X := by
      have hs : genericMap X w ⤳ genericPoint X := by
        have h := Set.mem_range_self (f := genericMap X) w
        rwa [Scheme.range_fromSpecStalk] at h
      exact (hs.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
    rw [hw, Scheme.Opens.range_ι]
    exact genericPoint_mem
  exact ⟨IsOpenImmersion.lift U.ι _ hr, IsOpenImmersion.lift_fac _ _ _⟩

variable {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

end WeilConjectures.CurveTrace


