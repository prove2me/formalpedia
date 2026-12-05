-- Prove2me | Definitions.hex_71.hex_04.Def_WeilConjectures_Etale_TraceFlatIntrinsicHeavy
-- name    : WeilConjectures_Etale_TraceFlatIntrinsicHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:27.207388+00:00
-- url     : https://prove2.me/theorems/7104a984-b2a0-5d22-bc94-5b149f3c2f71
-- title:
--   The fibre weight as the rank of an open singleton
-- statement:
--   If $P\to X\times_Y\operatorname{Spec}K$ is an open immersion with image the single point of $t$, the fibre weight of $t$ is the rank of $P\to\operatorname{Spec}K$ (`fibreWeight_eq_singleton_rank`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_b6.hex_f1.Def_WeilConjectures_Etale_TraceFlatLocalFactor
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization
import Definitions.hex_f2.hex_d6.Def_WeilConjectures_Etale_TraceFlatWeightedStalk
import Theorems.hex_66.hex_f6.Thm_WeilConjectures_Etale_TraceFlat_modelWeight_eq_singleton_rank

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The fibre weight as the rank of an open singleton -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {K : Type} [Field K] (s : Spec (.of K) ⟶ Y)

variable [IsFinite f] [IsAlgClosed K]

theorem fibreWeight_eq_singleton_rank {P : Scheme.{0}} (i : P ⟶ pullback s f)
    [IsOpenImmersion i] (t : FibPt f s)
    (hi : Set.range i = {geometricLift f s t default}) :
    fibreWeight f s t = (i ≫ pullback.fst s f).finrank default := by
  let h := exists_spec_model f s
  let he := h.choose_spec.choose_spec.choose_spec
  exact WeilConjectures.Etale.TraceFlat.modelWeight_eq_singleton_rank f s _ he.1 _ he.2 i t hi

end WeilConjectures.Etale.TraceFlat


