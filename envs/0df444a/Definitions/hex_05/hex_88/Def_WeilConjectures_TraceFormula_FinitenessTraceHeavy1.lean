-- Prove2me | Definitions.hex_05.hex_88.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessTraceHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:38.93573+00:00
-- url     : https://prove2.me/theorems/0588b764-c333-5303-b4f2-037476e275bc
-- title:
--   Existence of traces
-- statement:
--   For a finite étale $\pi:Y\to X$, the trace $\pi_*\pi^*N\to N$ sends a section $a$ over the base change of $W$ to the section $b$ over $W$ whose germ at every geometric point is the sum of the germs of $a$ at the points of the fibre (`IsTr`). For $\pi$ finite étale, every section $a$ has a trace (`exists_isTr`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_11.hex_34.Def_WeilConjectures_TraceFormula_FinitenessTraceBasic
import Definitions.hex_3a.hex_c5.Def_WeilConjectures_TraceFormula_FinitenessTraceLocal
import Definitions.hex_f5.hex_d3.Def_WeilConjectures_TraceFormula_FinitenessTraceLocalHeavy
import Definitions.hex_a8.hex_db.Def_WeilConjectures_TraceFormula_FinitenessTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Existence of traces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

theorem exists_isTr [IsFinite π] (N : SmallEtaleAbelianSheaf X) (W : X.Etale)
    (a : ToType (N.obj.obj (op (bcE π W)))) : ∃ b, IsTr π N a b := by
  choose V k b hw htr using fun w ↦ exists_isTr_local π N W a w
  have hcov : ⋃ w, Set.range (k w).left = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 ⟨w, hw w⟩
  have hcovS : Sieve.ofArrows V k ∈ smallEtaleSiteTopology X W :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff k).2 hcov
  have hN := (isSheaf_forget_ab N) _ hcovS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hN
  have hcomp : Presieve.Arrows.Compatible (N.obj ⋙ forget AddCommGrpCat) k b := by
    intro i j Z gi gj hij
    have h1 := (htr i).restr π gi
    have h2 := (htr j).restr π gj
    rw [map_bcEMap_map, hij] at h1
    rw [map_bcEMap_map] at h2
    exact h1.unique π h2
  obtain ⟨t, ht, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hN b hcomp
  refine ⟨t, fun Ω _ _ s x ↦ ?_⟩
  let xl : Spec (.of Ω) ⟶ W.left := x.left
  let w := xl default
  obtain ⟨x', hx'⟩ := exists_lift_pt (k w) x (fun xl' h ↦ by rw [h]; exact hw w)
  have htw : N.obj.map (k w).op t = b w := ht w
  rw [← hx', ← germ_map, htw, htr w Ω s x']
  refine finsum_congr fun t ↦ ?_
  rw [germ_map, liftPtX_map, hx']

variable [IsFinite π]

end WeilConjectures.TraceFormula.Finiteness


