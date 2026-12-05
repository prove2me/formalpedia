-- Prove2me | Definitions.hex_d4.hex_f7.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessTraceHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:47.264951+00:00
-- url     : https://prove2.me/theorems/d4f7ed29-53e1-5a73-ae14-78c3c19d7392
-- title:
--   The trace of a surjective finite étale cover is an epimorphism
-- statement:
--   For $\pi$ surjective, the trace is locally surjective, hence an epimorphism (`epi_trace`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_86.hex_a6.Thm_WeilConjectures_Etale_exists_glue_ofArrows
import Theorems.hex_98.hex_7b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_splitNbhd
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of a surjective finite étale cover is an epimorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Y : Scheme.{u}} (π : Y ⟶ X) [AlgebraicGeometry.Etale π]

variable [IsFinite π]

theorem isLocallySurjective_trace (hπ : Surjective π) (N : SmallEtaleAbelianSheaf X) :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (trace π N).hom where
  imageSieve_mem {W} b := by
    choose D hD using fun w ↦ WeilConjectures.TraceFormula.Finiteness.exists_splitNbhd π W w
    refine mem_smallEtaleTopology_of_jointly_surjective _ (fun w ↦ (D w).V) (fun w ↦ (D w).k)
      (fun w ↦ ?_) (Set.eq_univ_of_forall fun w ↦ Set.mem_iUnion.2 ⟨w, hD w⟩)
    obtain ⟨v, hv⟩ := hD w

    obtain ⟨y, hy⟩ := (MorphismProperty.pullback_fst (P := @Surjective) (D w).V.hom π hπ).surj v
    obtain ⟨i₀, -⟩ := (D w).cover y
    let b' := N.obj.map (D w).k.op b
    obtain ⟨a, ha⟩ := WeilConjectures.Etale.exists_glue_ofArrows N (fun i ↦ (D w).τ i)
      (Set.eq_univ_of_forall fun y ↦ by
        obtain ⟨i, hi⟩ := (D w).cover y
        exact Set.mem_iUnion.2 ⟨i, hi⟩)
      (D w).disjoint (fun i ↦ by have := (D w).isOpenImmersion i; infer_instance)
      (fun i ↦ if i = i₀ then b' else 0)
    refine ⟨a, ?_⟩
    change trApp π N (D w).V a = b'
    rw [trApp_eq_of_isTr π ((D w).isTr_localTr N a), SplitNbhd.localTr]
    simp_rw [ha]
    simp

theorem epi_trace (hπ : Surjective π) (N : SmallEtaleAbelianSheaf X) : Epi (trace π N) :=
  (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} (trace π N)).mp
    (isLocallySurjective_trace π hπ N)

end WeilConjectures.TraceFormula.Finiteness


