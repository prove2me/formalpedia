-- Prove2me | Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
-- name    : WeilConjectures_Etale_DimClosureHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:37.735162+00:00
-- url     : https://prove2.me/theorems/8d41f43f-19b4-5f79-927c-6f2f39ce675c
-- title:
--   Closures do not increase dimension in schemes locally of finite type over a field
-- statement:
--   Let $K$ be a field and $g:X\to\operatorname{Spec}K$ locally of finite type (universe $0$).
--   - For an open subset $S\subseteq X$, $\dim\overline S\le\dim S$ (topological Krull dimensions; `topologicalKrullDim_closure_le_of_isOpen`).
--   - For an open immersion $j:U\to P$ with $P$ locally of finite type over $K$, the closure of the image of $j$ has dimension at most $\dim U$ (`topologicalKrullDim_closure_range_le`).
--
--   **Formalization Note.** The file sets `maxHeartbeats` to $400\,000$ for all its declarations.
-- source:
--   Standard fact (a dense open of a scheme of finite type over a field has the same dimension as its closure); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_b1.hex_56.Thm_WeilConjectures_Etale_DimClosure_length_le_of_last_subset
import Mathlib
import Definitions.hex_d8.hex_31.Def_WeilConjectures_Etale_DimClosure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Closures do not increase dimension in schemes locally of finite type over a field -/

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Algebra

namespace WeilConjectures.Etale.DimClosure

section Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]

include g in

theorem topologicalKrullDim_closure_le_of_isOpen {S : Set X} (hS : IsOpen S) :
    topologicalKrullDim (closure S) ≤ topologicalKrullDim S := by
  show Order.krullDim _ ≤ _
  refine iSup_le fun L ↦ ?_
  let F := IrreducibleCloseds.map (Subtype.val : closure S → X) continuous_subtype_val
  have hF : StrictMono F := IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
  refine length_le_of_last_subset g hS (L.map F hF) ?_
  show (F L.last : Set X) ⊆ closure S
  rw [IrreducibleCloseds.coe_map]
  exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2) isClosed_closure

theorem topologicalKrullDim_closure_range_le {U P : Scheme.{0}} (j : U ⟶ P)
    [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [LocallyOfFiniteType g] :
    topologicalKrullDim ↥(closure (Set.range j.base)) ≤ topologicalKrullDim U := by
  have h := topologicalKrullDim_closure_le_of_isOpen g j.isOpenEmbedding.isOpen_range
  have e := j.isOpenEmbedding.isEmbedding.toHomeomorph
  rwa [← IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph] at h

end Geometry

end WeilConjectures.Etale.DimClosure


