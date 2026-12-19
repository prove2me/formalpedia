-- Prove2me | Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
-- name    : CVQKD_Purification_SeparableTensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:07:50.721364+00:00
-- url     : https://prove2.me/theorems/68e40fb8-9347-5dcb-a12a-9eac63c67fc9
-- title:
--   CVQKD definitions for Purification / SeparableTensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.SeparableTensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. A countable completed occupation tensor with a separable Hilbert Eve is separable. The proof uses dense finite-support vectors, not a dimension or rank bound on Eve. Specifically, it provides `eveSpace_separable` (1 declaration in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.SeparableTensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/SeparableTensor.lean#L15-L29

import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_2c.hex_5a.Def_CVQKD_TraceClass_Separable
import Mathlib.Topology.Algebra.Module.Basic

/-! A countable completed occupation tensor with a separable Hilbert Eve
is separable. The proof uses dense finite-support vectors, not a dimension
or rank bound on Eve. -/
noncomputable section
open scoped BigOperators Classical
open TopologicalSpace Filter
namespace CVQKD.Purification
variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [SeparableSpace E]

instance eveSpace_separable : SeparableSpace (EveSpace ι E) := by
  let s : Set (EveSpace ι E) := ⋃ i : ι,
    Set.range (lp.single (E := fun _ : ι => E) 2 i)
  have hs : IsSeparable s := .iUnion fun i =>
    isSeparable_range (lp.isometry_single (E := fun _ : ι => E) (p := 2) i).continuous
  have hd : Dense (Submodule.span ℂ s : Set (EveSpace ι E)) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (show (2 : ENNReal) ≠ ⊤ by norm_num) x)
    apply Eventually.of_forall
    intro t
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      (Set.mem_iUnion.mpr ⟨i, ⟨x i, rfl⟩⟩)
  apply isSeparable_univ_iff.mp
  rw [← hd.closure_eq]
  exact hs.span.closure

end CVQKD.Purification


