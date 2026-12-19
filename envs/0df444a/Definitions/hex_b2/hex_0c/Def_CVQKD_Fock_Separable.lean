-- Prove2me | Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
-- name    : CVQKD_Fock_Separable
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:30.170584+00:00
-- url     : https://prove2.me/theorems/b20ce8ff-c399-5f76-a98b-3b102ea9f4bb
-- title:
--   CVQKD definitions for Fock / Separable
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Separable` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual norm-topology separability of the countable occupation Fock space. Specifically, it provides `separableSpace`, `separableSpace_of_countable_hilbertBasis` (2 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Separable` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Separable.lean#L10-L19

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.Module.Basic

/-! Actual norm-topology separability of the countable occupation Fock space. -/
noncomputable section
open TopologicalSpace
namespace CVQKD.Fock

theorem separableSpace_of_countable_hilbertBasis {ι H : Type*} [Countable ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) :
    SeparableSpace H := by
  apply isSeparable_univ_iff.mp
  have hs := ((Set.countable_range b).isSeparable.span (R := ℂ)).closure
  simpa only [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] using hs

instance separableSpace {M : Type*} [Countable M] : SeparableSpace (Space M) :=
  separableSpace_of_countable_hilbertBasis
    (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (Space M)))

end CVQKD.Fock


