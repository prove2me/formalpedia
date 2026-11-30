-- Prove2me | Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
-- name    : GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:15:49.34612+00:00
-- url     : https://prove2.me/theorems/83750c3d-3d84-5ff2-85e4-49510108b723
-- title:
--   Reconstruction
-- statement:
--   Definitions and structural lemmas for Reconstruction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/DefiniteClassNumber/Reconstruction.lean

import Mathlib
import Definitions.hex_25.hex_ff.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_IsIntegralVecCoordsOfRatCoordsSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GroundTheory.Automorphic
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
section Sums
variable {H : Matrix ι ι E}
end Sums
def basisOfCard {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    {n : Type*} [Fintype n] {v : n → M} (hli : LinearIndependent k v)
    (hcard : Fintype.card n = finrank k M) : Basis n k M :=
  Basis.mk hli (by
    have h1 := (linearIndependent_iff_card_eq_finrank_span.1 hli)
    refine (Submodule.eq_top_of_finrank_eq ?_).ge
    rw [← hcard, h1]
    rfl)
section Reconstruct
variable {H : Matrix ι ι E}
end Reconstruct
end GroundTheory.Automorphic


