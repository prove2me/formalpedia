-- Prove2me | Definitions.hex_aa.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqHorizontalCycleIsBoundaryOfSlicesExact
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_PairSeqHorizontalCycleIsBoundaryOfSlicesExact
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:28:40.82183+00:00
-- url     : https://prove2.me/theorems/aa24f09c-a228-4a4f-bb54-2be840627d56
-- title:
--   Pair Seq Horizontal Cycle Is Boundary Of Slices Exact
-- statement:
--   Definitions and structural lemmas for Pair Seq Horizontal Cycle Is Boundary Of Slices Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/PairSeqHorizontalCycleIsBoundaryOfSlicesExact.lean

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace GlobalTheory.SeqCx
namespace DblRow
variable {V W : Type}
theorem pair_injective (w : List W) : Function.Injective (fun l : List V => (l, w)) :=
  fun _ _ h => (Prod.mk.inj h).1
def proj (w : List W) (x : List V × List W →₀ ℤ) : List V →₀ ℤ :=
  Finsupp.comapDomain (fun l : List V => (l, w)) x (pair_injective w).injOn
def incl (w : List W) : (List V →₀ ℤ) →ₗ[ℤ] (List V × List W →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (fun l : List V => (l, w))
end DblRow
open DblRow
end GlobalTheory.SeqCx
end
section
open GlobalTheory.SeqCx
end


