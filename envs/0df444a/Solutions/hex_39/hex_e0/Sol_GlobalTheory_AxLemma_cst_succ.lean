-- Prove2me | solution 1 for GlobalTheory.AxLemma.cst_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:46:13.040328+00:00
-- url     : https://prove2.me/submissions/848cfdad-c8d5-49a5-8eb4-005cdb8b8cf8

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AxLemma
theorem _root_.solution (k : ℕ) : cst (k + 1) = cst k * loss k := by
  unfold cst loss
  rw [← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  field_simp
  ring
end GlobalTheory.AxLemma
