-- Prove2me | Definitions.hex_8c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTracePowRestrictNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTracePowRestrictNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:43:57.829373+00:00
-- url     : https://prove2.me/theorems/8c30341f-4015-5b1e-9d8a-fdded62d6ca3
-- title:
--   Exists Trace Pow Restrict Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Trace Pow Restrict Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTracePowRestrictNeZero.lean

import Mathlib
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.GLDoubling
namespace GlobalTheory.IwahoriUnit
section Gen
variable {G : Type} [Group G]
def cosets (I : Subgroup G) (x : G) : Set (G ⧸ I) :=
  (QuotientGroup.mk : G → G ⧸ I) '' DoubleCoset.doubleCoset x I I
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
end Gen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
end GlobalTheory.IwahoriUnit


