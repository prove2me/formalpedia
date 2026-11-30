-- Prove2me | Definitions.hex_a3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentMulMirabolicDetAverageEqZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:22:19.5652+00:00
-- url     : https://prove2.me/theorems/a35021bc-d96e-4e2b-8c0b-481d2a0baf03
-- title:
--   Central Idempotent Mul Mirabolic Det Average Eq Zero
-- statement:
--   Definitions and structural lemmas for Central Idempotent Mul Mirabolic Det Average Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralIdempotentMulMirabolicDetAverageEqZero.lean

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_e6.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
noncomputable section
namespace GlobalTheory.MirAvg.Kill
variable {G : Type} [Group G] [Fintype G]
def avg (P : G → Prop) [DecidablePred P] (χ : G →* ℂ) : MonoidAlgebra ℂ G :=
  ∑ h : G, MonoidAlgebra.single h (if P h then χ h else 0)
end GlobalTheory.MirAvg.Kill
namespace GlobalTheory.MirAvg
end GlobalTheory.MirAvg


