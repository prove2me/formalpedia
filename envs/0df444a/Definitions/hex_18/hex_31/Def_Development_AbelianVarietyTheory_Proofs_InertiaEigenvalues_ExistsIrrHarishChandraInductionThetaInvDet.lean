-- Prove2me | Definitions.hex_18.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrHarishChandraInductionThetaInvDet
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrrHarishChandraInductionThetaInvDet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:07:16.418405+00:00
-- url     : https://prove2.me/theorems/1831db25-0e59-5c86-b39b-c3f7ee0910d3
-- title:
--   Exists Irr Harish Chandra Induction Theta Inv Det
-- statement:
--   Definitions and structural lemmas for Exists Irr Harish Chandra Induction Theta Inv Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIrrHarishChandraInductionThetaInvDet.lean

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocity
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEq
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
namespace GlobalTheory.GLq.HCFrobWeight
open scoped Classical
section Reg
variable {H : Type} [Group H] [Fintype H]
end Reg
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.HCFrobWeight
namespace GlobalTheory.GLq.HCFrobWeight
open scoped Classical
end GlobalTheory.GLq.HCFrobWeight


