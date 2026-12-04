-- Prove2me | Definitions.hex_56.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFactorsOfMonic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFactorsOfMonic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:28:41.836471+00:00
-- url     : https://prove2.me/theorems/56b678ef-6ee3-5a86-87ae-9df77c81540a
-- title:
--   Prod Factors Of Monic
-- statement:
--   Definitions and structural lemmas for Prod Factors Of Monic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdFactorsOfMonic.lean

import Mathlib
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq
open scoped Classical
namespace GlobalTheory.GreenSeries
section Generic
open GlobalTheory.BadShare GlobalTheory.BadShare.Basic
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
def levGen (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (hN : 0 < N) : Lev g N := ⟨false, 0, 0, by omega, ψ, hψ, fun _ => 1⟩
end Generic
end GlobalTheory.GreenSeries


