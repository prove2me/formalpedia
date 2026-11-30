-- Prove2me | Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLeftInverseOfPhiModuleExactTriple
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralLeftInverseOfPhiModuleExactTriple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:50:07.502306+00:00
-- url     : https://prove2.me/theorems/31dfe85e-f10b-44de-a0c8-de4b524360cf
-- title:
--   Exists Integral Left Inverse Of Phi Module Exact Triple
-- statement:
--   Definitions and structural lemmas for Exists Integral Left Inverse Of Phi Module Exact Triple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralLeftInverseOfPhiModuleExactTriple.lean

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Matrix
namespace GlobalTheory.BK.IntegralLeftInverseExactTriple
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
end GlobalTheory.BK.IntegralLeftInverseExactTriple
namespace GlobalTheory.BK
end GlobalTheory.BK


