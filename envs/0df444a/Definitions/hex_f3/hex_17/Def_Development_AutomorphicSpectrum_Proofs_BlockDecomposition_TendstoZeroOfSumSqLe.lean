-- Prove2me | Definitions.hex_f3.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoZeroOfSumSqLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoZeroOfSumSqLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-30T15:51:33.017382+00:00
-- url     : https://prove2.me/theorems/f317cbdc-6794-591b-8428-a891eb9e223c
-- title:
--   Tendsto Zero Of Sum Sq Le
-- statement:
--   Definitions and structural lemmas for Tendsto Zero Of Sum Sq Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TendstoZeroOfSumSqLe.lean

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.Satake
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
end
end GlobalTheory.CompanionTheory.Satake


