-- Prove2me | Definitions.hex_55.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:39.740899+00:00
-- url     : https://prove2.me/theorems/55a3473e-0319-5d8d-ba6d-be658a0294e9
-- title:
--   Iwasawa Region Measure Bound
-- statement:
--   Definitions and structural lemmas for Iwasawa Region Measure Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaRegionMeasureBound.lean

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.IwasawaShell
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable (F) in

def Q (j : ℤ) : Set (GL (Fin 2) F) :=
  {g | ∃ y : F, (modulus y : ℝ) ≤ (residueCard F : ℝ) ^ j ∧
    ∃ κ ∈ GLnLocal.integralGL F 2, g = Ad3.uni2 y * κ}
end GlobalTheory.CompanionTheory.IwasawaShell


