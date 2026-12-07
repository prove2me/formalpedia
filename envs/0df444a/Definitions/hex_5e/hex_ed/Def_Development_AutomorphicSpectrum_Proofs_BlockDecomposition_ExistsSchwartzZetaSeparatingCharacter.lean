-- Prove2me | Definitions.hex_5e.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSchwartzZetaSeparatingCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:54.329079+00:00
-- url     : https://prove2.me/theorems/5eed3afa-5c76-562f-969a-804f472ec126
-- title:
--   Exists Schwartz Zeta Separating Character
-- statement:
--   Definitions and structural lemmas for Exists Schwartz Zeta Separating Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsSchwartzZetaSeparatingCharacter.lean

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.GaussLam.TestFn
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def coset (V : Set Fˣ) (a : Fˣ) : Set Fˣ := (fun u => a⁻¹ * u) ⁻¹' V
def ind (V : Set Fˣ) (a : Fˣ) : F → ℂ := (Units.val '' coset V a).indicator fun _ => 1
variable [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.GaussLam.TestFn


