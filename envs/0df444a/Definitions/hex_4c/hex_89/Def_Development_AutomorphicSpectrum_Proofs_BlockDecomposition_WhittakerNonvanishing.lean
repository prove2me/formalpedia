-- Prove2me | Definitions.hex_4c.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNonvanishing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:24.863516+00:00
-- url     : https://prove2.me/theorems/4c893ba0-5a19-56f5-bdb1-337d84cd3325
-- title:
--   Whittaker Nonvanishing
-- statement:
--   Definitions and structural lemmas for Whittaker Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerNonvanishing.lean

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.WhNe
section Plane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
def unitSet (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : Set F :=
  Units.val '' (unitFiltrationUnits F n : Set Fˣ)
end Plane
section Main
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end Main
end GlobalTheory.CompanionTheory.WhNe


