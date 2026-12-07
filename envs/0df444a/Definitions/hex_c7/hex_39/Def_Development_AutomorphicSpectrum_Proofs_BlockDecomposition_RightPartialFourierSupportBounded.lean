-- Prove2me | Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightPartialFourierSupportBounded
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:08.024075+00:00
-- url     : https://prove2.me/theorems/c739930b-d3d3-594d-a21c-3754b1035dc4
-- title:
--   Right Partial Fourier Support Bounded
-- statement:
--   Definitions and structural lemmas for Right Partial Fourier Support Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RightPartialFourierSupportBounded.lean

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_c9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PartialFourierInversion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open scoped Topology
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp
section S
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end S
section D
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end D
end GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Supp


