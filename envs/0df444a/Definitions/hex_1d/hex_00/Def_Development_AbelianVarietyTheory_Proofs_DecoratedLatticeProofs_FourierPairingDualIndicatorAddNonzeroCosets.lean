-- Prove2me | Definitions.hex_1d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingDualIndicatorAddNonzeroCosets
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingDualIndicatorAddNonzeroCosets
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:19:31.110785+00:00
-- url     : https://prove2.me/theorems/1d00b331-3530-5f84-baea-0112f61a4f30
-- title:
--   Fourier Pairing Dual Indicator Add Nonzero Cosets
-- statement:
--   Definitions and structural lemmas for Fourier Pairing Dual Indicator Add Nonzero Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingDualIndicatorAddNonzeroCosets.lean

import Mathlib
import Definitions.hex_13.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceMatrixOfIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix IsLocalRing
open GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd Lifts InDual)
namespace GlobalTheory.FinPl.Comm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type} [Fintype n]
end GlobalTheory.FinPl.Comm
namespace GlobalTheory.FinPl.Comm
end GlobalTheory.FinPl.Comm


