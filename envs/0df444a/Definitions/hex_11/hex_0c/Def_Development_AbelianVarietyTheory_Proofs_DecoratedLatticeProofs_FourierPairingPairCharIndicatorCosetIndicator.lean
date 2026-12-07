-- Prove2me | Definitions.hex_11.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicator
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierPairingPairCharIndicatorCosetIndicator
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:17:33.681896+00:00
-- url     : https://prove2.me/theorems/110cf3d1-14f4-582f-b502-825d92323a18
-- title:
--   Fourier Pairing Pair Char Indicator Coset Indicator
-- statement:
--   Definitions and structural lemmas for Fourier Pairing Pair Char Indicator Coset Indicator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierPairingPairCharIndicatorCosetIndicator.lean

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
open MeasureTheory ValuativeRel Matrix IsLocalRing GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (cosetInd mainDatum Lifts InDual)
open GlobalTheory.FinPl.Comm (fpair)
namespace GlobalTheory.FinPl.CosetPairing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : Type} [Fintype n]
variable {χ : AddChar k Circle} (hχ : HasConductor χ 1) {e : k}
end GlobalTheory.FinPl.CosetPairing
end


