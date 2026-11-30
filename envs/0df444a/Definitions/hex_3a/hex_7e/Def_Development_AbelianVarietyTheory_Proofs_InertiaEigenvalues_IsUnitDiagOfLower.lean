-- Prove2me | Definitions.hex_3a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDiagOfLower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDiagOfLower
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:09:18.016704+00:00
-- url     : https://prove2.me/theorems/3a7e7240-d597-4320-b75c-63485403a16f
-- title:
--   Is Unit Diag Of Lower
-- statement:
--   Definitions and structural lemmas for Is Unit Diag Of Lower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsUnitDiagOfLower.lean

import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IwahoriEigenvaluesOfNewton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
noncomputable section
namespace GlobalTheory.IwahoriRoots
open IsDedekindDomain
section Val
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {E : Type} [Field E]
  [Algebra O E] [IsFractionRing O E]
end Val
end GlobalTheory.IwahoriRoots


