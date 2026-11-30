-- Prove2me | Definitions.hex_40.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAutCentre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAutCentre
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:38.208212+00:00
-- url     : https://prove2.me/theorems/400ea010-e350-50b2-b5fb-40ed1d4413b6
-- title:
--   Exists Aut Centre
-- statement:
--   Definitions and structural lemmas for Exists Aut Centre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAutCentre.lean

import Mathlib
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeGal
namespace GlobalTheory.ThmAMove
section Val
variable {K : Type} [Field K] (A : ValuationSubring K)
variable {L : Type} [Field L] [NumberField L]
end Val
end GlobalTheory.ThmAMove


