-- Prove2me | Definitions.hex_6f.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PDPairPol
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_PDPairPol
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:08:00.613643+00:00
-- url     : https://prove2.me/theorems/6f23e8d9-afb1-5ce1-bd4f-d7c733ac7ab1
-- title:
--   PDPair Pol
-- statement:
--   Definitions and structural lemmas for PDPair Pol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LefschetzSigmaSums/PDPairPol.lean

import Mathlib
import Definitions.hex_6d.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LefschetzSigmaSums_HeckeTraceSemi
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderIsHopfOrderNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.LocalSmoothExtension
open Matrix NumberField Polynomial GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCx GlobalTheory.LKDef
open scoped TensorProduct Classical
namespace UpperTheory.Gal.LocalSmoothExtension
end UpperTheory.Gal.LocalSmoothExtension


