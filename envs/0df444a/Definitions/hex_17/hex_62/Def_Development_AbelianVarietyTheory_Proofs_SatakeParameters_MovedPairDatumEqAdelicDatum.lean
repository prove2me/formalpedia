-- Prove2me | Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedPairDatumEqAdelicDatum
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedPairDatumEqAdelicDatum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T21:45:46.268486+00:00
-- url     : https://prove2.me/theorems/1762479c-2f0d-5e8b-bb36-66761530dd3a
-- title:
--   Moved Pair Datum Eq Adelic Datum
-- statement:
--   Definitions and structural lemmas for Moved Pair Datum Eq Adelic Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MovedPairDatumEqAdelicDatum.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwV
end


