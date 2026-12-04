-- Prove2me | Definitions.hex_8f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocAtOfIsLocElt
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocAtOfIsLocElt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:07:30.723144+00:00
-- url     : https://prove2.me/theorems/8f360733-153e-5495-b30e-0d6fca2e0d3c
-- title:
--   Loc At Of Is Loc Elt
-- statement:
--   Definitions and structural lemmas for Loc At Of Is Loc Elt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocAtOfIsLocElt.lean

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions IsDedekindDomain NumberField
noncomputable section
namespace GlobalTheory.LocEltLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.LocEltLocal


