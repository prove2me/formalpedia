-- Prove2me | Definitions.hex_48.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHalfIsotropicPartsAddSelfEqTrace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHalfIsotropicPartsAddSelfEqTrace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:04:51.543587+00:00
-- url     : https://prove2.me/theorems/48380eac-1490-5c92-95a3-3e87db3388e8
-- title:
--   Symplectic Half Isotropic Parts Add Self Eq Trace
-- statement:
--   Definitions and structural lemmas for Symplectic Half Isotropic Parts Add Self Eq Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticHalfIsotropicPartsAddSelfEqTrace.lean

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IsoPartPairing
open GlobalTheory.MixModel
end GlobalTheory.IsoPartPairing


