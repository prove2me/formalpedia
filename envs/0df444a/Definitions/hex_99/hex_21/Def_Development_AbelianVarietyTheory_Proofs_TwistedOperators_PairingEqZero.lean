-- Prove2me | Definitions.hex_99.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingEqZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:55:54.095296+00:00
-- url     : https://prove2.me/theorems/99210658-0c87-5a39-a492-0fb6b9fa264d
-- title:
--   Pairing Eq Zero
-- statement:
--   Definitions and structural lemmas for Pairing Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PairingEqZero.lean

import Mathlib
import Definitions.hex_8a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSourceStatement
import Definitions.hex_c1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialIsoUnitaryPairStatement
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin)
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.Chain.RealIt.LocalFromCover
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LowerMembers
end GlobalTheory.LowerMembers
end


