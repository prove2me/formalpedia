-- Prove2me | Definitions.hex_7f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NabLeDelOfLocal
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_NabLeDelOfLocal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:30:29.298423+00:00
-- url     : https://prove2.me/theorems/7fdee975-9021-5ecf-98b8-f6c86fdcbb1c
-- title:
--   Nab Le Del Of Local
-- statement:
--   Definitions and structural lemmas for Nab Le Del Of Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NabLeDelOfLocal.lean

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ColPeriod.WeylLoc
open NumberField IsDedekindDomain MvPolynomial Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K]
end GlobalTheory.ColPeriod.WeylLoc


