-- Prove2me | Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T18:25:49.797786+00:00
-- url     : https://prove2.me/theorems/19f34d61-e869-5824-ac20-52dcdc0bfdee
-- title:
--   Is RBasis Of Loc Basis
-- statement:
--   Definitions and structural lemmas for Is RBasis Of Loc Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsRBasisOfLocBasis.lean

import Mathlib
import Definitions.hex_41.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
noncomputable section
namespace GlobalTheory.JetTieCompare
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetEntries (IsRBasis)
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.JetTieCompare


