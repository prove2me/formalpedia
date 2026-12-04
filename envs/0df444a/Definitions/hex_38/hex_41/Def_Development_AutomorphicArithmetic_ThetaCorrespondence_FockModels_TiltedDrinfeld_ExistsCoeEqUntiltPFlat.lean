-- Prove2me | Definitions.hex_38.hex_41.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsCoeEqUntiltPFlat
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_ExistsCoeEqUntiltPFlat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:50:51.956736+00:00
-- url     : https://prove2.me/theorems/3841f763-792c-5fb1-879f-b3e4f2632cca
-- title:
--   Exists Coe Eq Untilt PFlat
-- statement:
--   Definitions and structural lemmas for Exists Coe Eq Untilt PFlat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/TiltedDrinfeld/ExistsCoeEqUntiltPFlat.lean

import Definitions.hex_ef.hex_45.Def_Development_WeilBound_RepresentationTheoryGL_PeriodRingBases_PeriodRingUnits_DieudonneManinBasisModification
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace period_ring_base
open Formalism.Per6 hiding σB aB
open GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst PfDRPst Matrix
section cont
variable {l : ℕ} [Fact l.Prime]
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)
end cont
end period_ring_base


