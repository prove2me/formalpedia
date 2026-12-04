-- Prove2me | Definitions.hex_4e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChange
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRepOfFrobeniusFixedFrameChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:05:46.890427+00:00
-- url     : https://prove2.me/theorems/4ef5b14b-172c-5bdd-8c31-75ec0a46c9ad
-- title:
--   Exists Rep Of Frobenius Fixed Frame Change
-- statement:
--   Definitions and structural lemmas for Exists Rep Of Frobenius Fixed Frame Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRepOfFrobeniusFixedFrameChange.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_17.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicAdmissibleSemistable
import Definitions.hex_3d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedOfFrobeniusIterateFixedFilZeroStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
namespace GlobalTheory.PMon.FrameChange
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
end GlobalTheory.PMon.FrameChange
namespace GlobalTheory.PMon
end GlobalTheory.PMon


