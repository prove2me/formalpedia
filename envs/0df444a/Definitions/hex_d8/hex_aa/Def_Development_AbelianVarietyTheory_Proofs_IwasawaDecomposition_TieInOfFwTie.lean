-- Prove2me | Definitions.hex_d8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TieInOfFwTie
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TieInOfFwTie
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T00:10:39.048891+00:00
-- url     : https://prove2.me/theorems/d8aa91c6-a3e2-5578-926b-4b8a4547f18b
-- title:
--   Tie In Of Fw Tie
-- statement:
--   Definitions and structural lemmas for Tie In Of Fw Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TieInOfFwTie.lean

import Mathlib
import Definitions.hex_a0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MovedFiniteDatumFourierExpansionChainless
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace GlobalTheory.OneMapRefObj
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.IndefR.Links Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.OneMapRefObj


