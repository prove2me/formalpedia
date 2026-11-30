-- Prove2me | Definitions.hex_91.hex_38.Def_Formalism_GaussJetBounds_GaussJetProofs_TheoremAOneMonomialLogLoss
-- name    : Formalism_GaussJetBounds_GaussJetProofs_TheoremAOneMonomialLogLoss
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T21:48:32.698844+00:00
-- url     : https://prove2.me/theorems/9138a56e-7a2b-455f-9a56-4761c47544d0
-- title:
--   Theorem AOne Monomial Log Loss
-- statement:
--   Definitions and structural lemmas for Theorem AOne Monomial Log Loss, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/GaussJetProofs/TheoremAOneMonomialLogLoss.lean

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_81.hex_f7.Def_Formalism_GaussJetBounds_StatementG
import Definitions.hex_91.hex_aa.Def_Formalism_GaussJetBounds_GaussJetProofs_ThmAJet
import Definitions.hex_01.hex_e7.Def_Formalism_GaussJetBounds_GaussJetProofs_LemmaRA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
namespace Formalism.DworkPowerSeriesWeights
open Formalism.IncomingBounds
end Formalism.DworkPowerSeriesWeights


