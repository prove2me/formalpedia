-- Prove2me | Definitions.hex_e9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormDiagEqNormBdiag
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:22.587852+00:00
-- url     : https://prove2.me/theorems/e9370cc6-2632-5a9a-a7a8-3c4165520d51
-- title:
--   Norm Diag Eq Norm Bdiag
-- statement:
--   Definitions and structural lemmas for Norm Diag Eq Norm Bdiag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/NormDiagEqNormBdiag.lean

import Mathlib
import Definitions.hex_49.hex_54.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameEx
import Definitions.hex_43.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NormWcharEqNormBchar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open scoped Matrix
namespace GlobalTheory.BorelDiag
open GlobalTheory.FrameNormLie GlobalTheory.WeightLie
end GlobalTheory.BorelDiag


