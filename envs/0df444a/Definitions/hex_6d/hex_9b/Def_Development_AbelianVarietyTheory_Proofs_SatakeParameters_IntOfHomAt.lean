-- Prove2me | Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:36:37.87679+00:00
-- url     : https://prove2.me/theorems/6d9b4df2-2b9a-5ee9-92dc-f398624e3013
-- title:
--   Int Of Hom At
-- statement:
--   Definitions and structural lemmas for Int Of Hom At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntOfHomAt.lean

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
open GlobalTheory.GO.ChRoot GlobalTheory.TopStep
namespace GlobalTheory.ColPeriod.EntQ
section Val
variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
end Val
section Supp
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
end Supp
end GlobalTheory.ColPeriod.EntQ


