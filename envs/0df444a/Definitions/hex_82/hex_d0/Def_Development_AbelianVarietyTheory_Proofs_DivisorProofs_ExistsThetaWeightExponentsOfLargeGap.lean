-- Prove2me | Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaWeightExponentsOfLargeGap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaWeightExponentsOfLargeGap
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:19:50.835774+00:00
-- url     : https://prove2.me/theorems/82d04a52-20dd-5f3c-978b-ea02ba5ab729
-- title:
--   Exists Theta Weight Exponents Of Large Gap
-- statement:
--   Definitions and structural lemmas for Exists Theta Weight Exponents Of Large Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaWeightExponentsOfLargeGap.lean

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.AllWt (Psi wtOf)
namespace GlobalTheory.ThetaWtGap
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
end GlobalTheory.ThetaWtGap


