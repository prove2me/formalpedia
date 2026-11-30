-- Prove2me | Definitions.hex_ae.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityNormalizedBorelJacquetUn
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:23.844948+00:00
-- url     : https://prove2.me/theorems/ae53e479-d099-5232-aaee-daafb05a4afa
-- title:
--   Jordan Holder Multiplicity Normalized Borel Jacquet Un
-- statement:
--   Definitions and structural lemmas for Jordan Holder Multiplicity Normalized Borel Jacquet Un, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JordanHolderMultiplicityNormalizedBorelJacquetUn.lean

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents GlobalTheory.JHMult ValuativeRel
namespace GlobalTheory.SmGL.UnramFixed
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k} {n V : Type} [Fintype n] [DecidableEq n] [LinearOrder n] [AddCommGroup V] [Module ℂ V]
end GlobalTheory.SmGL.UnramFixed


