-- Prove2me | Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:34:42.617318+00:00
-- url     : https://prove2.me/theorems/27cb413b-f649-546b-b1cc-3eb6dd3e0da5
-- title:
--   Exists Is Unr M
-- statement:
--   Definitions and structural lemmas for Exists Is Unr M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsUnrM.lean

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRepEqBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
namespace GlobalTheory.SphCyclic
variable {L : Type} [Field L] [NumberField L] {P : HeightOneSpectrum (𝓞 L)}
end GlobalTheory.SphCyclic


