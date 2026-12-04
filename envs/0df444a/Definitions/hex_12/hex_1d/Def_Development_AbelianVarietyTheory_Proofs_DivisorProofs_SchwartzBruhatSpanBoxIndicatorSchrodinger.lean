-- Prove2me | Definitions.hex_12.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSpanBoxIndicatorSchrodinger
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSpanBoxIndicatorSchrodinger
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:30:13.871862+00:00
-- url     : https://prove2.me/theorems/121de2e1-ce6f-5406-9cb4-8dea3eb12c93
-- title:
--   Schwartz Bruhat Span Box Indicator Schrodinger
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Span Box Indicator Schrodinger, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatSpanBoxIndicatorSchrodinger.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped GlobalTheory.VacAny
open Filter Topology
namespace GlobalTheory.SchrBox
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
end GlobalTheory.SchrBox


