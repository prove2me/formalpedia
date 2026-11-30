-- Prove2me | Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:06:51.268495+00:00
-- url     : https://prove2.me/theorems/b4362274-90c1-5e69-8c6c-4a8a55694d73
-- title:
--   Eventually Eq Of Is Zeta Cont
-- statement:
--   Definitions and structural lemmas for Eventually Eq Of Is Zeta Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyEqOfIsZetaCont.lean

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
section ZetaNonvanishing₂
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}
end ZetaNonvanishing₂
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LiftPole
end


