-- Prove2me | Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:18:39.035316+00:00
-- url     : https://prove2.me/theorems/eb739f83-45cf-5cc1-a615-97ddca363be3
-- title:
--   Inert Thin
-- statement:
--   Definitions and structural lemmas for Inert Thin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/LyingOverPrimes/InertThin.lean

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
namespace PositivityTheory.Rg.BcB.Desc.IT
section Gen
variable {K : Type} [Field K] [NumberField K]
end Gen
section CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end CM
end PositivityTheory.Rg.BcB.Desc.IT
namespace PositivityTheory.Rg.BcB.Desc
end PositivityTheory.Rg.BcB.Desc


