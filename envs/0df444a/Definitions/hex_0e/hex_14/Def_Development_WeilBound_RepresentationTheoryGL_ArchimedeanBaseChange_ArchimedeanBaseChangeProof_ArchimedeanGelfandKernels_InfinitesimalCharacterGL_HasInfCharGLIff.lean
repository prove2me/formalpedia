-- Prove2me | Definitions.hex_0e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_HasInfCharGLIff
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_HasInfCharGLIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:47:38.838484+00:00
-- url     : https://prove2.me/theorems/0e148734-b6f5-57cd-98fa-658a83bad3b1
-- title:
--   Has Inf Char GLIff
-- statement:
--   Definitions and structural lemmas for Has Inf Char GLIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/HasInfCharGLIff.lean

import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_11.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_PChart
import Definitions.hex_5d.hex_02.Def_Development_WeilBound_CoreStatements_SatakeConjugation_CapEqQdet
import Definitions.hex_ae.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceElementsActByGelfandValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC Finset
namespace PositivityTheory.RgBcC.Bridge
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end PositivityTheory.RgBcC.Bridge


