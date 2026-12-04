-- Prove2me | Definitions.hex_1d.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreTranslatePreservesCuspSpace
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreTranslatePreservesCuspSpace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T09:46:11.802915+00:00
-- url     : https://prove2.me/theorems/1dabc0c8-71db-5e8c-a5d8-860897ff959e
-- title:
--   Split Centre Translate Preserves Cusp Space
-- statement:
--   Definitions and structural lemmas for Split Centre Translate Preserves Cusp Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitCentreTranslatePreservesCuspSpace.lean

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
namespace GlobalTheory.CompanionTheory.CuspFinGL.Transl
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CompanionTheory.CuspFinGL.Transl


