-- Prove2me | Definitions.hex_a9.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFormsFiniteGLOfGenFin
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AutomorphicFormsFiniteGLOfGenFin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:49:33.057796+00:00
-- url     : https://prove2.me/theorems/a9e38331-6099-550e-b183-d4301517c3fc
-- title:
--   Automorphic Forms Finite GLOf Gen Fin
-- statement:
--   Definitions and structural lemmas for Automorphic Forms Finite GLOf Gen Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AutomorphicFormsFiniteGLOfGenFin.lean

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
namespace GlobalTheory.CompanionTheory.HCFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.CompanionTheory.HCFin


