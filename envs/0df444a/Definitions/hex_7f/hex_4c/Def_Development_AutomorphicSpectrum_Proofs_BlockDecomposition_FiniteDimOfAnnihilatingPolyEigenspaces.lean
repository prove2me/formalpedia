-- Prove2me | Definitions.hex_7f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimOfAnnihilatingPolyEigenspaces
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimOfAnnihilatingPolyEigenspaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:03:49.43049+00:00
-- url     : https://prove2.me/theorems/7f4c5697-e8e9-54b8-9e55-b2731b6ae2a0
-- title:
--   Finite Dim Of Annihilating Poly Eigenspaces
-- statement:
--   Definitions and structural lemmas for Finite Dim Of Annihilating Poly Eigenspaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimOfAnnihilatingPolyEigenspaces.lean

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
namespace GlobalTheory.CompanionTheory.LinAlg
open Polynomial
end GlobalTheory.CompanionTheory.LinAlg


