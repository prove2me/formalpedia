-- Prove2me | Definitions.hex_cf.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionSquareIdentity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:42:27.586468+00:00
-- url     : https://prove2.me/theorems/cfb71bfe-0690-5c4d-8425-f683c258ced6
-- title:
--   Partial Fraction Square Identity
-- statement:
--   Definitions and structural lemmas for Partial Fraction Square Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFractionSquareIdentity.lean

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionDiagonalIdentityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
namespace GlobalTheory.CompanionTheory.RgHeFrame
open Polynomial
variable {m : ℕ}
noncomputable def pfPoly (x : ℝ) (r d' : Fin m → ℝ) : ℝ[X] :=
  (X - C x) * ∏ j, (X - C (d' j)) + ∑ j, C (r j) * ∏ k ∈ univ.erase j, (X - C (d' k))
end GlobalTheory.CompanionTheory.RgHeFrame


