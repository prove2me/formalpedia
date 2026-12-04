-- Prove2me | Definitions.hex_47.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegrandEqOnPiece
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegrandEqOnPiece
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T17:06:38.764596+00:00
-- url     : https://prove2.me/theorems/47db7605-22da-5480-a265-8039d0cea1a7
-- title:
--   Integrand Eq On Piece
-- statement:
--   Definitions and structural lemmas for Integrand Eq On Piece, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegrandEqOnPiece.lean

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_e6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDetStatement
import Definitions.hex_b8.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LocalFieldUniformizerNormPropertiesStatement
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_9f.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IwasawaDecompositionUpperTriangular
import Definitions.hex_2e.hex_cb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SphericalZetaCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
namespace GlobalTheory.CompanionTheory.ZetaSph
def piece {F : Type} [Field F] (O : Subring F) (nrm : AbsoluteValue F ℝ) (q : ℕ) {c : ℕ} (e : Fin c → ℕ) :
    Set (GL (Fin c) F) :=
  {g : GL (Fin c) F | g ∈ Mint O c ∧ ∃ b : GL (Fin c) F, (b : Matrix (Fin c) (Fin c) F).BlockTriangular id ∧
    (∀ i, nrm ((b : Matrix (Fin c) (Fin c) F) i i) = (q : ℝ) ^ (-(e i : ℤ))) ∧ ∃ k ∈ GLint O c, g = b * k}
noncomputable def pieceVal {c : ℕ} (q : ℕ) (α : Fin c → ℂ) (σ : ℝ) (e : Fin c → ℕ) : ℂ :=
  ∏ i : Fin c, (α i ^ e i *
    (((q : ℝ) ^ (-(e i : ℝ) * (((c : ℝ) - 1) / 2 - ((i : ℕ) : ℝ) + σ)) : ℝ) : ℂ))
end GlobalTheory.CompanionTheory.ZetaSph


