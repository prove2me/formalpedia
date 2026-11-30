-- Prove2me | Definitions.hex_6a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates
-- name    : Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:54.792133+00:00
-- url     : https://prove2.me/theorems/6a869a2c-249a-5e19-b597-542246c1491a
-- title:
--   Span Base Change Coordinates
-- statement:
--   Definitions and structural lemmas for Span Base Change Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SpanBaseChangeCoordinates.lean

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GroundTheory.Heights₂.Heights GlobalTheory.CompanionTheory.Ar.Lines Matrix
open scoped ComplexOrder nonZeroDivisors
namespace GlobalTheory.CompanionTheory.Ar.Lines.Lift
open ComplexAt
noncomputable section
variable {L : Type} [Field L] [NumberField L] {K : Type} [Field K] [NumberField K] [Algebra L K]
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]
end
end GlobalTheory.CompanionTheory.Ar.Lines.Lift


