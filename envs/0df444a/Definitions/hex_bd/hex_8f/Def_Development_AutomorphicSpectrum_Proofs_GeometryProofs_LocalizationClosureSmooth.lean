-- Prove2me | Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmooth
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureSmooth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:34:26.468855+00:00
-- url     : https://prove2.me/theorems/bd8fc933-0fd5-4e1d-8d9a-5ba3c66006c1
-- title:
--   Localization Closure Smooth
-- statement:
--   Definitions and structural lemmas for Localization Closure Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationClosureSmooth.lean

import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
def evalSub {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ι : Type} (R : Subring Ω) (v : ι → K) :
    MvPolynomial ι R →+* K :=
  MvPolynomial.eval₂Hom ((algebraMap Ω K).comp R.subtype) v
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell


