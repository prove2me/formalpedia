-- Prove2me | Definitions.hex_72.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsConjugateExists
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsConjugateExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:04:11.919475+00:00
-- url     : https://prove2.me/theorems/72af07d6-ed48-57cd-aa2a-6595c89215ff
-- title:
--   Log Periods Conjugate Exists
-- statement:
--   Definitions and structural lemmas for Log Periods Conjugate Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodsConjugateExists.lean

import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_53.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConjugateLogPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.LogPer
open GroundTheory.Heights₂.Heights.Regular
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]
end GlobalTheory.CompanionTheory.Ar.Flat.LogPer


