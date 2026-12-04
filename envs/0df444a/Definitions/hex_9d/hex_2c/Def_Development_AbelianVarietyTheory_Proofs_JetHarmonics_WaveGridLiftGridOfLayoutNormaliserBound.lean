-- Prove2me | Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveGridLiftGridOfLayoutNormaliserBound
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WaveGridLiftGridOfLayoutNormaliserBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:03:06.596571+00:00
-- url     : https://prove2.me/theorems/9d2c1ac8-a994-59dd-b822-28b2d8b133d0
-- title:
--   Wave Grid Lift Grid Of Layout Normaliser Bound
-- statement:
--   Definitions and structural lemmas for Wave Grid Lift Grid Of Layout Normaliser Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WaveGridLiftGridOfLayoutNormaliserBound.lean

import Mathlib
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.GridsFromLayout
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end
end GlobalTheory.GridsFromLayout


