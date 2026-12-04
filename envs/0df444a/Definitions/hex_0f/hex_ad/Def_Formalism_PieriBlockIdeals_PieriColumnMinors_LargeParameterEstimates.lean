-- Prove2me | Definitions.hex_0f.hex_ad.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
-- name    : Formalism_PieriBlockIdeals_PieriColumnMinors_LargeParameterEstimates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:40:33.643545+00:00
-- url     : https://prove2.me/theorems/0fada722-62c5-57c7-b692-3a61e993bfa2
-- title:
--   Large Parameter Estimates
-- statement:
--   Definitions and structural lemmas for Large Parameter Estimates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LargeParameterEstimates.lean

import Definitions.hex_e1.hex_fc.Def_Formalism_PieriBlockIdeals_TailInequalityEventually
import Definitions.hex_c7.hex_c2.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ParameterBounds
import Definitions.hex_21.hex_bb.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.CohomologicalDescent.LargeParameterEstimates
open Classical
open Formalism.CohomologicalDescent.LogSmallConstantBounds
structure ParameterBounds (P : Par) (X' A : ℝ) : Prop where
  b_pos : 0 < P.b
  X_pos : 0 < X'
  A_ge : 1 ≤ A
  x_ge : 5 ≤ P.x
  L_ge : 4 ≤ P.L
  n1 : (1 : ℝ) ≤ P.n
  m2 : (2 : ℝ) ≤ P.m
  nA : (P.n : ℝ) ≤ A
  kA : (P.k : ℝ) ≤ A
  fA : (P.f : ℝ) ≤ A
  tA : (P.t : ℝ) ≤ A
  t1 : (1 : ℝ) ≤ P.t
  Nr2 : (P.Nr : ℝ) ≤ 2 * P.t
  f2n : (P.f : ℝ) = 2 * P.n
  S1 : 1 ≤ P.S
  tη : (P.t : ℝ) ≤ P.η
end Formalism.CohomologicalDescent.LargeParameterEstimates


