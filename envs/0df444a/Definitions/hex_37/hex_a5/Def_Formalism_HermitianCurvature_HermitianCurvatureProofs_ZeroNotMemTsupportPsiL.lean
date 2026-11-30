-- Prove2me | Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:44:56.968388+00:00
-- url     : https://prove2.me/theorems/37a5eb72-d8b0-5b02-a585-12e6f52f84fb
-- title:
--   Zero Not Mem Tsupport Psi L
-- statement:
--   Definitions and structural lemmas for Zero Not Mem Tsupport Psi L, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ZeroNotMemTsupportPsiL.lean

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerB
section LogBump
def bumpR : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
def psiL (n : ℕ) (c : ℂ) : ℝ := if c = 0 then 0 else bumpR (Real.log ‖c‖ / ((n : ℝ) + 1))
end LogBump
end Formalism.FourierDecayAlt.P5.HerB


