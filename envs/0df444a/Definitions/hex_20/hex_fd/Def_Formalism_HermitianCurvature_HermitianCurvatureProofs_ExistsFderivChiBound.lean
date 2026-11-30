-- Prove2me | Definitions.hex_20.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsFderivChiBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:21:01.364975+00:00
-- url     : https://prove2.me/theorems/20fd5353-b65c-5d36-abad-ae366d7bc083
-- title:
--   Exists Fderiv Chi Bound
-- statement:
--   Definitions and structural lemmas for Exists Fderiv Chi Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsFderivChiBound.lean

import Definitions.hex_ab.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntUv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P5.HerB
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Bump
def bump0 : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
def chi (w : ℂ) : ℂ := ((bump0 w : ℝ) : ℂ)
def chin (n : ℕ) (w : ℂ) : ℂ := chi (((n : ℝ) + 1)⁻¹ • w)
end Bump
end Formalism.FourierDecayAlt.P5.HerB


