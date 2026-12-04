-- Prove2me | Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:55:55.715523+00:00
-- url     : https://prove2.me/theorems/ff80aeca-6f95-5bc6-aa06-a21fe1d145ad
-- title:
--   Unr PDifferentiable
-- statement:
--   Definitions and structural lemmas for Unr PDifferentiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/UnrPDifferentiable.lean

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.SiegelWeilFormula.Gen.W
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix
def unrP (n M : ℕ) (e : ℤˣ) (q : ℕ) (z : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - ((e : ℤ) : ℂ) ^ (M + (i : ℕ)) * (q : ℂ) ^ (-(2 * z + n - (i : ℕ))))
end PositivityTheory.SiegelWeilFormula.Gen.W
end


