-- Prove2me | Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:56:39.864053+00:00
-- url     : https://prove2.me/theorems/3e6ec939-262b-54db-a1e3-131d22029fcb
-- title:
--   Norm CDZPsi CLe
-- statement:
--   Definitions and structural lemmas for Norm CDZPsi CLe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormCDZPsiCLe.lean

import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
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
section Lim
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
end Lim
section Main
def psiC (n : ℕ) (c : ℂ) : ℂ := ((psiL n c : ℝ) : ℂ)
end Main
end Formalism.FourierDecayAlt.P5.HerB


