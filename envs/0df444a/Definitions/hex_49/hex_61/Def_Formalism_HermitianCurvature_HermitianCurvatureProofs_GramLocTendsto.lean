-- Prove2me | Definitions.hex_49.hex_61.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocTendsto
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocTendsto
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-24T17:49:47.432068+00:00
-- url     : https://prove2.me/theorems/4961fb14-cd1f-43d9-a29e-7aa33bfd2b0c
-- title:
--   Gram Loc Tendsto
-- statement:
--   Definitions and structural lemmas for Gram Loc Tendsto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GramLocTendsto.lean

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Real NumberField
open scoped FourierTransform RealInnerProductSpace ComplexConjugate
namespace Formalism.FourierDecayAlt.P.PBB.K8
noncomputable section
def dw (c : ℂ) : ℝ := ((1 + ‖c‖) ^ 3)⁻¹
section setting
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
def Lm (g : ℕ) (l : ℂ) : ℂ := -(((2 / (g : ℝ) : ℝ)) : ℂ) * conj l
end setting
end
end Formalism.FourierDecayAlt.P.PBB.K8


