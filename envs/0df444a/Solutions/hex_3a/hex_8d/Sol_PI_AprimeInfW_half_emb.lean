-- Prove2me | solution 1 for PI.AprimeInfW.half_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:06:00.7549+00:00
-- url     : https://prove2.me/submissions/98d6db99-6a1a-4638-8576-b3ab9201ef6c

import Mathlib
import Definitions.hex_5f.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridgeA
import Definitions.hex_be.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NuBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open scoped TensorProduct RealInnerProductSpace FourierTransform ComplexConjugate
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
namespace PI.AprimeInfW
theorem _root_.solution {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F) : v.embedding (1 / 2) = (1 / 2 : ℂ) := by
  rw [map_div₀, map_one, map_ofNat]
end PI.AprimeInfW
