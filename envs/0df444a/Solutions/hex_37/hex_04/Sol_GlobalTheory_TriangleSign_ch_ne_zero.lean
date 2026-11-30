-- Prove2me | solution 1 for GlobalTheory.TriangleSign.ch_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:44:22.940651+00:00
-- url     : https://prove2.me/submissions/e5e8c907-be56-4478-86b3-daf0b7fd1f28

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumNormNeg
import Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSum
import Definitions.hex_eb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqNegOnePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.TriangleSign
namespace GlobalTheory.TriangleSign
theorem _root_.solution (D : D7) (s : ℂ) : ch D s ≠ 0 := Complex.exp_ne_zero _
end GlobalTheory.TriangleSign
