-- Prove2me | solution 1 for GlobalTheory.TriangleRows.IC_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:51:41.571383+00:00
-- url     : https://prove2.me/submissions/b71630b6-904e-4217-a5aa-ff95c4c95c33

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_ac.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorCmDifferentIdealScaledStatement
import Definitions.hex_33.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLatticeStatement
import Definitions.hex_c6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleDiagonalDataOfSelfDualNeighbourTriple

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
open GlobalTheory GlobalTheory.TriangleRows
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {n : ℕ}
namespace GlobalTheory.TriangleRows
theorem _root_.solution {L L' : Lat D n} (h : L ≤ L') : IC D cc L ≤ IC D cc L' :=
  Submodule.span_mono fun _ ⟨t, ht, y, hy, e⟩ => ⟨t, ht, y, h hy, e⟩
end GlobalTheory.TriangleRows
