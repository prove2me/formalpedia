-- Prove2me | solution 1 for GlobalTheory.WeilCorr.entries_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:23:53.41018+00:00
-- url     : https://prove2.me/submissions/5e5e906c-2ce5-4283-8f84-9df37f0fe672

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_0c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLattice
import Definitions.hex_09.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRationalPointOfMemMovedThetaLattice
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_b3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsThetaLatticeCorrespondenceWeilOperator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.WeilCorr
open GlobalTheory.NormSum.MovedTheta
variable {R : Type} [CommRing R] {I : AddSubgroup R} {a b : ℕ} {A B A' B' : Matrix (Fin a) (Fin b) R}
namespace GlobalTheory.WeilCorr
theorem _root_.solution (h : ∀ i j, (A - B) i j ∈ I) (h' : ∀ i j, B i j ∈ I) (i : Fin a) (j : Fin b) : A i j ∈ I := by
  have := add_mem (h i j) (h' i j)
  rwa [Matrix.sub_apply, sub_add_cancel] at this
end GlobalTheory.WeilCorr
