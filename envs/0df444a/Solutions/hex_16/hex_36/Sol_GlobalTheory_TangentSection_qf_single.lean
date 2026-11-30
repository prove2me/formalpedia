-- Prove2me | solution 1 for GlobalTheory.TangentSection.qf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:02.575996+00:00
-- url     : https://prove2.me/submissions/4549b1a4-c172-478f-88d4-b5342eee3f51

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_7c.hex_23.Thm_GlobalTheory_CompactDualQuot_qf_eq_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentSection
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot GlobalTheory.QuadricSection
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.TangentSection
theorem _root_.solution (k : Fin P ⊕ Fin Q) : qf (Pi.single k 1 : Sp P Q) = sg k := by
  rw [qf_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp
end GlobalTheory.TangentSection
