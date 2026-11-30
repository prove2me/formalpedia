-- Prove2me | solution 1 for GlobalTheory.TangentSection.measurable_tanMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:54:13.398098+00:00
-- url     : https://prove2.me/submissions/f5e72cd6-c5ab-4c7e-91bb-3ade058d7cf2

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_c7.hex_72.Thm_GlobalTheory_QuadricSection_measurable_qf
import Theorems.hex_ab.hex_93.Thm_GlobalTheory_QuadricSection_measurable_qrefl
import Theorems.hex_b9.hex_40.Thm_GlobalTheory_QuadricSection_measurable_sectMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TangentSection
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
  GlobalTheory.CompactDualQuot GlobalTheory.QuadricSection
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.TangentSection
theorem _root_.solution (k i j : Fin P ⊕ Fin Q) : Measurable fun y => tanMat k y i j := by
  classical
  have : (fun y => tanMat k y i j) = fun y => if qf y = sg k ∧ y k ≠ -1 then
      -qrefl (Formalism.UG.Jpq P Q) (Pi.single k 1) (-y) i j * (if j = k then 1 else -1)
      else sectMat (sg k) (Pi.single k 1) y i j := by
    funext y
    unfold tanMat
    by_cases h : qf y = sg k ∧ y k ≠ -1
    · rw [if_pos h, if_pos h, flipAt, mul_diagonal]; rfl
    · rw [if_neg h, if_neg h]
  rw [this]
  refine Measurable.ite ?_
    (((measurable_qrefl _ _ i j).comp measurable_neg).neg.mul measurable_const)
    (measurable_sectMat _ _ i j)
  have h2 : MeasurableSet ((fun y : Sp P Q => y k) ⁻¹' ({-1} : Set ℂ)ᶜ) :=
    (measurable_pi_apply k) (measurableSet_singleton (-1 : ℂ)).compl
  exact (measurable_qf (measurableSet_singleton (sg k))).inter h2
end GlobalTheory.TangentSection
