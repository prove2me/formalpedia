-- Prove2me | solution 1 for GlobalTheory.TameLabels.full_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:09:26.469424+00:00
-- url     : https://prove2.me/submissions/27ad4d06-a3d6-43b3-9f6b-eeae4e7f7654

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_9a.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TameGeneratorProjectors
import Definitions.hex_64.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ListFormLabels
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_f0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SubMemMaximalIdealIff
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Theorems.hex_53.hex_47.Thm_GlobalTheory_TameLabels_rootsBar_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TameLabels
open NumberField IsDedekindDomain Polynomial Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (OnW OccursOnLevelZero IsBaseChange IsGaloisRepOf IsReduction Zbar GaloisReps TransferRows GalE
  LabelLaws BaseChangeRows ResidualTie)
variable (D : D7)
variable {D} {k : Fin 2} {v : D.nd.PlG k}
namespace GlobalTheory.TameLabels
theorem _root_.solution (h : DepthZeroLabels D) {a b : D.naut.LP (D.naut.plGw k v)} (hab : Full (D.naut.lpSum a b)) :
    Full a ∧ Full b ∧ rts (D.naut.lpSum a b) = rts a + rts b := by
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨h0, h1⟩ := hab
  rw [D.naut.inertiaCharpoly_add] at h0 h1
  have ha := left_ne_zero_of_mul h0
  have hb := right_ne_zero_of_mul h0
  rw [natDegree_mul ha hb, D.naut.lpDim_sum] at h1
  have h2 := (h k v a).1
  have h3 := (h k v b).1
  refine ⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, ?_⟩
  unfold rts
  rw [D.naut.inertiaCharpoly_add, rootsBar_mul h0]
end GlobalTheory.TameLabels
