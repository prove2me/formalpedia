-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.prodsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:41:23.109732+00:00
-- url     : https://prove2.me/submissions/6e96345e-f947-47d8-ad1c-505d97070f37

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_e4.hex_ea.Thm_P2M_GlobalTheory_MomT_CosetSum_Wx_sum__63155c2c5229
import Theorems.hex_49.hex_73.Thm_GlobalTheory_MomT_CosetSum_Wx_mul
import Theorems.hex_c1.hex_56.Thm_GlobalTheory_MomT_CosetSum_Wx_add
import Theorems.hex_78.hex_9a.Thm_GlobalTheory_MomT_ThShape_Wx_mul
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_addSubgroup_reps_existence_card_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {X : Fields} (A : Amb X) {a b : ℕ}
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution (e e'' : VCx X.Tau a b → ℂ) (c : ℂ) (M B' B₁ B₂ : AddSubgroup (HomE X.E a b)) (hfix : ∀ y ∈ M, Wx A y e = e)
    (hB : ∀ x ∈ B', ∀ y ∈ B', ∃ n : ℤ, coc A x y = n) (l1 : B₁ ≤ B') (l2 : B₂ ≤ B')
    (hs : ∀ y ∈ B', ∃ y₁ ∈ B₁, ∃ y₂ ∈ B₂, y - (y₁ + y₂) ∈ M) (hu : ∀ y₁ ∈ B₁, ∀ y₂ ∈ B₂, y₁ + y₂ ∈ M → y₁ ∈ M)
    (R R₁ R₂ : Finset (HomE X.E a b)) (hR : IsReps M B' R) (hR₁ : IsReps M B₁ R₁) (hR₂ : IsReps M B₂ R₂)
    (he : ∀ z, ∑ y ∈ R₁, Wx A y e z = c * e'' z) (z : VCx X.Tau a b) :
    ∑ y ∈ R, Wx A y e z = ∑ y ∈ R₂, c * Wx A y e'' z := by
  rw [(GlobalTheory.T.addSubgroup_reps_existence_card_sum (HomE X.E a b)).2.2.1 ℂ M B' B₁ B₂ R R₁ R₂ (fun y => Wx A y e z) l1 l2 hs hu hR hR₁ hR₂
    (fun y hy l hl hl' => by
      show Wx A (y + l) e z = Wx A y e z
      rw [← Wx_add A (hB y hy l hl'), hfix l hl])]
  refine Finset.sum_congr rfl fun y₂ h₂ => ?_
  rw [← Wx_mul, ← funext he, Wx_sum']
  refine Finset.sum_congr rfl fun y₁ h₁ => ?_
  rw [Wx_add A (hB _ (l2 (hR₂.1 _ h₂)) _ (l1 (hR₁.1 _ h₁))), add_comm]
end GlobalTheory.MomT.CosetSum
