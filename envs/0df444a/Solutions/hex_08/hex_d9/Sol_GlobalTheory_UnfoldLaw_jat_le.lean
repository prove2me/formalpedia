-- Prove2me | solution 1 for GlobalTheory.UnfoldLaw.jat_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:31:14.884648+00:00
-- url     : https://prove2.me/submissions/a4f47f4f-5906-47ff-b00c-765c8c341171

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_57.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicals
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_2b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChange
import Definitions.hex_0b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VectorsLinearMapsBoundedDenominatorsAtPrime
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistPrimeDatumIntegralSupportAndInvariant
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceUnramifiedPlace
import Definitions.hex_51.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceFlat
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceSharp
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Theorems.hex_cd.hex_2b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SandwichNormalForm_mem_lamYat
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_QNormal_mem_stdAt_iff
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.UnfoldLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace GlobalTheory.UnfoldLaw
theorem _root_.solution (sharp : Bool) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) :
    Jat (Pr := Pr) (R := R) sharp j P ≤ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P) := by
  intro k hk
  unfold Jat at hk
  by_cases hP : P ∈ Pr.vGs
  · unfold lamYat
    rw [if_pos hP] at hk ⊢
    split_ifs at hk
    · exact hk.1
    · exact hk.1
  · rw [if_neg hP] at hk
    intro v
    rw [IndefiniteRowSideFullHecke.SandwichNormalForm.mem_lamYat hP, IndefiniteRowSideFullHecke.SandwichNormalForm.mem_lamYat hP]
    exact (mem_stdAt_iff _).symm.trans ((hk.1 v).trans (mem_stdAt_iff _))
end GlobalTheory.UnfoldLaw
