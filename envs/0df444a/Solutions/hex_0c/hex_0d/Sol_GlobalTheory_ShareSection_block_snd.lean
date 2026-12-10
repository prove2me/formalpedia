-- Prove2me | solution 1 for GlobalTheory.ShareSection.block_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T13:48:37.430981+00:00
-- url     : https://prove2.me/submissions/c852fbff-d313-4b87-99f8-00cbe5d4c047

import Mathlib
import Definitions.hex_c3.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsArchOne
import Definitions.hex_c0.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_SmallUnipotentElements
import Definitions.hex_7d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_InterpWeight
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_98.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CurvAndMarginClosed
import Definitions.hex_cb.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameThetaConstPos
import Definitions.hex_b0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsMulNe
import Definitions.hex_f7.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_PointwiseNormInvarianceHolds
import Definitions.hex_eb.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_KappaStatementHolds
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_2a.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPf
import Definitions.hex_08.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_VanishAtSStatementPf
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_f8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroBoundedSectionShiftedWeight
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_ShareSection_drop_of_gaps
import Theorems.hex_c1.hex_fc.Thm_GlobalTheory_ShareSection_wt_apply
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_9c.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_GS_wt_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_18.hex_21.Thm_PI_Residue_wt_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds GlobalTheory.ShareOn
open GlobalTheory GlobalTheory.ShareSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ShareSection
theorem _root_.solution (X : Data E r) {L : Wt X.Ψ r} (hg : GapsGe X.p0 L 1) (a s : ℕ) :
    ∀ (τ : X.Ψ) (i j : Fin r), X.p0 ≤ (i : ℕ) → i ≤ j →
      (a • L - 2 • deMul X.Ψ r X.p0 s - kapW X) τ j ≤ (a • L - 2 • deMul X.Ψ r X.p0 s - kapW X) τ i := by
  intro τ i j hi hij
  have hij' : (i : ℕ) ≤ j := hij
  have hd := drop_of_gaps hg τ (j - i) i j (by omega) (Or.inl hi)
  rw [wt_apply, wt_apply, if_neg (by omega), if_neg (by omega)]
  have e : (((j - i : ℕ) : ℤ)) = (j : ℤ) - (i : ℤ) := by push_cast [Nat.cast_sub hij']; ring
  rw [e] at hd
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg _
  have hm : (a : ℤ) * L τ j ≤ (a : ℤ) * L τ i := mul_le_mul_of_nonneg_left (by linarith) ha
  linarith
end GlobalTheory.ShareSection
