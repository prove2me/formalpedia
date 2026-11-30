-- Prove2me | solution 1 for GlobalTheory.EisM.RankinZero.lseries_Vo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:09:12.932941+00:00
-- url     : https://prove2.me/submissions/b579f812-e3b0-46e5-ad9b-b7cf7dcc6742

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeVOperatorRaisesLevelStatement
import Definitions.hex_e0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormConjugateCoefficientsInvCharStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormCoeffSeqLinearStructureStatement
import Definitions.hex_68.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinDirichletSeriesIdentityHeckeStatement
import Definitions.hex_fd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedLvalueNeZeroEdgeStatement
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedHeckeUHeckeVStatement
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffEisensteinSeriesTwistedQExpansionDoubleStatement
import Definitions.hex_d5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepletedCuspEigenformHeckeRelationsStatement
import Definitions.hex_ae.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspFormStatement
import Definitions.hex_ad.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinUnfoldingPeterssonEisensteinLatticeSumStatement
import Definitions.hex_62.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinIntegralTendstoAtZeroStatement
import Definitions.hex_ac.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinValuesAtZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ef.hex_dd.Thm_GlobalTheory_EisM_ConjForm_coe_refl
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_EisM_ConjForm_im_refl
import Theorems.hex_ce.hex_26.Thm_GlobalTheory_EisM_ConjForm_twist_00
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_EisM_ConjForm_twist_01
import Theorems.hex_7f.hex_fb.Thm_GlobalTheory_EisM_ConjForm_twist_10
import Theorems.hex_a4.hex_0e.Thm_GlobalTheory_EisM_ConjForm_twist_11
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.EisM.ConjForm.coe_refl
attribute [local simp] GlobalTheory.EisM.ConjForm.im_refl
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_00
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_01
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_10
attribute [local simp] GlobalTheory.EisM.ConjForm.twist_11



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.RankinZero
namespace GlobalTheory.EisM.RankinZero
theorem _root_.solution (l : ℕ) (hl : 0 < l) (t : ℂ) (h b : ℕ → ℂ) (hb : ∀ n, n ≠ 0 → b (l * n) = t * b n)
    (W : ℂ) :
    LSeries (fun n => conj (Vo l h n) * b n) W = t / (l : ℂ) ^ W * LSeries (fun n => conj (h n) * b n) W := by
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hinj : Function.Injective (fun m : ℕ => l * m) := fun a c hac => Nat.eq_of_mul_eq_mul_left hl hac
  have hsupp : Function.support (LSeries.term (fun n => conj (Vo l h n) * b n) W) ⊆ Set.range (fun m : ℕ => l * m) := by
    intro n hn
    by_cases hd : l ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, rfl⟩
    · exfalso
      apply hn
      simp [LSeries.term, Vo, hd]
  unfold LSeries
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  congr 1
  funext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [LSeries.term]
  · have hm0 : m ≠ 0 := hm.ne'
    have hlm : l * m ≠ 0 := Nat.mul_ne_zero hl.ne' hm0
    rw [LSeries.term_of_ne_zero hlm, LSeries.term_of_ne_zero hm0]
    have hV : Vo l h (l * m) = h m := by
      simp [Vo, Nat.mul_div_cancel_left m hl]
    rw [hV, hb m hm0]
    push_cast
    rw [natCast_mul_natCast_cpow]
    ring
end GlobalTheory.EisM.RankinZero
