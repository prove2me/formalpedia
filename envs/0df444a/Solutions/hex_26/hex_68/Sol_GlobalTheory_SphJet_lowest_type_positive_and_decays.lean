-- Prove2me | solution 1 for GlobalTheory.SphJet.lowest_type_positive_and_decays
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:45:56.949474+00:00
-- url     : https://prove2.me/submissions/e82e6f8d-65d6-48cf-aeae-753aaf69da98

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_18.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TorusWeightVectorIffCartanWeightVector
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_90.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKStableOnOfLieStableFiniteDim
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
import Definitions.hex_42.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitary
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNilStatement
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompressedWordsGlWordJetRelationsOfNoTypesStatement
import Definitions.hex_f3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFlowCoeffEqOfTaylorSeriesStatement
import Definitions.hex_11.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsOfSchmidSystemJetsStatement
import Definitions.hex_5e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IteratedDerivInnerExpEqWordJetFormsStatement
import Definitions.hex_a0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFunctionEquivalenceStatement
import Definitions.hex_ac.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegativeRootArrayHighestVectorCoeffEqZeroStatement
import Definitions.hex_45.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerKTypesPTensorStableUnderKStatement
import Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivLeadingMinorPowerProductStrictUpperEqZeroStatement
import Definitions.hex_93.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerFderivKAveragedMinorOperatorIntegralStatement
import Definitions.hex_01.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHolomorphicLowestKTypeComplexifiedStatement
import Definitions.hex_07.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KAveragedMinorOperatorExpPosBoundAnalyticStatement
import Definitions.hex_69.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestTypePositiveAndDecays
import Theorems.hex_e1.hex_95.Thm_GlobalTheory_SphJet_of_any
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SphJet
open Matrix Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.MainNotions.S GlobalTheory.RealPar
open scoped InnerProductSpace ComplexOrder
variable {p q n : ℕ} {e : Ix p q ≃ Fin n} {ε : Fin n → Bool}
variable {T : GrpData p q}
namespace GlobalTheory.SphJet
theorem _root_.solution : ∀ X : ProvA, DiscreteSeriesBlattner X → admQ5 X → admQ7 → admQ8 → DiscreteSeriesPositivity X := by
  intro X h1 _ _ _ p q lam hl h hh hr
  obtain ⟨a, -, c⟩ := h1 p q lam hl
  have hg : GapGe lam (2 * (p + q : ℕ) + 1) := by
    intro i j hij
    refine le_trans (le_trans ?_ hr) (hh i j hij)
    have hpq : 1 ≤ p ∧ 1 ≤ q := by
      rcases i with i | i <;> rcases j with j | j
      · exact (hij trivial).elim
      · exact ⟨i.pos, j.pos⟩
      · exact ⟨j.pos, i.pos⟩
      · exact (hij trivial).elim
    have h2 : (1 : ℝ) ≤ ((min p q : ℕ) : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast le_min hpq.1 hpq.2) (by norm_num)
    have h3 : (1 : ℝ) ≤ ((p + q : ℕ) : ℝ) := by exact_mod_cast hpq.1.trans (Nat.le_add_right p q)
    unfold rangeOfSeventhSum
    nlinarith
  have key := fun (Y : Mat p q) (hY : Y ∈ pR p q) x hx => of_any (X.ds p q lam) hl a
    (fun μ v hv => (c μ v hv).imp fun m hm => ⟨hm.1, congrFun hm.2⟩) hh hg hY (x := x) hx
  refine ⟨fun Y hY x hx => ?_, fun k hk Y hY x hx y hy => (key Y hY x hx).2 k hk y hy⟩
  have := Complex.nonneg_iff.1 (key Y hY x hx).1
  exact ⟨this.2.symm, this.1⟩
end GlobalTheory.SphJet
