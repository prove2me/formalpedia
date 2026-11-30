-- Prove2me | solution 1 for GlobalTheory.SphJet.smul_transpose_mem_noncompactPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:57:38.379128+00:00
-- url     : https://prove2.me/submissions/4d3d5208-fb72-4231-9dca-7417b66f2027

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
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a0.hex_b6.Thm_Formalism_REAL_parabolic_character_holds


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
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {E : Fin n → Fin n → Module.End ℂ V} {u : V} {j : W →ₗᵢ[ℂ] V}
  {τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)} {w : W}
namespace GlobalTheory.SphJet
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : inP ε X) (t : ℝ) : inP ε ((t : ℂ) • Xᵀ) := by
  obtain ⟨h1, h2⟩ := (parabolic_character_holds n ε X).1.1 hX
  refine (parabolic_character_holds n ε _).1.2 ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    exact congrArg Matrix.transpose h1
  · have h3 := congrArg Matrix.transpose h2
    have hJ : (Formalism.REAL.Jm ε)ᵀ = Formalism.REAL.Jm ε := Matrix.diagonal_transpose _
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul, hJ] at h3
    rw [Matrix.smul_mul, Matrix.mul_smul, h3, smul_neg, neg_neg]
end GlobalTheory.SphJet
