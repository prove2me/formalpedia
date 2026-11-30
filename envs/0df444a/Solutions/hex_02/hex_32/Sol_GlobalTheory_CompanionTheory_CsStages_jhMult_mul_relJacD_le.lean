-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CsStages.jhMult_mul_relJacD_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:48:59.84811+00:00
-- url     : https://prove2.me/submissions/9b4b1ba0-6d0e-4eb3-b069-06fa3dedbfca

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Definitions.hex_ca.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeJacquetPiExteriorTensorEquivNormalized
import Definitions.hex_a9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRelativeJacquetBlockLevi
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_88.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStages
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Theorems.hex_89.hex_3d.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_relJacD_congr
import Theorems.hex_f4.hex_61.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_relJacD_add_le
import Theorems.hex_f4.hex_78.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_mul_le_of_steps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.JacStages
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CsStages
open GlobalTheory.JacStagesExact
namespace GlobalTheory.CompanionTheory.CsStages
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (s : ℕ) (d t : Fin s → ℕ) (d' : ∀ a, Fin (t a) → ℕ) (e' : ∀ a, (Σ b, Fin (d' a b)) ≃ Fin (d a))
    (V W U : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (Levi k fun a => Fin (d a)) V) (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W)
    (τ : Representation ℂ (∀ a, Levi k fun b => Fin (d' a b)) U), IsSmooth σ → IsSmooth ρ →
    jhMult σ ρ * jhMult τ (relJacD e' σ) ≤ jhMult τ (relJacD e' ρ) := by
  intro k _ _ _ _ s d t d' e' V W U _ _ _ _ _ _ σ ρ τ hσ hρ
  have hadd := fun (S T : Subrepresentation ρ) (h : T ≤ S) => jhMult_relJacD_add_le e' hρ h τ
  have h := jhMult_mul_le_of_steps σ ρ (fun S => jhMult τ (relJacD e' S.toRepresentation))
    (jhMult τ (relJacD e' σ)) (fun S T h => le_trans le_self_add (hadd S T h))
    (fun S T h ⟨φ⟩ => by
      have := hadd S T h
      rwa [jhMult_relJacD_congr e' hσ φ τ] at this)
  rwa [jhMult_relJacD_congr e' hρ (topEquiv ρ) τ] at h
end GlobalTheory.CompanionTheory.CsStages
