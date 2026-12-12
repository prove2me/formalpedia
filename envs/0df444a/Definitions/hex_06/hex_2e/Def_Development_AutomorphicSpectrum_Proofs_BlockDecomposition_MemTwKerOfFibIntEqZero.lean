-- Prove2me | Definitions.hex_06.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerOfFibIntEqZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerOfFibIntEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:31:52.520387+00:00
-- url     : https://prove2.me/theorems/062e8bab-96ee-5c6f-a401-6a4ee749e62c
-- title:
--   Mem Tw Ker Of Fib Int Eq Zero
-- statement:
--   Definitions and structural lemmas for Mem Tw Ker Of Fib Int Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemTwKerOfFibIntEqZero.lean

import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_52.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentTopMemParabolicStatement
import Definitions.hex_0c.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockMemParabolicStatement
import Definitions.hex_60.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviDecompStatement
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Definitions.hex_cc.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousLeviUnipotentProjStatement
import Definitions.hex_3e.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothIntegralLinearChangeStatement
import Definitions.hex_88.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompParabolicMaximalCompactStatement
import Definitions.hex_67.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumOverCompactCosetsJacquetKernelStatement
import Definitions.hex_93.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedSectionSupportedOpenStatement
import Definitions.hex_c0.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionLocallyConstantCompactStatement
import Definitions.hex_6c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactCosetSet
import Definitions.hex_15.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfEigOfMemTwKer
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTopRepresentationStatement
import Definitions.hex_56.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothFibreActionStatement
import Definitions.hex_77.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLatticePeriodicityStatement
import Definitions.hex_d6.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCosetIndicatorSumStatement
import Definitions.hex_a1.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralCosetIndicatorSumStatement
import Definitions.hex_0b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureCosetNeZeroStatement
import Definitions.hex_e8.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionTranslateJacquetKernelStatement
import Definitions.hex_14.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetFunctionJacquetKernelStatement
import Definitions.hex_21.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureKernelMemJacquetKernelStatement
import Definitions.hex_9d.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteJacquetKernelCommonLatticeStatement
import Definitions.hex_a0.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelLatticeConjCompactStatement
import Definitions.hex_48.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreFunctionUnipotentActionStatement
import Definitions.hex_8d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteFibreFunctionsCompactStatement
import Definitions.hex_3a.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedVanishingOnCompactStatement
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_4b.hex_33.Thm_GlobalTheory_T_fibre_function_locally_constant_compact
import Theorems.hex_21.hex_64.Thm_PI_UnitaryGroupMassFormula_QmMove_midV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG GlobalTheory.CompanionTheory.BZPsiPG.FibKer
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer
namespace GlobalTheory.CompanionTheory.BZPsiPG.FibKer
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
def fibLin (τ : Representation ℂ (Mir k i) V) (σ : Representation ℂ (GL (Fin t) k) W) (hτ : IsSmooth τ) (hσ : IsSmooth σ)
    (κ : GL (Fin (i + t)) k) : cIndSpace (HPG k i t) (hRep τ σ) →ₗ[ℂ] fibM (Fin t → k) (V ⊗[ℂ] W) :=
  LinearMap.codRestrict (fibM (Fin t → k) (V ⊗[ℂ] W))
    (LinearMap.pi fun v => evL (τ := τ) (σ := σ) (uM k (i + t) (midV k i t v) * levi k (i + t) κ))
    (fun x => GlobalTheory.T.fibre_function_locally_constant_compact k i t τ σ hτ hσ x κ)
end
end GlobalTheory.CompanionTheory.BZPsiPG.FibKer
end


