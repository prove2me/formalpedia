-- Prove2me | solution 1 for GlobalTheory.T.open_cell_jacquet_map_surjective_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:30:47.233827+00:00
-- url     : https://prove2.me/submissions/ef05c902-6633-45c9-acf1-e86dfdadf52c

import Mathlib
import Definitions.hex_de.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetMapSurjectiveWhittaker
import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_2a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormalStatement
import Definitions.hex_79.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellLeviUnipotentConjugationStatement
import Definitions.hex_38.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjectionToTwistedEigenfunctionSupportStatement
import Definitions.hex_5c.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothVectorCompactUnipotentFixerStatement
import Definitions.hex_22.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactUnipotentSubgroupFiniteGenerationStatement
import Definitions.hex_03.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellFunctionCompactSupportUnipotentStatement
import Definitions.hex_93.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetIntegralVolumeStatement
import Definitions.hex_9c.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellUnipotentUniquenessClosedStatement
import Definitions.hex_9a.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellJacquetMapSurjectiveWhittakerStatement
import Theorems.hex_9e.hex_76.Thm_GlobalTheory_CompanionTheory_Rodier_OpenCoinv_openFns_whittaker
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ → ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (Levi k fun a => Fin (d a)) W), IsSmooth ρ → ∃ J : openFns d hd ρ →ₗ[ℂ] W, Function.Surjective J ∧ ∀ f : openFns d hd ρ, J f ∈ twKer ρ (unipM k d) (whitM d ψ) ↔ (f : IndSp (stdBlocks d hd) ρ) ∈ twKer (parInd (stdBlocks d hd) ρ) (unipB k (Fin N)) (whitChar ψ N) := by
  first | exact @GlobalTheory.CompanionTheory.Rodier.OpenCoinv.openFns_whittaker | exact GlobalTheory.CompanionTheory.Rodier.OpenCoinv.openFns_whittaker | (intros; apply GlobalTheory.CompanionTheory.Rodier.OpenCoinv.openFns_whittaker <;> assumption)
end _root_.GlobalTheory.T
