-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.aC_eCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:43:43.519428+00:00
-- url     : https://prove2.me/submissions/67339435-c181-4271-8358-6ef6ddebcaf3

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetClosedOpenSequenceStatement
import Definitions.hex_a6.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCellStructureDataStatement
import Definitions.hex_96.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationMapsLinearStatement
import Definitions.hex_8a.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationEquivariantStatement
import Definitions.hex_97.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationEquivariantStatement
import Definitions.hex_c6.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInducedStatement
import Definitions.hex_08.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationInducedStatement
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationSurjectiveStatement
import Definitions.hex_c6.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenEvaluationSurjectiveStatement
import Definitions.hex_28.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationVanishingOnOpenStatement
import Definitions.hex_ea.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCellStatement
import Definitions.hex_20.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesOpenCellStatement
import Definitions.hex_77.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHolds
import Theorems.hex_80.hex_92.Thm_GlobalTheory_CompanionTheory_BZPhiPG_eC_translate
import Theorems.hex_16.hex_40.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Onto_eC_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ}
namespace GlobalTheory.CompanionTheory.BZPhiPG
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (τ : MRep k (i + 1)) (σ : GRep k (t + 1)) (hτ : IsSmooth τ.ρ)
    (hσ : IsSmooth σ.ρ) (m : Mir k ((i + 1) + t)) (f : XS τ σ) :
    rightReg ℂ _ _ m (eCl ψ hψ τ σ hτ hσ f) = ((dpowM ((i + 1) + t) (-1 / 2) m : ℂˣ) : ℂ) •
      eCl ψ hψ τ σ hτ hσ (cInd (HPG k (i + 1) (t + 1)) (sigX τ σ) (sEmb k ((i + 1) + t) m) f) := by
  funext x
  exact eC_translate ψ f x m
end GlobalTheory.CompanionTheory.BZPhiPG
