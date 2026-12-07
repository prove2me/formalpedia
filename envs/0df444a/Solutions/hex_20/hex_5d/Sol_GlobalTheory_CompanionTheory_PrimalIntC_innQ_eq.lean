-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PrimalIntC.innQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:22:37.124035+00:00
-- url     : https://prove2.me/submissions/d6b82570-23c9-455b-9aa3-1fa8e95c3475

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_22.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimitiveIntegrableComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimalIntC
namespace GlobalTheory.CompanionTheory.PrimalIntC
theorem _root_.solution (Ψ : Sw) (h : M22) (v : Fin 2 → ℂ) :
    innQ Ψ 1 h 1 v = ∫ x : Fin 2 → ℂ, Ψ (matX (h, x), v) * psiC (-((1 : ℂ) * x 1)) := rfl
end GlobalTheory.CompanionTheory.PrimalIntC
