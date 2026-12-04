-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.MemC.pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:16:06.144281+00:00
-- url     : https://prove2.me/submissions/3f329903-ed68-4656-9ba5-7f5af0c35b0f

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_9e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCompactModParabolicStatement
import Definitions.hex_6a.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceLocalCoefficientStatement
import Definitions.hex_48.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbeddingStatement
import Definitions.hex_e4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCommuteShiftedEmbeddingStatement
import Definitions.hex_2f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentActionTrivialStatement
import Definitions.hex_1f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantLeviActionModulusStatement
import Definitions.hex_33.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusMirabolicBlockFactorStatement
import Definitions.hex_be.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLinearChangeModulusStatement
import Definitions.hex_4a.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConstancyTwistedTranslateStatement
import Definitions.hex_11.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInduced
import Theorems.hex_66.hex_a5.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_conj_data
import Theorems.hex_ba.hex_51.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_conj_d
import Theorems.hex_78.hex_e8.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_qC_sigX_unip
import Theorems.hex_64.hex_7a.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_qC_sigX_levi
import Theorems.hex_f5.hex_e9.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_eval_mul
import Theorems.hex_96.hex_6b.Thm_GlobalTheory_CompanionTheory_BZPhiPG_qC_sigX_unip
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.MemC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.MemC
theorem _root_.solution {i t : ℕ} (ψ : AddChar k Circle) {τ : MRep k (i + 1)} {σ : GRep k (t + 1)} (f : XS τ σ)
    (h : MirabolicParabolic k (i + 1) t) (y : Mir k ((i + 1) + t + 1)) (d : Fin (t + 1) → k) :
    qC τ σ (evX f (dEmb k i t d * sEmb k ((i + 1) + t) (h : Mir k ((i + 1) + t)) * y)) =
      ((dpow (i + 1) (1 / 2) (gpProj k (i + 1) t h).1 *
        dpow (t + 1) (-1 / 2) (((gpProj k (i + 1) t h).2 : Mir k t) : GL (Fin (t + 1)) k) : ℂˣ) : ℂ) •
      sigC τ σ h (qC τ σ (evX f (dEmb k i t (((((gpProj k (i + 1) t h).2 : Mir k t) : GL (Fin (t + 1)) k)⁻¹ : GL (Fin (t + 1)) k).val *ᵥ d) * y))) := by
  obtain ⟨η, hη1, hη2⟩ := conj_data h
  obtain ⟨u, hu1, hu2, hu3⟩ := conj_d h d
  rw [hu3, ← hη1, mul_assoc, mul_assoc]
  have e1 := eval_mul f η ((u : Mir k ((i + 1) + t + 1)) * (dEmb k i t (((((gpProj k (i + 1) t h).2 : Mir k t) : GL (Fin (t + 1)) k)⁻¹ : GL (Fin (t + 1)) k).val *ᵥ d) * y))
  have e2 := eval_mul f u (dEmb k i t (((((gpProj k (i + 1) t h).2 : Mir k t) : GL (Fin (t + 1)) k)⁻¹ : GL (Fin (t + 1)) k).val *ᵥ d) * y)
  refine (congrArg (qC τ σ) e1).trans ?_
  rw [qC_sigX_levi τ σ h η hη2]
  refine congrArg _ (congrArg _ ?_)
  refine (congrArg (qC τ σ) e2).trans ?_
  exact qC_sigX_unip τ σ u hu1 hu2 _
end GlobalTheory.CompanionTheory.BZPhiPG.MemC
