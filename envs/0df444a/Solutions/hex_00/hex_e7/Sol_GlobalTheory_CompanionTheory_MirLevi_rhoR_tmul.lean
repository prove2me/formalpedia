-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.rhoR_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:18.130148+00:00
-- url     : https://prove2.me/submissions/3c15521d-2f86-40ec-8a19-9c3f395158d5

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Theorems.hex_bc.hex_7e.Thm_GlobalTheory_CompanionTheory_MirLevi_ext_tm
import Theorems.hex_7e.hex_7d.Thm_GlobalTheory_CompanionTheory_MirLevi_rep_one_apply
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_CompanionTheory_MirLevi_dpowM_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
variable {t : ℕ} (τ : MRep k 0) (σ : GRep k (t + 1))
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (m : Mir k (0 + t)) (x : (psiN τ).V) (b : σ.V) :
    rhoR τ σ (iotaG t m) (x ⊗ₜ[ℂ] b) = x ⊗ₜ[ℂ] σ.ρ ((gpProj k 0 t (iotaG t m)).2 : GL (Fin (t + 1)) k) b :=
  (ext_tm ((psiN τ).tw (((t + 1 : ℕ) : ℝ) / 2)).ρ (mtw (gres σ) (-((0 : ℕ) : ℝ) / 2)).ρ (gpProj k 0 t (iotaG t m)) x x b
    (σ.ρ ((gpProj k 0 t (iotaG t m)).2 : GL (Fin (t + 1)) k) b) 1 (rep_one_apply _ _ _)
    (congrArg (· • σ.ρ ((gpProj k 0 t (iotaG t m)).2 : GL (Fin (t + 1)) k) b) (dpowM_zero t (gpProj k 0 t (iotaG t m)).2))).trans (one_smul _ _)
end GlobalTheory.CompanionTheory.MirLevi
