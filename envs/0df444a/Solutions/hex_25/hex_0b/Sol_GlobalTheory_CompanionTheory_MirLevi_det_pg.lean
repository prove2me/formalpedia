-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.det_pg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:25.125839+00:00
-- url     : https://prove2.me/submissions/7df33873-3d2b-46c6-8ec8-a42e9ec0f53f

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
import Theorems.hex_e5.hex_89.Thm_GlobalTheory_CompanionTheory_MirLevi_blockIndex_zero_true_val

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
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (t : ℕ) (m : Mir k (0 + t)) (h₂ : m ∈ MirabolicParabolic k 0 t) :
    Matrix.GeneralLinearGroup.det ((gpProj k 0 t ⟨m, h₂⟩).2 : GL (Fin (t + 1)) k) =
      Matrix.GeneralLinearGroup.det (m : GL (Fin (0 + t + 1)) k) := by
  apply Units.ext
  show ((gpProj k 0 t ⟨m, h₂⟩).2 : GL (Fin (t + 1)) k).val.det = (m : GL (Fin (0 + t + 1)) k).val.det
  have e : ∀ b : Fin (t + 1), (eGP 0 t ⟨true, b⟩ : Fin (0 + t + 1)) = Fin.cast (by omega) b := fun b =>
    Fin.ext (blockIndex_zero_true_val t b)
  have h : ((gpProj k 0 t ⟨m, h₂⟩).2 : GL (Fin (t + 1)) k).val =
      (m : GL (Fin (0 + t + 1)) k).val.submatrix (finCongr (by omega : t + 1 = 0 + t + 1)) (finCongr (by omega : t + 1 = 0 + t + 1)) := by
    ext i j
    show (m : GL (Fin (0 + t + 1)) k).val (eGP 0 t ⟨true, i⟩) (eGP 0 t ⟨true, j⟩) = _
    rw [e, e]
    rfl
  rw [h, Matrix.det_submatrix_equiv_self]
end GlobalTheory.CompanionTheory.MirLevi
