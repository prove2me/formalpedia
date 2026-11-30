-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.restr_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:03:15.067241+00:00
-- url     : https://prove2.me/submissions/1849c254-7136-4399-866a-4b5a4b7bc825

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
import Theorems.hex_42.hex_a2.Thm_GlobalTheory_CompanionTheory_MirLevi_continuous_mvec
import Theorems.hex_df.hex_06.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_compact_polyBall
import Theorems.hex_30.hex_3e.Thm_GlobalTheory_CompanionTheory_MirLevi_support_abs
import Theorems.hex_81.hex_41.Thm_GlobalTheory_CompanionTheory_MirLevi_Bump_continuous_mvec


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
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (ρ : Representation ℂ (LH k n) E) (f : cIndSpace (LH k n) ρ) : ∃ S : kˣ, ∀ v : Fin n → k,
    restr ρ f v ≠ 0 → Multiplicative.ofAdd v ∈ polyBall (k := k) n S := by
  have hC := f.2
  have hS := exists_compact_polyBall n (hC.choose_spec.1.image (continuous_mvec n))
  exact ⟨hS.choose, fun v hv => hS.choose_spec v (support_abs _ _ hC.choose_spec.2 v hv)⟩
end GlobalTheory.CompanionTheory.MirLevi
