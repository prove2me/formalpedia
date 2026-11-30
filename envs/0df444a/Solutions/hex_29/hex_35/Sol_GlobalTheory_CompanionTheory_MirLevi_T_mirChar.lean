-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.T_mirChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:16.17752+00:00
-- url     : https://prove2.me/submissions/0d46f88c-99a9-4763-8494-005d91fede87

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
import Theorems.hex_51.hex_d3.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_unipIn
import Theorems.hex_d0.hex_4f.Thm_P2M_GlobalTheory_CompanionTheory_MirLevi_mirChar_uv__47c1a91a2ec3
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
theorem _root_.solution (ψ : AddChar k Circle) (N : ℕ) (ρ : Representation ℂ (LH k (N + 1)) E)
    (T : cIndSpace (LH k (N + 1)) ρ →ₗ[ℂ] E)
    (hT1 : ∀ (a : Fin (N + 1) → k) (f), T (cInd (LH k (N + 1)) ρ (uv (N + 1) a) f) = ((ψ (a (Fin.last N)) : Circle) : ℂ) • T f)
    (u : MirUin k (N + 1)) (g : cIndSpace (LH k (N + 1)) ρ) :
    T (cInd (LH k (N + 1)) ρ (u : Mir k (N + 1)) g) = ((mirChar k ψ N u : ℂˣ) : ℂ) • T g := by
  have e : u = ⟨uv (N + 1) (exists_unipIn u).choose, uv_mem _ _⟩ := Subtype.ext (exists_unipIn u).choose_spec.symm
  exact (congrArg (fun w : MirUin k (N + 1) => T (cInd (LH k (N + 1)) ρ (w : Mir k (N + 1)) g)) e).trans
    ((hT1 _ g).trans ((congrArg (· • T g) (mirChar_uv' ψ N _).symm).trans
      (congrArg (fun w : MirUin k (N + 1) => ((mirChar k ψ N w : ℂˣ) : ℂ) • T g) e.symm)))
end GlobalTheory.CompanionTheory.MirLevi
