-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MirLevi.core0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:48:27.112998+00:00
-- url     : https://prove2.me/submissions/459d307d-3b18-4fcf-9341-7d17781e60ec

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
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_bump
import Theorems.hex_8f.hex_f0.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_strictHenselian_absolutely_closed_local_ring
import Theorems.hex_62.hex_33.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_small
import Theorems.hex_ba.hex_82.Thm_GlobalTheory_CompanionTheory_MirLevi_tw_equiv
import Theorems.hex_04.hex_5c.Thm_GlobalTheory_CompanionTheory_MirLevi_ker_eq
import Theorems.hex_68.hex_62.Thm_GlobalTheory_CompanionTheory_MirLevi_exists_finset_adjoin_laurent_preimage
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_bump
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
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.MirLevi
theorem _root_.solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (N : ℕ) (ρ : Representation ℂ (LH k (N + 1)) E) (hρ : IsSmooth ρ)
    (ρ' : Representation ℂ (Mir k N) E)
    (hρ' : ∀ (m : Mir k N) (x : E), ρ' m x = ((nabs k (Matrix.GeneralLinearGroup.det (m : GL (Fin (N + 1)) k)) : ℝ) : ℂ) • ρ (lv k (N + 1) m) x) :
    Nonempty ((phiMinus k ψ (cInd (LH k (N + 1)) ρ)).Equiv ρ') := by
  have hT := exists_strictHenselian_absolutely_closed_local_ring ψ hψ N ρ
  have hT1 := hT.choose_spec.1
  have hT2 := hT.choose_spec.2.1
  have hT3 := hT.choose_spec.2.2
  have hs := (exists_small ψ hψ N).choose_spec
  have hc := hT3 _ hs
  have hker := ker_eq ψ hψ N ρ hρ hT.choose hT1 hT3
  refine tw_equiv _ _ _ _ (levi_stab ψ N) hT.choose (fun e => ?_) hker ρ' (fun m f => ?_)
  · exact ⟨_, exists_finset_adjoin_laurent_preimage hT.choose hc.choose hc.choose_spec.1 _ e
      (hc.choose_spec.2 _ e (exists_bump ρ hρ (exists_small ψ hψ N).choose e).choose_spec)⟩
  · exact (hT2 (m : GL (Fin (N + 1)) k) m.2 f).trans (hρ' m _).symm
end GlobalTheory.CompanionTheory.MirLevi
