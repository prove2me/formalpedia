-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_equiv_01cb07458a67
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:40:31.776901+00:00
-- url     : https://prove2.me/submissions/a66d4d3a-90e7-4743-a91d-6146461393f5

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_44.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedCommuteOfIrreducible
import Definitions.hex_a7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestDerivativeOfProduct
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_e8.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingSegmentProduct
import Theorems.hex_58.hex_de.Thm_P2M_GlobalTheory_CompanionTheory_BZShell_SwapPair_ind__contra_of_equiv_3feef8f7ba85
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.BZSegComm GlobalTheory.CompanionTheory.BZShell
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.BZShell.SwapPair
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZShell.SwapPair
theorem _root_.solution {r t N : ℕ} (π₁ : Representation ℂ (GL (Fin r) k) V)
    (π₂ : Representation ℂ (GL (Fin t) k) W)
    (hs₁ : IsSmooth π₁) (hi₁ : π₁.IsIrreducible) (hs₂ : IsSmooth π₂) (hi₂ : π₂.IsIrreducible) (h : r + t = N) :
    Nonempty ((ind₂ (stdSum h) (extTensor (contra π₁) (contra π₂))).Equiv
      (contra (ind₂ (stdSum h) (extTensor π₁ π₂)))) :=
  ind₂_contra_of_equiv (IrrGL.of π₁ hs₁ hi₁) (IrrGL.of π₂ hs₂ hi₂) h π₁ π₂
    (IrrGL.equivOf π₁ hs₁ hi₁) (IrrGL.equivOf π₂ hs₂ hi₂)
end GlobalTheory.CompanionTheory.BZShell.SwapPair
