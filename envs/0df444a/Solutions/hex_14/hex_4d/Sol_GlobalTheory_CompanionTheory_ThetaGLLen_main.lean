-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaGLLen.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:49:30.983129+00:00
-- url     : https://prove2.me/submissions/d2fe8875-c4fc-4f6f-8ef9-78b110520fda

import Mathlib
import Definitions.hex_26.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibRepApply
import Definitions.hex_8a.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsExactStatement
import Definitions.hex_f0.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedRankQuotientStatement
import Definitions.hex_fb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmegaEquivInducedFibreStatement
import Definitions.hex_25.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantsFiniteOfSmoothLeviStatement
import Definitions.hex_00.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreRepresentationSmoothStatement
import Definitions.hex_3d.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthCoinvariantsSwapStatement
import Definitions.hex_6f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasFiniteLengthOfSubsingleton
import Theorems.hex_c1.hex_17.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_thetaQuot_finiteLength
import Theorems.hex_ee.hex_d8.Thm_GlobalTheory_CompanionTheory_ThetaGLLen_thetaQuotSwap_finiteLength

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.OpenClosedSequences GlobalTheory.RankStrataProof GlobalTheory.CompanionTheory.ThetaGLLen Matrix Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaGLLen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {a b}
variable (a b)
variable {a b}
namespace GlobalTheory.CompanionTheory.ThetaGLLen
theorem _root_.solution (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness) (n r : ℕ) {μ : kˣ →* ℂˣ} (hμ : IsSmoothChar μ)
    (χ : kˣ →* ℂˣ) : HasFiniteLength (thetaQuot (k := k) (Fin r) (Fin n) μ χ) ∧
      HasFiniteLength (thetaQuotSwap (k := k) (Fin r) (Fin n) μ χ) :=
  ⟨thetaQuot_finiteLength hBZ hμ χ, thetaQuotSwap_finiteLength hBZ hμ χ⟩
end GlobalTheory.CompanionTheory.ThetaGLLen
