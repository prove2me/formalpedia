-- Prove2me | solution 1 for GlobalTheory.T.coinvariant_unipotent_character_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:07:17.829586+00:00
-- url     : https://prove2.me/submissions/7d4634b7-689f-47ef-8043-306c415e55cb

import Mathlib
import Definitions.hex_80.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentCharacterTrivial
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_d7.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentCharacterTrivialStatement
import Theorems.hex_bb.hex_fa.Thm_GlobalTheory_CompanionTheory_BZPhiPG_qO_extTensor_unip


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (ψ : AddChar k Circle) (τ : MRep k (i + 1)) (σ : GRep k (t + 1)) (u : MirUin k (i + 1)) (hu : mirChar k ψ i u = 1) (v : τ.V ⊗[ℂ] σ.V),
  qO τ σ ψ (extTensor (mtw τ (((t + 1 : ℕ) : ℝ) / 2)).ρ (σ.tw (-((i + 1 + 1 : ℕ) : ℝ) / 2)).ρ ((u : Mir k (i + 1)), 1) v) = qO τ σ ψ v := by
  first | exact @GlobalTheory.CompanionTheory.BZPhiPG.qO_extTensor_unip | exact GlobalTheory.CompanionTheory.BZPhiPG.qO_extTensor_unip | (intros; apply GlobalTheory.CompanionTheory.BZPhiPG.qO_extTensor_unip <;> assumption)
end _root_.GlobalTheory.T
