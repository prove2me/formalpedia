-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.LocC.mem_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:48:57.237076+00:00
-- url     : https://prove2.me/submissions/972f0894-75d8-4d73-a065-aefebfe8dd98

import Mathlib
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Definitions.hex_79.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCell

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
attribute [local instance] instMSpi instBSpi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (K : Submodule ℂ V) {z y : V} (h : z = y) (hy : y ∈ K) : z ∈ K :=
  h ▸ hy
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
