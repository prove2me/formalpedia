-- Prove2me | Definitions.hex_79.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCell
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageVanishesClosedCell
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T09:20:37.715471+00:00
-- url     : https://prove2.me/theorems/7957e331-e2a1-5bf9-acaf-ce4eead8df7f
-- title:
--   Average Vanishes Closed Cell
-- statement:
--   Definitions and structural lemmas for Average Vanishes Closed Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AverageVanishesClosedCell.lean

import Mathlib
import Definitions.hex_bf.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPolyBallOfCompact
import Theorems.hex_b8.hex_0e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_LocC_Lball_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
namespace GlobalTheory.CompanionTheory.BZPhiPG.LocC
open MeasureTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.SmIntEl GlobalTheory.CompanionTheory.MirFourier ValuativeRel
attribute [local instance] instMSpi instBSpi
section Final
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
abbrev thL (ψ : AddChar k Circle) (s : kˣ) : Lball k i t s →* ℂˣ :=
  (mirChar k ψ ((i + 1) + t)).comp (Subgroup.inclusion (Lball_le s))
end Final
end GlobalTheory.CompanionTheory.BZPhiPG.LocC
end


