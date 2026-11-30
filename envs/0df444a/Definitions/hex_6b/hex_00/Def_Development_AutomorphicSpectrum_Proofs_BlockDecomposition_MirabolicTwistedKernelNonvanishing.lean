-- Prove2me | Definitions.hex_6b.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelNonvanishing
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelNonvanishing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:21:33.574173+00:00
-- url     : https://prove2.me/theorems/6b00dc25-8369-559e-807e-a912b07c4f84
-- title:
--   Mirabolic Twisted Kernel Nonvanishing
-- statement:
--   Definitions and structural lemmas for Mirabolic Twisted Kernel Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicTwistedKernelNonvanishing.lean

import Mathlib
import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_79.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSetFiniteCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
noncomputable section
namespace GlobalTheory.CompanionTheory.MirPair.AvgBox
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Rep
variable {n : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
end Rep
end GlobalTheory.CompanionTheory.MirPair.AvgBox
end


