-- Prove2me | Definitions.hex_56.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistedKernel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T07:16:32.213316+00:00
-- url     : https://prove2.me/theorems/56bec9da-711c-5488-9c03-661d1662a306
-- title:
--   Compact Induction Twisted Kernel
-- statement:
--   Definitions and structural lemmas for Compact Induction Twisted Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactInductionTwistedKernel.lean

import Mathlib
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_89.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Topology
noncomputable section
namespace GlobalTheory.CompanionTheory.PRep.CIndKer
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup W] [Module ℂ W]
def dc (H K : Subgroup G) (c : G) : Set G := {g | ∃ b : H, ∃ k ∈ K, g = (b : G) * c * k}
end GlobalTheory.CompanionTheory.PRep.CIndKer


