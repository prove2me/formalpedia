-- Prove2me | Definitions.hex_ed.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriDoubleCosetTorusNilpotent
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:10:38.338477+00:00
-- url     : https://prove2.me/theorems/ed7aa861-d252-546f-bac9-3e0f00d071ab
-- title:
--   Iwahori Double Coset Torus Nilpotent
-- statement:
--   Definitions and structural lemmas for Iwahori Double Coset Torus Nilpotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwahoriDoubleCosetTorusNilpotent.lean

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
namespace GlobalTheory.CompanionTheory.IwJac.DCoset
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end GlobalTheory.CompanionTheory.IwJac.DCoset
namespace GlobalTheory.CompanionTheory.IwJac
end GlobalTheory.CompanionTheory.IwJac
end


