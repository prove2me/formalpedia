-- Prove2me | Definitions.hex_e1.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:23:22.558742+00:00
-- url     : https://prove2.me/theorems/e1a39f30-3fcf-537e-83cb-e96832837e5a
-- title:
--   Is Closed Parabolic Mul Embedded Mirabolic
-- statement:
--   Definitions and structural lemmas for Is Closed Parabolic Mul Embedded Mirabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsClosedParabolicMulEmbeddedMirabolic.lean

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.LeibPhi.Closed
open GlobalTheory.CompanionTheory.BZPhiPhi
section LinAlg
variable {k : Type} [Field k]
end LinAlg
section Conc
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Conc
end GlobalTheory.CompanionTheory.LeibPhi.Closed
end


