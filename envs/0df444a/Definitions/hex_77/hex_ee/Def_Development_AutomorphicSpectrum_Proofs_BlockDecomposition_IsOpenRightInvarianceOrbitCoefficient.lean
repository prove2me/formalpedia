-- Prove2me | Definitions.hex_77.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceOrbitCoefficient
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceOrbitCoefficient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T07:38:30.651336+00:00
-- url     : https://prove2.me/theorems/77eeeab7-6bcf-501a-a5b2-a138bf8cf16c
-- title:
--   Is Open Right Invariance Orbit Coefficient
-- statement:
--   Definitions and structural lemmas for Is Open Right Invariance Orbit Coefficient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsOpenRightInvarianceOrbitCoefficient.lean

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_3b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbedding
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
namespace GlobalTheory.CompanionTheory.BZPhiPG.OpenSmooth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {i t : ℕ} {τ : MRep k (i + 1)} {σ : GRep k (t + 1)}
end GlobalTheory.CompanionTheory.BZPhiPG.OpenSmooth
namespace GlobalTheory.CompanionTheory.BZPhiPG
end GlobalTheory.CompanionTheory.BZPhiPG
end


