-- Prove2me | Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:00:06.139208+00:00
-- url     : https://prove2.me/theorems/eee2e419-c35f-548d-b0cf-07e16c82a099
-- title:
--   Phi Preserves Isomorphism
-- statement:
--   Definitions and structural lemmas for Phi Preserves Isomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPreservesIsomorphism.lean

import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.LeibOrd
section twEquiv
variable {G M V W : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
end twEquiv
end GlobalTheory.CompanionTheory.LeibOrd
end


