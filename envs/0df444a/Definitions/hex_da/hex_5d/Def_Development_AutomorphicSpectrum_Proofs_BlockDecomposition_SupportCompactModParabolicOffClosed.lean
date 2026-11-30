-- Prove2me | Definitions.hex_da.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportCompactModParabolicOffClosed
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportCompactModParabolicOffClosed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T07:17:15.47894+00:00
-- url     : https://prove2.me/theorems/da5dec29-5a24-59b9-9843-2ba71d97bf44
-- title:
--   Support Compact Mod Parabolic Off Closed
-- statement:
--   Definitions and structural lemmas for Support Compact Mod Parabolic Off Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportCompactModParabolicOffClosed.lean

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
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
namespace GlobalTheory.CompanionTheory.BZPhiPG.SuppOff
section Abstract
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]
end Abstract
end GlobalTheory.CompanionTheory.BZPhiPG.SuppOff


