-- Prove2me | Definitions.hex_34.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T07:16:10.901853+00:00
-- url     : https://prove2.me/theorems/34cb2dce-606d-50ba-8c2b-7faf1c380525
-- title:
--   Gp Proj Unipotent Surjective
-- statement:
--   Definitions and structural lemmas for Gp Proj Unipotent Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GpProjUnipotentSurjective.lean

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_cf.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenFixedOfSubgroup
import Definitions.hex_94.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirProjEqOneOfMem
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
noncomputable section
namespace GlobalTheory.CompanionTheory.BZMir.GpExists
section Entries
variable {k : Type} [Field k]
end Entries
end GlobalTheory.CompanionTheory.BZMir.GpExists
namespace GlobalTheory.CompanionTheory.BZMir
open GpExists
end GlobalTheory.CompanionTheory.BZMir
end


