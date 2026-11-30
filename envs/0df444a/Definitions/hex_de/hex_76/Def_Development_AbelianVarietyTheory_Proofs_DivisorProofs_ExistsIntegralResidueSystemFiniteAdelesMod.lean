-- Prove2me | Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesMod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:35.668953+00:00
-- url     : https://prove2.me/theorems/de76a676-b748-568a-94ff-276ddd23fe9a
-- title:
--   Exists Integral Residue System Finite Adeles Mod
-- statement:
--   Definitions and structural lemmas for Exists Integral Residue System Finite Adeles Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralResidueSystemFiniteAdelesMod.lean

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
namespace GlobalTheory.CMVal.LatEnt.Res
open GlobalTheory.CMVal.PicFin
end GlobalTheory.CMVal.LatEnt.Res


