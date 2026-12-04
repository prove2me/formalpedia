-- Prove2me | Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:12.52188+00:00
-- url     : https://prove2.me/theorems/d29d49b1-b0e7-5612-acfa-f639b575db69
-- title:
--   Exists Ne Zero Of Tw Orb Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Ne Zero Of Tw Orb Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNeZeroOfTwOrbNeZero.lean

import Mathlib
import Definitions.hex_d3.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeLevelFamilyIff
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open scoped Classical TensorProduct
namespace GlobalTheory.BCT
end GlobalTheory.BCT


