-- Prove2me | Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T18:39:17.694902+00:00
-- url     : https://prove2.me/theorems/461bb2e7-8a42-5b37-8cd3-9064521e1821
-- title:
--   Mul Vec Mem Lat S
-- statement:
--   Definitions and structural lemmas for Mul Vec Mem Lat S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MulVecMemLatS.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.Inter
section General
variable {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
end General
section Retr
variable {O K : Type} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
end Retr
end GlobalTheory.St.G.Inter


