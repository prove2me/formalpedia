-- Prove2me | Definitions.hex_73.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:56:35.768129+00:00
-- url     : https://prove2.me/theorems/73e4f436-419d-59ac-b387-039f752b2a23
-- title:
--   Local Span Of Lattice At Place Eq For Almost All Places
-- statement:
--   Definitions and structural lemmas for Local Span Of Lattice At Place Eq For Almost All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G
section Global
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end Global
section Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end Local
end GlobalTheory.St.G
end


