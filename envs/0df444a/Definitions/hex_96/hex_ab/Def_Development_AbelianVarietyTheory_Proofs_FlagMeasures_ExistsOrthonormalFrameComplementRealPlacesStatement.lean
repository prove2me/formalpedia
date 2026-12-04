-- Prove2me | Definitions.hex_96.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:48:54.529897+00:00
-- url     : https://prove2.me/theorems/96aba756-1200-5919-b2b2-52a91051bd63
-- title:
--   Exists Orthonormal Frame Complement Real Places Statement
-- statement:
--   Definitions and structural lemmas for Exists Orthonormal Frame Complement Real Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalFrameComplementRealPlacesStatement.lean

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameComplementRealPlaces
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


