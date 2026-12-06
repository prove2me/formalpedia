-- Prove2me | Definitions.hex_54.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumpsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumpsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:58:57.815985+00:00
-- url     : https://prove2.me/theorems/5448f60b-d4c8-511d-af24-33562e5b31cf
-- title:
--   Galois Compatibility Of Jumps Statement
-- statement:
--   Definitions and structural lemmas for Galois Compatibility Of Jumps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisCompatibilityOfJumpsStatement.lean

import Mathlib
import Definitions.hex_12.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumps
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


