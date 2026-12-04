-- Prove2me | Definitions.hex_6a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsotyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsotyStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:49:20.216231+00:00
-- url     : https://prove2.me/theorems/6abf587d-2045-5c74-80ab-84fcc2854cd9
-- title:
--   Exists Local Component Eigenvector At Split Place Isoty Statement
-- statement:
--   Definitions and structural lemmas for Exists Local Component Eigenvector At Split Place Isoty Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponentEigenvectorAtSplitPlaceIsotyStatement.lean

import Mathlib
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsoty
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_74.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsotypicPartSpannedBySplitPlaceLocalComponentStatement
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


