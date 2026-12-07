-- Prove2me | Definitions.hex_ce.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm4OfRowsA
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm4OfRowsA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:01.453916+00:00
-- url     : https://prove2.me/theorems/ce6b1e48-ad0c-5d35-ac05-f3339362b418
-- title:
--   Adm4 Of Rows A
-- statement:
--   Definitions and structural lemmas for Adm4 Of Rows A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/Adm4OfRowsA.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_20.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNeAlt
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharIntegral
import Definitions.hex_3d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuIntOfCharTied
import Definitions.hex_e5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnrAtOfMulLeft
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_97.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameRamifiedTypeAtPlaceStatement
import Definitions.hex_8d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameBlockTypeAtSplitPlaceStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProductStatement
import Definitions.hex_eb.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockTypeVectorIrreducibleSplitsAsProductStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
namespace GlobalTheory.TypesAtPin
end GlobalTheory.TypesAtPin


