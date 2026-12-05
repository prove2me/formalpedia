-- Prove2me | Definitions.hex_12.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumps
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisCompatibilityOfJumps
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T23:07:29.34561+00:00
-- url     : https://prove2.me/theorems/12db5e50-f8a5-58cf-834a-cf4447f2a0e9
-- title:
--   Galois Compatibility Of Jumps
-- statement:
--   Definitions and structural lemmas for Galois Compatibility Of Jumps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/GaloisCompatibilityOfJumps.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_d1.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HtCard_dc8d0288cd3c1f6b
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_a0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDescent
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_60.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqAlgebraMapOfCharpoly
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WdConjAbove
import Definitions.hex_54.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightDirectSumStatement
import Definitions.hex_80.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamWeightTwistCharacterStatement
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
namespace GlobalTheory.TieGalAssembly
end GlobalTheory.TieGalAssembly


