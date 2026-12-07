-- Prove2me | Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusSemisimplificationWeilDeligneRestricts
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusSemisimplificationWeilDeligneRestricts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:35:01.051782+00:00
-- url     : https://prove2.me/theorems/9f6edbbb-b87d-5e55-b6f3-e515c3500967
-- title:
--   Frobenius Semisimplification Weil Deligne Restricts
-- statement:
--   Definitions and structural lemmas for Frobenius Semisimplification Weil Deligne Restricts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusSemisimplificationWeilDeligneRestricts.lean

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVZpowDegEq
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeilGroupRestrictExtensionStatement
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RestrictsExists
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
namespace GlobalTheory.AboveL
end GlobalTheory.AboveL


