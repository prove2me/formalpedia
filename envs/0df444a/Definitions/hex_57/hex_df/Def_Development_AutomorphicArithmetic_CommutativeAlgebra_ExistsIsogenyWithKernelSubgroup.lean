-- Prove2me | Definitions.hex_57.hex_df.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsogenyWithKernelSubgroup
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIsogenyWithKernelSubgroup
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:36:47.302412+00:00
-- url     : https://prove2.me/theorems/57dfdc01-4275-5040-a3dc-711cb7e02047
-- title:
--   Exists Isogeny With Kernel Subgroup
-- statement:
--   Definitions and structural lemmas for Exists Isogeny With Kernel Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIsogenyWithKernelSubgroup.lean

import Definitions.hex_3c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiholomorphicLiftSystem
import Definitions.hex_e8.hex_88.Def_Development_AutomorphicArithmetic_SpecialMaps_QuotObjDefs
import Definitions.hex_3d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSystemRealStructure
import Definitions.hex_a4.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsTypeTjPIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel UpperTheory.QO
attribute [local instance] ptModuleWvs


