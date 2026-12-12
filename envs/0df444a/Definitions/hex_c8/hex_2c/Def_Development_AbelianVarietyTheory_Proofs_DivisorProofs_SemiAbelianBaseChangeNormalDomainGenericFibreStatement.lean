-- Prove2me | Definitions.hex_c8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianBaseChangeNormalDomainGenericFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianBaseChangeNormalDomainGenericFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:09:17.143125+00:00
-- url     : https://prove2.me/theorems/c82cecbd-be5b-5f68-a169-bfbf0ad414f2
-- title:
--   Semi Abelian Base Change Normal Domain Generic Fibre Statement
-- statement:
--   Definitions and structural lemmas for Semi Abelian Base Change Normal Domain Generic Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianBaseChangeNormalDomainGenericFibreStatement.lean

import Mathlib
import Definitions.hex_32.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianBaseChangeNormalDomainGenericFibre
import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
import Definitions.hex_19.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLineBundleGeneratorExtendingDensePart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


