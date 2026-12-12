-- Prove2me | Definitions.hex_ae.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtendsAtStalkAgreeingOnOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtendsAtStalkAgreeingOnOpenStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:56:08.119466+00:00
-- url     : https://prove2.me/theorems/ae846e68-a6e1-5f0b-9a71-4ffd67d5f16e
-- title:
--   Semi Abelian Hom Extends At Stalk Agreeing On Open Statement
-- statement:
--   Definitions and structural lemmas for Semi Abelian Hom Extends At Stalk Agreeing On Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiAbelianHomExtendsAtStalkAgreeingOnOpenStatement.lean

import Mathlib
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtendsAtStalkAgreeingOnOpen
import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_d8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtendsFromGenericFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj


