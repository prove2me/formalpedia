-- Prove2me | Definitions.hex_c3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFgForallOverLbIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:14.42848+00:00
-- url     : https://prove2.me/theorems/c32c311c-3fb6-4472-a955-74142a83d319
-- title:
--   Exists Fg Forall Over Lb Iso
-- statement:
--   Definitions and structural lemmas for Exists Fg Forall Over Lb Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsFgForallOverLbIso.lean

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_bc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyIsLimitBaseChange
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory
namespace Spread
section Bundles
variable {W X X' Y Z : Scheme.{0}}
end Bundles
variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {B Z S : Scheme.{0}} (pB : B ⟶ Sp k) [QuasiCompact pB]
  [QuasiSeparated pB] (q : Z ⟶ S) [LocallyOfFinitePresentation q]
end Spread
namespace PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end PureType
end GlobalTheory


