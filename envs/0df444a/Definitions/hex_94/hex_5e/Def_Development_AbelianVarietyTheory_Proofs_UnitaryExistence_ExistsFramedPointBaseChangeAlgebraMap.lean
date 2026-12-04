-- Prove2me | Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T14:19:30.346485+00:00
-- url     : https://prove2.me/theorems/945e74ac-24cf-59eb-92b4-87f5604f6ab7
-- title:
--   Exists Framed Point Base Change Algebra Map
-- statement:
--   Definitions and structural lemmas for Exists Framed Point Base Change Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsFramedPointBaseChangeAlgebraMap.lean

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointEigenbasisBaseChangeStatement
import Definitions.hex_a1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueScaledBaseChangeFibreSectionStatement
import Definitions.hex_4a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionNonvanishingIff
import Definitions.hex_30.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZeroStatement
import Definitions.hex_44.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGeneratesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
namespace GlobalTheory.Frames.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.Frames.FramedBaseChange


