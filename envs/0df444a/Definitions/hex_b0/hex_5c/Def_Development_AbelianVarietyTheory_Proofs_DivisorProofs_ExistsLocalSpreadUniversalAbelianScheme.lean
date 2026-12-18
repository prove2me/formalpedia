-- Prove2me | Definitions.hex_b0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSpreadUniversalAbelianScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSpreadUniversalAbelianScheme
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:37:46.533504+00:00
-- url     : https://prove2.me/theorems/b05ca6b4-10da-57de-a157-d8db33b41901
-- title:
--   Exists Local Spread Universal Abelian Scheme
-- statement:
--   Definitions and structural lemmas for Exists Local Spread Universal Abelian Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalSpreadUniversalAbelianScheme.lean

import Mathlib
import Definitions.hex_c8.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UOver
import Definitions.hex_05.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSysUOver
import Definitions.hex_a8.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitIntCastStalkIff
import Definitions.hex_6e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartRatLift
import Definitions.hex_b6.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonBaseChangeOfUOver
import Definitions.hex_90.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticLevelExtendsNoetherianNormalDomain
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOnAffineOpenFinitelyGenerated
import Definitions.hex_ea.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolAVDimEqOfGrpPullbackField
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleSymmetryHypothesisExtendsNormalAffineC
import Definitions.hex_c2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizedAbelianVarietyPullbackAffineOpen
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ZH GlobalTheory.UPoinc GlobalTheory.UCovSep
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UCovSep.LocalSpread
open GlobalTheory.Points
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.UCovSep.LocalSpread


