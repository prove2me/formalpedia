-- Prove2me | Definitions.hex_1a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineToAbelianVarietyConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineToAbelianVarietyConst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:13:10.664773+00:00
-- url     : https://prove2.me/theorems/1a281539-cfbc-55f3-8449-63c38743755d
-- title:
--   Projective Line To Abelian Variety Const
-- statement:
--   Definitions and structural lemmas for Projective Line To Abelian Variety Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveLineToAbelianVarietyConst.lean

import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_b4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInvOfFamMap
import Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSetOfChartsMemStatement
import Definitions.hex_41.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartMapIntoAffineConstStatement
import Definitions.hex_35.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreLineOverSurjectionStatement
import Definitions.hex_d1.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineLineMorphismConstantOfConstOnNonzeroStatement
import Definitions.hex_e8.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PuncturedLineOpenCofiniteStatement
import Definitions.hex_fd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveLineChartFamiliesAgreeOnOverlapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LineConst
open Polynomial
end GlobalTheory.LineConst


