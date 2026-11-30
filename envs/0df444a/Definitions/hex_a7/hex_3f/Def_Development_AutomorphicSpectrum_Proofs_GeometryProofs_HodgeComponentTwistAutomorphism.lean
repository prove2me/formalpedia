-- Prove2me | Definitions.hex_a7.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphism
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphism
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:08:28.595506+00:00
-- url     : https://prove2.me/theorems/a73fd5e8-54d1-5e42-80ab-95f03e674358
-- title:
--   Hodge Component Twist Automorphism
-- statement:
--   Definitions and structural lemmas for Hodge Component Twist Automorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeComponentTwistAutomorphism.lean

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_50.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistModelsCommonPointStatement
import Definitions.hex_40.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsoTransportStatement
import Definitions.hex_d0.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCompatibleLieModelStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.FrameRebase
def sabRebase {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
    {t' : SAB H S'} {t : SAB H S} {f f' : S' ⟶ S} (m : SABMap t' t f) (h : f = f') : SABMap t' t f' :=
  h ▸ m
end GlobalTheory.CompanionTheory.Ar.FrameRebase


