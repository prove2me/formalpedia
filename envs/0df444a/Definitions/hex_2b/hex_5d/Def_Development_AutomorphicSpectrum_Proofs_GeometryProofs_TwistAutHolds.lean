-- Prove2me | Definitions.hex_2b.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHolds
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistAutHolds
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:59:32.251267+00:00
-- url     : https://prove2.me/theorems/2b5ddbf3-3be3-5080-8beb-a8cac334d04a
-- title:
--   Twist Aut Holds
-- statement:
--   Definitions and structural lemmas for Twist Aut Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistAutHolds.lean

import Mathlib
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d5.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistInverseIsoStatement
import Definitions.hex_e1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistIsoNonemptyStatement
import Definitions.hex_cb.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ObjMapCompStatement
import Definitions.hex_b2.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistObjMapFunctorialStatement
import Definitions.hex_06.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistOkAllStatement
import Definitions.hex_55.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliTwistAutomorphismStatement
import Definitions.hex_7d.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModuliIsReducedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.TwistAutProof
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar.TwistAutProof


