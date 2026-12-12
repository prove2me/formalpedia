-- Prove2me | Definitions.hex_56.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsGaloisCoverNoetherianBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsGaloisCoverNoetherianBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:17:44.293691+00:00
-- url     : https://prove2.me/theorems/56b6ce37-a21f-5b2c-adac-303dc4702d3b
-- title:
--   Abelian Scheme Descends Galois Cover Noetherian Base Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Descends Galois Cover Noetherian Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeDescendsGaloisCoverNoetherianBaseStatement.lean

import Mathlib
import Definitions.hex_b2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsGaloisCoverNoetherianBase
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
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
open GlobalTheory.ZM GlobalTheory.SiegLev GlobalTheory.SiegelTor
open scoped CategoryTheory.Obj


