-- Prove2me | Definitions.hex_4d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfGaloisDescendedDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfGaloisDescendedDataStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T22:14:26.911143+00:00
-- url     : https://prove2.me/theorems/4d18c9a8-f629-5600-8126-db47e1c08345
-- title:
--   Exists Siegel Object Of Galois Descended Data Statement
-- statement:
--   Definitions and structural lemmas for Exists Siegel Object Of Galois Descended Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelObjectOfGaloisDescendedDataStatement.lean

import Mathlib
import Definitions.hex_f0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelObjectOfGaloisDescendedData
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


