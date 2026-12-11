-- Prove2me | Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisTorsionOfWeilPairingFieldStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisTorsionOfWeilPairingFieldStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T21:55:25.520015+00:00
-- url     : https://prove2.me/theorems/c418e701-9fbf-53d4-8fdd-38cedbc33d68
-- title:
--   Basis Torsion Of Weil Pairing Field Statement
-- statement:
--   Definitions and structural lemmas for Basis Torsion Of Weil Pairing Field Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BasisTorsionOfWeilPairingFieldStatement.lean

import Mathlib
import Definitions.hex_7c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BasisTorsionOfWeilPairingField
import Mathlib
import Definitions.hex_3f.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SRelOneOneIff
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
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


