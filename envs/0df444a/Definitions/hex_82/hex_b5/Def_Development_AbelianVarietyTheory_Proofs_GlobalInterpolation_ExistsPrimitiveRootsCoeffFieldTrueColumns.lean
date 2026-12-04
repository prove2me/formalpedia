-- Prove2me | Definitions.hex_82.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimitiveRootsCoeffFieldTrueColumns
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimitiveRootsCoeffFieldTrueColumns
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T07:07:26.430018+00:00
-- url     : https://prove2.me/theorems/82b5d3d0-f5f3-5b3d-ba1f-7af81667ee89
-- title:
--   Exists Primitive Roots Coeff Field True Columns
-- statement:
--   Definitions and structural lemmas for Exists Primitive Roots Coeff Field True Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsPrimitiveRootsCoeffFieldTrueColumns.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColRootsExistsPrimitiveRoots
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


