-- Prove2me | Definitions.hex_19.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvCoordsIsBasisAtBaseLatticeOfStdCompanionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvCoordsIsBasisAtBaseLatticeOfStdCompanionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T23:17:37.5277+00:00
-- url     : https://prove2.me/theorems/195fee85-61eb-5522-9f18-db9a358c15f3
-- title:
--   Inv Coords Is Basis At Base Lattice Of Std Companion Statement
-- statement:
--   Definitions and structural lemmas for Inv Coords Is Basis At Base Lattice Of Std Companion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/InvCoordsIsBasisAtBaseLatticeOfStdCompanionStatement.lean

import Mathlib
import Definitions.hex_a4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvCoordsIsBasisAtBaseLatticeOfStdCompanion
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


