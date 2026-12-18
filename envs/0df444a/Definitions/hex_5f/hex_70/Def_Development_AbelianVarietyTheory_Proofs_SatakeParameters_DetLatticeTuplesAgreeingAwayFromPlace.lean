-- Prove2me | Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetLatticeTuplesAgreeingAwayFromPlace
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetLatticeTuplesAgreeingAwayFromPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:53:38.888498+00:00
-- url     : https://prove2.me/theorems/5f70a63f-72a2-533b-b9ba-26d834c9bf4e
-- title:
--   Det Lattice Tuples Agreeing Away From Place
-- statement:
--   Definitions and structural lemmas for Det Lattice Tuples Agreeing Away From Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DetLatticeTuplesAgreeingAwayFromPlace.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiAMemRange
import Definitions.hex_f5.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntUOfOneOffOrdA
import Definitions.hex_bb.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTuplePointDetNormOneOrderEqNegLengthStatement
import Definitions.hex_51.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointsAgreeAwayOfLatticeTuplesAgreeAwayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 4000000


