-- Prove2me | Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumMovedLatticeTuple
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumMovedLatticeTuple
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:31:02.295509+00:00
-- url     : https://prove2.me/theorems/809fba6f-af84-5466-b62d-04701d66689f
-- title:
--   Moved Datum Moved Lattice Tuple
-- statement:
--   Definitions and structural lemmas for Moved Datum Moved Lattice Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MovedDatumMovedLatticeTuple.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_64.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumPairEqAdelicDatumTwoPointsStatement
import Definitions.hex_79.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleChartEqOfSameComponentStatement
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_f3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmpFamMemFunMod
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
namespace GlobalTheory.TwV.Xc
end GlobalTheory.TwV.Xc


