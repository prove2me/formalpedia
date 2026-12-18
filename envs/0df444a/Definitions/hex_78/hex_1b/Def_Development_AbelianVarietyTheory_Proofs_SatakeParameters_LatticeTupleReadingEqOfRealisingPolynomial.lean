-- Prove2me | Definitions.hex_78.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleReadingEqOfRealisingPolynomial
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleReadingEqOfRealisingPolynomial
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:39:23.784939+00:00
-- url     : https://prove2.me/theorems/781bcad8-c1ff-56e5-ae6f-8723d2c0d701
-- title:
--   Lattice Tuple Reading Eq Of Realising Polynomial
-- statement:
--   Definitions and structural lemmas for Lattice Tuple Reading Eq Of Realising Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleReadingEqOfRealisingPolynomial.lean

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_1f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealAtSuccIffDecompositionValuesStatement
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleSuccLevelPointIsComponentPointInCharStatement
import Definitions.hex_6d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleDecompositionOccursInFamilyStatement
import Definitions.hex_3c.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open Formalism.MainNotions.G.CmpJ.PStabEq
namespace GlobalTheory.TwV.DelA
end GlobalTheory.TwV.DelA
end


