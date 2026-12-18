-- Prove2me | Definitions.hex_0f.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePair
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteAwayOfPositivePair
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:31:27.588053+00:00
-- url     : https://prove2.me/theorems/0fea4f78-e32a-5fc8-8cef-f85a694f473d
-- title:
--   Kernel Site Away Of Positive Pair
-- statement:
--   Definitions and structural lemmas for Kernel Site Away Of Positive Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteAwayOfPositivePair.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_f1.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPrimeUnderFirstFactorAtPlaceOverPStatement
import Definitions.hex_c2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeNotStable
import Definitions.hex_8b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsNormOneIdeleOrderOneTrivialElsewhereStatement
import Definitions.hex_27.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationInverseHalfDifferentEqOneUnramifiedStatement
import Definitions.hex_5c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_VEqKZeroOfNormOne
import Definitions.hex_0e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteScalarsAgreeAwayFromPlaceStatement
import Definitions.hex_af.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReaderLevelBadPrimesCoprimeResidueCharStatement
import Definitions.hex_76.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOffPrimeKernelLatticesOfAgreeAwayStatement
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleFrameMatricesEqOfSameComponentStatement
import Definitions.hex_11.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwoUnitsAtPlaceUniformizingIdeleStatement
import Definitions.hex_2f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedDatumEqOfLatticeTuplesAgreeAwayStatement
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
namespace GlobalTheory.TwV.Xc.AwayInd
end GlobalTheory.TwV.Xc.AwayInd


