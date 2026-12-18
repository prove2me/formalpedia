-- Prove2me | Definitions.hex_07.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeSucc
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeSucc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:56:25.695378+00:00
-- url     : https://prove2.me/theorems/073d154e-22dd-5c52-9e35-995c51a502c4
-- title:
--   Frame Local Lattice Span Kernel Lattice Succ
-- statement:
--   Definitions and structural lemmas for Frame Local Lattice Span Kernel Lattice Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrameLocalLatticeSpanKernelLatticeSucc.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_c3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleBasesSpanAtPlacesStatement
import Definitions.hex_a4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleChartSuccEqComponentChartStatement
import Definitions.hex_82.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleAdelicPointStepSuccStatement
import Definitions.hex_48.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeFirstFactorLatticeTuplePointStatement
import Definitions.hex_e7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GidxFacts
import Definitions.hex_c9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsOrthCoToLEOfCTMulSelf
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitNatCastOfCoprimeLocal
import Definitions.hex_9c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColSpanMapMulVecLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 2000000


