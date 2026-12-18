-- Prove2me | Definitions.hex_da.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleAdelicPointStepZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleAdelicPointStepZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:35:51.997791+00:00
-- url     : https://prove2.me/theorems/da806a0d-1cc9-573e-95eb-b47694719c96
-- title:
--   Lattice Tuple Adelic Point Step Zero Statement
-- statement:
--   Definitions and structural lemmas for Lattice Tuple Adelic Point Step Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleAdelicPointStepZeroStatement.lean

import Mathlib
import Definitions.hex_f5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleAdelicPointStepZero
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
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


