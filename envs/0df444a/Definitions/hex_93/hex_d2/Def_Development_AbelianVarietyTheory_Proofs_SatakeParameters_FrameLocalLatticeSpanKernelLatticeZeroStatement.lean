-- Prove2me | Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeZeroStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:15:41.226007+00:00
-- url     : https://prove2.me/theorems/93d296d9-1c43-5931-a962-230213114d47
-- title:
--   Frame Local Lattice Span Kernel Lattice Zero Statement
-- statement:
--   Definitions and structural lemmas for Frame Local Lattice Span Kernel Lattice Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrameLocalLatticeSpanKernelLatticeZeroStatement.lean

import Mathlib
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrameLocalLatticeSpanKernelLatticeZero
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


