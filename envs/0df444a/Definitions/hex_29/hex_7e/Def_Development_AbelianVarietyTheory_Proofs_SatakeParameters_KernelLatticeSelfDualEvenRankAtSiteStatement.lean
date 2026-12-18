-- Prove2me | Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeSelfDualEvenRankAtSiteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeSelfDualEvenRankAtSiteStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T22:39:50.026058+00:00
-- url     : https://prove2.me/theorems/297e2ae9-b63a-5d89-a5b1-28dbeb1680bc
-- title:
--   Kernel Lattice Self Dual Even Rank At Site Statement
-- statement:
--   Definitions and structural lemmas for Kernel Lattice Self Dual Even Rank At Site Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelLatticeSelfDualEvenRankAtSiteStatement.lean

import Mathlib
import Definitions.hex_8d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeSelfDualEvenRankAtSite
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


