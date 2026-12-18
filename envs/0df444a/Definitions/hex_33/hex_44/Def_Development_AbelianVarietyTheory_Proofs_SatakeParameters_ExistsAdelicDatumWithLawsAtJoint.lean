-- Prove2me | Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicDatumWithLawsAtJoint
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicDatumWithLawsAtJoint
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T02:42:23.493476+00:00
-- url     : https://prove2.me/theorems/3344e43e-b477-52e6-8829-e30531e9bfce
-- title:
--   Exists Adelic Datum With Laws At Joint
-- statement:
--   Definitions and structural lemmas for Exists Adelic Datum With Laws At Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAdelicDatumWithLawsAtJoint.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_18.hex_77.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicChainDatumCharacterLawsJointKernelStatement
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


