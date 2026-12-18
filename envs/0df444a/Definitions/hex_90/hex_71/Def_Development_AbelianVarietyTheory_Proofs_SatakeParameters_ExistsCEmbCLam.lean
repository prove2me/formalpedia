-- Prove2me | Definitions.hex_90.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCEmbCLam
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCEmbCLam
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:39:28.564585+00:00
-- url     : https://prove2.me/theorems/90710037-8e77-51e7-9c7b-8cea164dd600
-- title:
--   Exists CEmb CLam
-- statement:
--   Definitions and structural lemmas for Exists CEmb CLam, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCEmbCLam.lean

import Mathlib
import Definitions.hex_3f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SigWSubPowDvd
import Definitions.hex_4d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumberFieldEmbMemAlgebraicClosure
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
namespace GlobalTheory.TwV
end GlobalTheory.TwV


