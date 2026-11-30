-- Prove2me | Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:06:14.673077+00:00
-- url     : https://prove2.me/theorems/204bc0fd-d490-5aea-a7c6-229c9cd9912d
-- title:
--   Le Of Isotropic Signature
-- statement:
--   Definitions and structural lemmas for Le Of Isotropic Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfIsotropicSignature.lean

import Mathlib
import Definitions.hex_31.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.ThetaInner
open scoped InnerProductSpace
open Matrix
namespace GlobalTheory.WittSignature
end GlobalTheory.WittSignature


