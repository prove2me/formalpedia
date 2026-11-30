-- Prove2me | Definitions.hex_72.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfNormLtOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:41:58.62445+00:00
-- url     : https://prove2.me/theorems/729d9a33-28f0-5525-b8e2-eab4cffd6fb5
-- title:
--   Eq Zero Of Norm Lt One
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Norm Lt One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfNormLtOne.lean

import Mathlib
import Definitions.hex_02.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalDegreeLower
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts GlobalTheory.BlockSizes
namespace GlobalTheory.StdMassLower
section
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E]
end
end GlobalTheory.StdMassLower


