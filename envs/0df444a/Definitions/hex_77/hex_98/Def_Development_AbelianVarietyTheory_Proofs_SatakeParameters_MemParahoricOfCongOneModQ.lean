-- Prove2me | Definitions.hex_77.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfCongOneModQ
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfCongOneModQ
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T12:26:14.765722+00:00
-- url     : https://prove2.me/theorems/7798079a-0a08-5d9b-968e-f71608990e9a
-- title:
--   Mem Parahoric Of Cong One Mod Q
-- statement:
--   Definitions and structural lemmas for Mem Parahoric Of Cong One Mod Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfCongOneModQ.lean

import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
namespace GlobalTheory.ParahoricOfCong
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
end GlobalTheory.ParahoricOfCong


