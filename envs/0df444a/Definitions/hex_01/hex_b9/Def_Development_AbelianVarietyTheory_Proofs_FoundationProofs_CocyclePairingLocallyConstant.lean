-- Prove2me | Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairingLocallyConstant
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairingLocallyConstant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T10:40:06.149524+00:00
-- url     : https://prove2.me/theorems/01b9b11c-af9a-5fa9-b0ce-ad0789e3dca5
-- title:
--   Cocycle Pairing Locally Constant
-- statement:
--   Definitions and structural lemmas for Cocycle Pairing Locally Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CocyclePairingLocallyConstant.lean

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
namespace GlobalTheory.Ord2.XiCoc
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
end GlobalTheory.Ord2.XiCoc
end


