-- Prove2me | Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T18:35:30.852608+00:00
-- url     : https://prove2.me/theorems/05e41b8c-258c-561e-93ae-226a379e324e
-- title:
--   Exists Has Satake Of Unr T
-- statement:
--   Definitions and structural lemmas for Exists Has Satake Of Unr T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHasSatakeOfUnrT.lean

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_a0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSphericalIffUnrOfLawsT
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CuspRep.ParLawsT
end GlobalTheory.CuspRep.ParLawsT
namespace GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.CuspRep.ParLaws
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
end GlobalTheory.CuspRep.ParLawsT
namespace GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.CuspRep.ParLaws
end GlobalTheory.CuspRep.ParLawsT
end


