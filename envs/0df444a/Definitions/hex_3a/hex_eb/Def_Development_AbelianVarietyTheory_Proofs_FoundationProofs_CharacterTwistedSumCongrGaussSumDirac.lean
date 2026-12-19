-- Prove2me | Definitions.hex_3a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTwistedSumCongrGaussSumDirac
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterTwistedSumCongrGaussSumDirac
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T15:20:26.990908+00:00
-- url     : https://prove2.me/theorems/3aeb656d-6d47-5181-98d3-32e6fa4974fe
-- title:
--   Character Twisted Sum Congr Gauss Sum Dirac
-- statement:
--   Definitions and structural lemmas for Character Twisted Sum Congr Gauss Sum Dirac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CharacterTwistedSumCongrGaussSumDirac.lean

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_a0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPrimCharMulRootPowModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
noncomputable section
namespace GlobalTheory.KZ.Cmp.ChD
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.KZ.Cmp.ChD


