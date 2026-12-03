-- Prove2me | Definitions.hex_6f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValApplySubLtOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:17:23.224935+00:00
-- url     : https://prove2.me/theorems/6f297080-b4d4-5b70-a3f4-0e4c2fd6e46d
-- title:
--   Val Apply Sub Lt One
-- statement:
--   Definitions and structural lemmas for Val Apply Sub Lt One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValApplySubLtOne.lean

import Mathlib
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_b4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsValuationSubringIntegralClosureCompleteDVR
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_6a.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeNormTransport
import Theorems.hex_f9.hex_5f.Thm_GlobalTheory_LN_isIntegral_or_isIntegral_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual GlobalTheory.CMVal GlobalTheory.HeckeGal IsLocalRing
namespace GlobalTheory.ToricRational
section Inertia
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
def intBar : ValuationSubring (AlgebraicClosure (FractionRing O)) :=
  ⟨(integralClosure O _).toSubring, fun x => GlobalTheory.LN.isIntegral_or_isIntegral_inv O _ x⟩
variable {O}
end Inertia
section Fourier
end Fourier
section Values
variable {E : Type} [Field E] [NumberField E]
end Values
end GlobalTheory.ToricRational


