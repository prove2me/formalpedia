-- Prove2me | Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T06:07:32.135746+00:00
-- url     : https://prove2.me/theorems/13ea0337-a8ea-49dc-a960-90ba0d8074ff
-- title:
--   Is The Rec Of Is Rec
-- statement:
--   Definitions and structural lemmas for Is The Rec Of Is Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsTheRecOfIsRec.lean

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.TheRec
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
def IsTheRec (h : IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h) : Prop :=
  IsRecLit h rc ∧ ∀ rc' : IrrGL (w.adicCompletion E) → WD h, IsRecLit h rc' → rc' = rc
def RecUnique : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
    (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (rc rc' : IrrGL (w.adicCompletion E) → WD h),
    IsRecLit h rc → IsRecLit h rc' → rc' = rc
end GlobalTheory.TheRec
end


