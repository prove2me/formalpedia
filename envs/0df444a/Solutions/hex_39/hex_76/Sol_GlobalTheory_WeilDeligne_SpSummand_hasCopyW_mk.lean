-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.SpSummand.hasCopyW_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:17.414256+00:00
-- url     : https://prove2.me/submissions/f5977e21-4116-4b6d-b811-2362aa8eefb2

import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BijectiveOfIntertwining
import Definitions.hex_5c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemOfLpCharLpSpEqSumList
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_WeilDeligne_SpSummand_HasCopy_of_iso
import Theorems.hex_9d.hex_e9.Thm_GlobalTheory_WeilDeligne_SpSummand_PowZero_of_iso
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.SpSummand
open TensorProduct Module
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
variable (ρ : Representation ℂ (Weil h) V) (k : ℕ) (c : Weil h → ℂ)
variable {ρ k c}
namespace GlobalTheory.WeilDeligne.SpSummand
theorem _root_.solution (b : WDRep h U) : HasCopyW ρ k c (WD.mk b) ↔ HasCopy ρ k c b :=
  ⟨fun ⟨_, _, e, H⟩ => H.of_iso (WD.mk_eq_mk.1 e),
    fun H => ⟨_, (WD.std b).2, WD.sound (WD.iso_std b).symm, H.of_iso (WD.iso_std b)⟩⟩
end GlobalTheory.WeilDeligne.SpSummand
