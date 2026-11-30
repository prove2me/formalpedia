-- Prove2me | Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValuesOfDiscrFormula
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:48:07.850366+00:00
-- url     : https://prove2.me/theorems/599063c3-9283-4861-ae78-d0daec1c6251
-- title:
--   Values Of Discr Formula
-- statement:
--   Definitions and structural lemmas for Values Of Discr Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ValuesOfDiscrFormula.lean

import Mathlib
import Definitions.hex_e8.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_DiffAtOddSt
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
import Definitions.hex_7a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuadraticFieldDiscPrimeThreeModFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid IntermediateField
open ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
namespace GlobalTheory.DifferentExponentCompare
section Dictionary
variable {E : Type} [Field E] [NumberField E]
end Dictionary
def ValueAtTwo : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (e : ℕ),
    Module.finrank ℚ E = 2 ^ (e + 2) → rootDiscrVal_vp E 2 = (e : ℚ) + 1 - 1 / (2 : ℚ) ^ e →
    ∀ P : HeightOneSpectrum (𝓞 E), ((2 : ℕ) : 𝓞 E) ∈ P.asIdeal →
      vd_vp 2 P = (e : ℚ) + 1 - 1 / (2 : ℚ) ^ e
def ValueHalf : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (e ℓ : ℕ), ℓ.Prime →
    Module.finrank ℚ E = 2 ^ (e + 2) → rootDiscrVal_vp E ℓ = 1 / 2 →
    ∀ P : HeightOneSpectrum (𝓞 E), (ℓ : 𝓞 E) ∈ P.asIdeal → vd_vp ℓ P = 1 / 2
end GlobalTheory.DifferentExponentCompare


