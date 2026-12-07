-- Prove2me | Definitions.hex_e5.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_AllCoreOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_AllCoreOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:56.544893+00:00
-- url     : https://prove2.me/theorems/e5b5080b-d795-5f7d-8a94-5a0c834e6a08
-- title:
--   All Core Of
-- statement:
--   Definitions and structural lemmas for All Core Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/AllCoreOf.lean

import Mathlib
import Definitions.hex_69.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_CoreAtIffRowAt
import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_cc.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_GoodLifts_OfIsGood
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.UnitaryBC
namespace UpperTheory.Gal.TP
def InertOK (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 E), ¬ IsSplitAt w →
    (2 : 𝓞 (maximalRealSubfield E)) ∉ (w.under (𝓞 (maximalRealSubfield E))).asIdeal ∧
      3 < Ideal.absNorm (w.under (𝓞 (maximalRealSubfield E))).asIdeal ∧
      ¬ differentIdeal ℤ (𝓞 (maximalRealSubfield E)) ≤ (w.under (𝓞 (maximalRealSubfield E))).asIdeal
def TwoUpOK : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    (∃ x : E, ∃ d : ℕ, 0 < d ∧ x ^ 2 = -(d : E)) → Even (Module.finrank ℚ (maximalRealSubfield E)) → InertOK E →
    ∀ n : ℕ, 1 ≤ n → Even n → Sub.TwoUp E n
def AllCore : Prop :=
  GlobalTheory.Row9.CoreU → ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ), GlobalTheory.Row9.FieldOK l E → InertOK E → ∀ n : ℕ, 1 ≤ n → CoreAt E Ω ι n
end UpperTheory.Gal.TP
end


