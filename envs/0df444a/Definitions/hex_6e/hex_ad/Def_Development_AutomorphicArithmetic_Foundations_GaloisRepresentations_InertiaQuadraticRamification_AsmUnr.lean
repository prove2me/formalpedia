-- Prove2me | Definitions.hex_6e.hex_ad.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_AsmUnr
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_AsmUnr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:07:32.429929+00:00
-- url     : https://prove2.me/theorems/6ead90b9-ad8e-5ab0-aaf1-6d7dc9b987f6
-- title:
--   Asm Unr
-- statement:
--   Definitions and structural lemmas for Asm Unr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/AsmUnr.lean

import Mathlib
import Definitions.hex_28.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_UnrCharAtOf
import Definitions.hex_93.hex_c2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_QuadraticCharTwistOfExistsOfInfinity
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSolvableCmExtensionSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.UnitaryBC
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
def UnrSplit : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (w : HeightOneSpectrum (𝓞 E)), IsSplitAt w → ∀ f : ℕ, 0 < f → ∀ S : Set (HeightOneSpectrum (𝓞 E)), S.Finite →
    ∃ X : Fld E Ω, Tower S X ∧
      (∀ A : ValuationSubring Ω, IsPlaceOver A w → (∀ τ ∈ Ine (F := E) A, Fixes (F := E) X.K τ) ∧
        ∀ w' : HeightOneSpectrum (𝓞 X.K), IsPlaceOver A w' → normV w' = normV w ^ f) ∧
      ∀ u : HeightOneSpectrum (𝓞 E), ¬ IsSplitAt u → ∀ A : ValuationSubring Ω, IsPlaceOver A u →
        ∀ τ ∈ Ine (F := E) A, Fixes (F := E) X.K τ
end UpperTheory.Gal.UnramifiedFromSplittingCriterion


