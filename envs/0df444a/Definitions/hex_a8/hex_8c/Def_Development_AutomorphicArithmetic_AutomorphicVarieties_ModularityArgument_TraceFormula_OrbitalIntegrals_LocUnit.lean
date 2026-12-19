-- Prove2me | Definitions.hex_a8.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_LocUnit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_LocUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:45:07.346661+00:00
-- url     : https://prove2.me/theorems/a88cce12-abe0-5b34-b1f1-b86217573280
-- title:
--   Loc Unit
-- statement:
--   Definitions and structural lemmas for Loc Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/OrbitalIntegrals/LocUnit.lean

import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
import Definitions.hex_f0.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_LocHeckeInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Automorphic GroundTheory.Global GroundTheory.Global.SemiLocal PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.GM
namespace UpperTheory.V.Z.Tf.Orb
def UnitSplit : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] (σ : E ≃ₐ[F] E),
    (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n → ∀ v : HeightOneSpectrum (𝓞 F), Split E v →
    MatchAt σ v 1 ((unitSet E n v).indicator 1) ((GLnLocal.integralGL (v.adicCompletion F) n : Set _).indicator 1)
end UpperTheory.V.Z.Tf.Orb


