-- Prove2me | Definitions.hex_2e.hex_40.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_QatOfBridge
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:52:46.758037+00:00
-- url     : https://prove2.me/theorems/2e40cdc1-b788-5e83-bf02-0dc884bb20ba
-- title:
--   Qat Of Bridge
-- statement:
--   Definitions and structural lemmas for Qat Of Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/QatOfBridge.lean

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_2b.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCorePf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.L2.Pj.QAt
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
variable {D : D7}
def QBridgeAt (large₂ : SizeData₂ D) (B : WeightFamilies.Prov D) (j : ℕ) (ka : WeightFamilies.Wt D j)
    (CR Ch Ah Cc Ac T c : ℝ) : Prop :=
  ∃ (K₁ : Type) (_ : Field K₁) (_ : NumberField K₁) (_ : Algebra B.KO K₁)
    (cf : Fin (WeightFamilies.rhoP B CR T c j ka) → Module.Dual K₁ (K₁ ⊗[B.KO] B.Cusp j ka))
    (be : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (s : Fin (WeightFamilies.rhoP B CR T c j ka) → HeightOneSpectrum (𝓞 K₁) → ℝ)
    (a : Fin (WeightFamilies.rhoP B CR T c j ka) → InfinitePlace K₁ → ℝ) (Carch Bdeg : ℝ),
    (∀ x : K₁ ⊗[B.KO] B.Cusp j ka, (∀ i, cf i x = 0) ↔
      x ∈ Submodule.span K₁ ((fun F : B.Cusp j ka => (1 : K₁) ⊗ₜ[B.KO] F) ''
        (WeightFamilies.MggK B CR T c j ka : Set (B.Cusp j ka)))) ∧
    (∀ la, 0 ≤ be la) ∧ (Function.support be).Finite ∧
    (∑ᶠ la, be la * WeightFamilies.lnN B la) / WeightFamilies.degO B ≤ WeightFamilies.PPv D large₂ Cc Ac * ka.size ∧
    (∀ i, (Function.support (s i)).Finite) ∧
    (∀ (la : HeightOneSpectrum (𝓞 B.KO)) (w : HeightOneSpectrum (𝓞 K₁)), LiesOver w la →
      ∀ i, ∀ F ∈ B.Mlat j ka, cf i ((1 : K₁) ⊗ₜ[B.KO] F) ≠ 0 →
        -((w.asIdeal.ramificationIdx (𝓞 B.KO) : ℝ) * be la) ≤
          (ordAt w (cf i ((1 : K₁) ⊗ₜ[B.KO] F)) : ℝ) + s i w) ∧
    (∀ τ F, B.supN j ka ((starRingEnd ℂ).comp τ) F = B.supN j ka τ F) ∧
    (∀ (σ : InfinitePlace K₁) i, ∀ F ∈ B.Mlat j ka, cf i ((1 : K₁) ⊗ₜ[B.KO] F) ≠ 0 →
      Real.log (σ (cf i ((1 : K₁) ⊗ₜ[B.KO] F))) + a i σ ≤
        Real.log (B.supN j ka (σ.embedding.comp (algebraMap B.KO K₁)) F) + Carch) ∧
    (∀ i, ((∑ᶠ w, s i w * logN w) - ∑ σ : InfinitePlace K₁, (σ.mult : ℝ) * a i σ) /
        (Module.finrank ℚ K₁ : ℝ) ≤ Bdeg) ∧
    WeightFamilies.PPv D large₂ Ch Ah * ka.size + Carch + Bdeg +
                  Real.log (WeightFamilies.rhoP B CR T c j ka : ℝ) / 2 ≤ WeightFamilies.PPv D large₂ Cc Ac * ka.size
end Formalism.L2.Pj.QAt


