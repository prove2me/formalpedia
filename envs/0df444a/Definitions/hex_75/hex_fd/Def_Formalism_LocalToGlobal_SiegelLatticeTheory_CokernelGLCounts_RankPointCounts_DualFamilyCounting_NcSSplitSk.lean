-- Prove2me | Definitions.hex_75.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplitSk
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:36:55.514757+00:00
-- url     : https://prove2.me/theorems/75fdac23-b94d-5583-a5aa-4acc6fc5a620
-- title:
--   Nc SSplit Sk
-- statement:
--   Definitions and structural lemmas for Nc SSplit Sk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSSplitSk.lean

import Mathlib
import Definitions.hex_f0.hex_c9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSplitS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.SG.Pf.NcS.SplitSk
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes Formalism.L2.SG.LocVol
  NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
def AdTup : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E),
    IsCMExt F E σ → IsHermND σ J →
    Measurable (splitA σ J) ∧
    (∀ (g₁ : HA (Ainf F) σ J) (g₂ : HA (Af F) σ J), ∃ g, splitA σ J g = (g₁, g₂)) ∧
    (∀ (a : ℕ) (g : HA (AF F) σ J) (X : Fin a → Fin n → AF F ⊗[F] E),
      projInf (g • X) = (splitA σ J g).1 • projInf X ∧ projFin (g • X) = (splitA σ J g).2 • projFin X) ∧
    (∀ (a : ℕ) (X0 : Fin a → Fin n → E), projInf (ratTup (F := F) (AF F) X0) = ratTup (Ainf F) X0 ∧
      projFin (ratTup (F := F) (AF F) X0) = ratTup (Af F) X0) ∧
    (∀ (a : ℕ) (X Y : Fin a → Fin n → AF F ⊗[F] E), projInf X = projInf Y → projFin X = projFin Y → X = Y) ∧
    (∀ g : HA (Ainf F) σ J, Measurable (fun h : HA (Ainf F) σ J => g * h)) ∧
    (∀ g : HA (Af F) σ J, Measurable (fun h : HA (Af F) σ J => g * h)) ∧
    (∀ μ : Measure (HA (Ainf F) σ J), μ.IsHaarMeasure → SFinite μ) ∧
    (∀ μ : Measure (HA (Af F) σ J), μ.IsHaarMeasure → SFinite μ) ∧
    (∀ (r : ℕ) (P : Frame E n r) (μ : Measure (Hsub (Ainf F) σ J P)), μ.IsHaarMeasure → SFinite (amb μ)) ∧
    (∀ (r : ℕ) (P : Frame E n r) (μ : Measure (Hsub (Af F) σ J P)), μ.IsHaarMeasure → SFinite (amb μ)) ∧
    (∀ Λ : Set (Fin n → E), (∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) →
      MeasurableSet (Kf σ J Λ : Set (HA (Af F) σ J))) ∧
    (∀ (Λ : Set (Fin n → E)) (μf : Measure (HA (Af F) σ J)), (∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) → μf.IsHaarMeasure →
      0 < μf (Kf σ J Λ) → μf (Kf σ J Λ) < ⊤ →
      ∀ (r : ℕ) (P : Frame E n r) (μ : Measure (Hsub (Af F) σ J P)), μ.IsHaarMeasure →
        0 < μ (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) ∧
        μ (Subtype.val ⁻¹' (Kf σ J Λ : Set (HA (Af F) σ J))) < ⊤)
def OmDecomp : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ) (a : ℕ)
    (X0 : Fin a → Fin n → E) (hT : ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j)
    (νX : Measure (Fin a → Fin n → AF F ⊗[F] E)),
    StdHyp σ J ψ → (gramE σ J X0).det ≠ 0 → 1 ≤ a → 2 * a < n → Formalism.MainNotions.UnusedSlot34.SWa1 F E σ n J →
    Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ n J → IsOmT F E σ n J ψ (gramE σ J X0) hT νX →
    ∀ (μinf : Measure (Fin a → Fin n → Ainf F ⊗[F] E)) (νinf : Measure (HermR (Ainf F) σ a))
      (fibInf : HermR (Ainf F) σ a → Measure (Fin a → Fin n → Ainf F ⊗[F] E)),
      SdW F E σ n J (Ainf F) (psiInf F ψ) a μinf → SdHerm F E σ (Ainf F) (psiInf F ψ) a νinf →
      IsFibreFamily μinf (gramR (Ainf F) σ J) Subtype.val
        {X | LinearIndependent (Ainf F ⊗[F] E) X} νinf Set.univ fibInf →
      ∃ ωf : Measure (Fin a → Fin n → Af F ⊗[F] E),
        ∀ (A : (Fin a → Fin n → Ainf F ⊗[F] E) → ENNReal) (S : Set (Fin a → Fin n → Af F ⊗[F] E)),
          MeasurableSet S →
          ∫⁻ y, A (projInf y) * S.indicator 1 (projFin y) ∂νX =
            ωf S * ∫⁻ z, A z ∂(fibInf (hermOf (Ainf F) σ (gramE σ J X0) hT))
def OmFinVol : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ) (a : ℕ)
    (X0 : Fin a → Fin n → E) (hT : ∀ i j, σ (gramE σ J X0 j i) = gramE σ J X0 i j)
    (νX : Measure (Fin a → Fin n → AF F ⊗[F] E)) (Λ : Set (Fin n → E)) (μf : Measure (HA (Af F) σ J)),
    StdHyp σ J ψ → (gramE σ J X0).det ≠ 0 → 1 ≤ a → 2 * a < n → Formalism.MainNotions.UnusedSlot34.SWa1 F E σ n J →
    Formalism.L2.SG.Pf.NcWeil.StabilizerFirstChernCompatibility F E σ n J →
    (∃ L : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E L ∧ (L : Set (Fin n → E)) = Λ) →
    IsOmT F E σ n J ψ (gramE σ J X0) hT νX →
    μf.IsHaarMeasure → 0 < μf (Kf σ J Λ) → μf (Kf σ J Λ) < ⊤ →
    MeasurableSet {X : Fin a → Fin n → Af F ⊗[F] E | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) X0} ∧
    ∀ (μinf : Measure (Fin a → Fin n → Ainf F ⊗[F] E)) (νinf : Measure (HermR (Ainf F) σ a))
      (fibInf : HermR (Ainf F) σ a → Measure (Fin a → Fin n → Ainf F ⊗[F] E)),
      SdW F E σ n J (Ainf F) (psiInf F ψ) a μinf → SdHerm F E σ (Ainf F) (psiInf F ψ) a νinf →
      IsFibreFamily μinf (gramR (Ainf F) σ J) Subtype.val
        {X | LinearIndependent (Ainf F ⊗[F] E) X} νinf Set.univ fibInf →
      fibInf (hermOf (Ainf F) σ (gramE σ J X0) hT) ≠ 0 →
      ∀ ωf : Measure (Fin a → Fin n → Af F ⊗[F] E),
        (∀ (A : (Fin a → Fin n → Ainf F ⊗[F] E) → ENNReal) (S : Set (Fin a → Fin n → Af F ⊗[F] E)),
          MeasurableSet S →
          ∫⁻ y, A (projInf y) * S.indicator 1 (projFin y) ∂νX =
            ωf S * ∫⁻ z, A z ∂(fibInf (hermOf (Ainf F) σ (gramE σ J X0) hT))) →
        ωf {X | ∃ k ∈ Kf σ J Λ, X = k • ratTup (Af F) X0} =
          ENNReal.ofReal (∏' v : HeightOneSpectrum (𝓞 F),
            (omAt σ J ψ v ((gramE σ J X0).map (inclR (Fv F v)))
              {X | ∃ k ∈ Formalism.L2.SG.TypedSets.Kv σ J Λ v, X = k • ratTup (Fv F v) X0}).toReal)
section Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {P : Frame E n r}
end Red
end Formalism.L2.SG.Pf.NcS.SplitSk


