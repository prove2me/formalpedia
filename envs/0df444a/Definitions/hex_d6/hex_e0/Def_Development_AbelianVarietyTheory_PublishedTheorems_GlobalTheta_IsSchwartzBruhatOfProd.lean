-- Prove2me | Definitions.hex_d6.hex_e0.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_IsSchwartzBruhatOfProd
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_IsSchwartzBruhatOfProd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:38:32.268866+00:00
-- url     : https://prove2.me/theorems/d6e0ea8b-db1a-5f0f-abc4-1421179d6651
-- title:
--   Is Schwartz Bruhat Of Prod
-- statement:
--   Definitions and structural lemmas for Is Schwartz Bruhat Of Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GlobalTheta/IsSchwartzBruhatOfProd.lean

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_92.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfTR
import Definitions.hex_ac.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FundamentalDomainUnitaryAdelicExistsMeasureEq
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
namespace GlobalTheory.Published.SiegelOneVector
section Defs
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def IsSchwartzArch {M n : ℕ} (Φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ) : Prop :=
  ∃ (N : ℕ) (e : (Fin n → Fin M → Ainf F ⊗[F] E) ≃+ (Fin N → ℝ)),
    Continuous e ∧ Continuous e.symm ∧ ∃ f : SchwartzMap (Fin N → ℝ) ℂ, ∀ X, Φinf X = f (e X)
def IsSchwartzBruhat {M n : ℕ} (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ) : Prop :=
  ∃ (k : ℕ) (Φinf : Fin k → (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ)
    (Φf : Fin k → (Fin n → Fin M → Af F ⊗[F] E) → ℂ),
    (∀ i, IsSchwartzArch (Φinf i)) ∧ (∀ i, IsSB (Φf i)) ∧
      ∀ X, Φ X = ∑ i, Φinf i (projInf X) * Φf i (projFin X)
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
def thetaTerm (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (h : HA (AF F) σ J) (x : Fin 1 → Fin M → E) : ℂ :=
  Φ (h⁻¹ • ratTup (F := F) (AF F) x)
def theta (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (h : HA (AF F) σ J) : ℂ :=
  ∑' x : Fin 1 → Fin M → E, thetaTerm σ J Φ h x
def eisIntegrand (ψ : AddChar (AF F) ℂ) (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (b : F)
    (x : Fin 1 → Fin M → AF F ⊗[F] E) : ℂ :=
  Φ x * ψ (algebraMap F (AF F) b * qR (AF F) σ J (x 0))
def eisTerm (ψ : AddChar (AF F) ℂ) (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E))
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (b : F) : ℂ :=
  ∫ x, eisIntegrand σ J ψ Φ b x ∂dx
def eisSeries (ψ : AddChar (AF F) ℂ) (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E))
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) : ℂ :=
  Φ 0 + ∑' b : F, eisTerm σ J ψ dx Φ b
def ThetaConverges (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J))
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) : Prop :=
  (∀ h, Summable fun x => ‖thetaTerm σ J Φ h x‖) ∧
    ∫⁻ h in 𝓕, ∑' x, ‖thetaTerm σ J Φ h x‖ₑ ∂μ < ⊤ ∧ IntegrableOn (theta σ J Φ) 𝓕 μ
def EisConverges (ψ : AddChar (AF F) ℂ) (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E))
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) : Prop :=
  (∀ b, Integrable (eisIntegrand σ J ψ Φ b) dx) ∧ Summable fun b => ‖eisTerm σ J ψ dx Φ b‖
end Defs
end GlobalTheory.Published.SiegelOneVector
namespace GlobalTheory.Published
open SiegelOneVector
def WeilSiegelOneVector : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → 2 < M →
    ∀ ψ : AddChar (AF F) ℂ, IsCharAF F ψ →
    AllSome (SdW F E σ M J (AF F) ψ 1) fun dx =>
    ∀ (μ : Measure (HA (AF F) σ J)) (𝓕 : Set (HA (AF F) σ J)),
      μ.IsHaarMeasure → IsFundamentalDomain (HFinIn (AF F) σ J) 𝓕 μ → μ 𝓕 = 1 →
    ∀ Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ, IsSchwartzBruhat Φ →
      ThetaConverges σ J μ 𝓕 Φ ∧ EisConverges σ J ψ dx Φ ∧
        ∫ h in 𝓕, theta σ J Φ h ∂μ = eisSeries σ J ψ dx Φ
end GlobalTheory.Published
namespace GlobalTheory.Published.SiegelOneVector
section Inhabitants
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
end Inhabitants
end GlobalTheory.Published.SiegelOneVector


