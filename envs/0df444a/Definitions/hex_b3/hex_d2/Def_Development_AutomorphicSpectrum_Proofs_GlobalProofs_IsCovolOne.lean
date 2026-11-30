-- Prove2me | Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:11:05.775156+00:00
-- url     : https://prove2.me/theorems/b3d29ea4-7ac8-46de-ac89-737ff21dc18d
-- title:
--   Is Covol One
-- statement:
--   Definitions and structural lemmas for Is Covol One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsCovolOne.lean

import Mathlib
import Definitions.hex_d6.hex_e0.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_IsSchwartzBruhatOfProd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector
open scoped TensorProduct ENNReal
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def thetaInt (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (μ : Measure (HA (AF F) σ J))
    (𝓕 : Set (HA (AF F) σ J)) (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) : ℂ :=
  ∫ h in 𝓕, theta σ J Φ h ∂μ
def thetaPart (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (μ : Measure (HA (AF F) σ J))
    (𝓕 : Set (HA (AF F) σ J)) (S : Set (Fin 1 → Fin M → E)) (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) : ℂ :=
  ∫ h in 𝓕, ∑' x : S, thetaTerm σ J Φ h x.1 ∂μ
def lev (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (t : F) : Set (Fin 1 → Fin M → E) :=
  {x | x ≠ 0 ∧ gramE σ J x = fun _ _ => algebraMap F E t}
def starT (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ψ : AddChar (AF F) ℂ)
    (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E)) (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (b : AF F) : ℂ :=
  ∫ x, Φ x * ψ (b * qR (AF F) σ J (x 0)) ∂dx
def coefT (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ψ : AddChar (AF F) ℂ)
    (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E)) (db : Measure (AF F))
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (t : F) : ℂ :=
  ∫ b, starT σ J ψ dx Φ b * ψ (-(algebraMap F (AF F) t * b)) ∂db
def fouV (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ψ : AddChar (AF F) ℂ)
    (dx : Measure (Fin 1 → Fin M → AF F ⊗[F] E)) (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ)
    (y : Fin 1 → Fin M → AF F ⊗[F] E) : ℂ :=
  ∫ x, Φ x * ψ (BR (AF F) σ J x y) ∂dx
def unipV (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (ψ : AddChar (AF F) ℂ) (b : AF F)
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (x : Fin 1 → Fin M → AF F ⊗[F] E) : ℂ :=
  ψ (b * qR (AF F) σ J (x 0)) * Φ x
def dilV {M : ℕ} (θ : ℝ →+* Ainf F) (a : ℝ) (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ)
    (x : Fin 1 → Fin M → AF F ⊗[F] E) : ℂ :=
  Φ fun i j => (pairA F (θ a) 1 ⊗ₜ[F] (1 : E)) * x i j
def IsCovolOne (db : Measure (AF F)) : Prop :=
  db.IsAddHaarMeasure ∧ ∃ D : Set (AF F),
    IsAddFundamentalDomain (algebraMap F (AF F)).toAddMonoidHom.range D db ∧ db D = 1
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV


