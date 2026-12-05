-- Prove2me | Definitions.hex_5b.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinFunctionalEquation_5c60da6f55a2d24d
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinFunctionalEquation_5c60da6f55a2d24d
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T22:53:39.464489+00:00
-- url     : https://prove2.me/theorems/5be81956-3d24-5fd8-88cd-712f18e50507
-- title:
--   Eisenstein Functional Equation
-- statement:
--   Definitions and structural lemmas for Eisenstein Functional Equation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/EisensteinFunctionalEquation.lean

import Mathlib
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Doubling (absE npow)
open scoped TensorProduct NNReal
namespace GlobalTheory.EisLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {j : ℕ}
def IsEisCont (C : Matrix (Fin n) (Fin j) E) (h : GAd σ J → ℝ≥0) (φ : GAd σ J → ℂ) (Eis : ℂ → GAd σ J → ℂ) : Prop :=
  (∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → ∀ g,
    GlobalTheory.Eis.CosetConv (parFlag σ J C fun _ => 0) (ratPts σ J) (fun x => φ x * npow (h x) s) g ∧
    Eis s g = GlobalTheory.Eis.cosetSum (parFlag σ J C fun _ => 0) (ratPts σ J) (fun x => φ x * npow (h x) s) g) ∧
  ∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (H : ℂ → GAd σ J → ℂ), U ∈ 𝓝 s₀ ∧
    (∀ s ∈ U, s ≠ s₀ → ∀ g, H s g = (s - s₀) ^ k * Eis s g) ∧ (∀ s ∈ U, IsSmoothModerate σ J (H s)) ∧
    ∀ μ, IsModerateForm σ J μ → DifferentiableOn ℂ (fun s => μ (H s)) U
def Exchanges (C D : Matrix (Fin n) (Fin j) E) (w : GAd σ J) : Prop :=
  (∃ b : GL (Fin j) (AF F ⊗[F] E), (matHom _ σ J w).1 * adMat F C = adMat F D * b.1) ∧
  ∃ b : GL (Fin j) (AF F ⊗[F] E), (matHom _ σ J w).1 * adMat F D = adMat F C * b.1
end GlobalTheory.EisLine
namespace GlobalTheory.Published
def EisensteinFunctionalEquation : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    Algebra.Unramified (𝓞 F) (𝓞 E) →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
      ∀ (j : ℕ) (hj : j ≤ r) (C D : Matrix (Fin n) (Fin j) E), C = X.submatrix id (Fin.castLE hj) →
        D = Y.submatrix id (Fin.castLE hj) →
      ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), IsAdapted σ J X Y L a →
      ∀ h : GAd σ J → ℝ≥0,
        (∀ (p : GAd σ J) (b : GL (Fin j) (AF F ⊗[F] E)), (matHom _ σ J p).1 * adMat F C = adMat F C * b.1 →
          ∀ k ∈ levelAll σ J L a, h (p * k) = absE F E (Matrix.GeneralLinearGroup.det b)) →
      ∀ w ∈ ratPts σ J, Exchanges σ J C D w →
      ∀ (μ : Measure (unipRad σ J C)) (𝓕 : Set (unipRad σ J C)), μ.IsHaarMeasure →
        IsFundamentalDomain ((ratPts σ J).subgroupOf (unipRad σ J C)) 𝓕 μ → μ 𝓕 = 1 →
      ∀ φ : GAd σ J → ℂ, IsAutOn σ J (leftGrp σ J C fun _ => 0) (levelAll σ J L a) φ →
      ∃ (m : ℕ) (ψ : Fin m → GAd σ J → ℂ) (c : Fin m → ℂ → ℂ) (σ₁ : ℝ),
        (∀ i, IsAutOn σ J (leftGrp σ J C fun _ => 0) (levelAll σ J L a) (ψ i)) ∧ (∀ i, MeromorphicOn (c i) Set.univ) ∧
        (∀ s : ℂ, σ₁ < s.re → ∀ g,
          Integrable (fun u : unipRad σ J C => φ (w * u * g) * npow (h (w * u * g)) s) μ ∧
          ∫ u : unipRad σ J C, φ (w * u * g) * npow (h (w * u * g)) s ∂μ = (∑ i, c i s * ψ i g) * npow (h g) (-s)) ∧
        ∀ (Eis : ℂ → GAd σ J → ℂ) (Es : Fin m → ℂ → GAd σ J → ℂ), IsEisCont σ J C h φ Eis →
          (∀ i, IsEisCont σ J C h (ψ i) (Es i)) →
          ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, ∀ g, Eis s g = ∑ i, c i s * Es i (-s) g
end GlobalTheory.Published
end


