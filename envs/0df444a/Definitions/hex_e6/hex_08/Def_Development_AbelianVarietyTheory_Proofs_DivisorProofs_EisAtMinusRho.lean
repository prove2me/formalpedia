-- Prove2me | Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:55:31.99369+00:00
-- url     : https://prove2.me/theorems/e608e1ce-6e38-5aa3-a74d-75eb4d27580a
-- title:
--   Eis At Minus Rho
-- statement:
--   Definitions and structural lemmas for Eis At Minus Rho, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisAtMinusRho.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ConeSmall
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def coneI (B : Base F E) {a b : ℕ} (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)) (e' : Fn F (b + 2) (a + (b + 2)) →ₗ[ℂ] Fn F b (a + b))
    (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ) (ν : Chr F E) (om' : Rep σ G.V' G.W)
    (om₁' : Rep σ G₁.V' G₁.W) (Φ' : Fn F (b + 2) (a + (b + 2))) (z : ℂ) (h : UA σ G.W.J) : ℂ :=
  ∫ k, ∫ l, G₁.M'.I om₁' (e' (G.M'.co.rho B.ψ (shiftB σ H H' l) (om' (k.1, h) Φ'))) 1 * (ν l : ℂ) *
    ((absE F E l : ℝ) : ℂ) ^ z ∂μ ∂μK
def IsIwaHt {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (K : Subgroup (UA σ J)) (x : Fin n → E) (hf : UA σ J → ℝ) : Prop :=
  ∀ (p k : UA σ J) (l : (AE F E)ˣ), k ∈ K → mat p *ᵥ incV F x = l.1 • incV F x → hf (p * k) = absE F E l
def IsEisSer {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (K : Subgroup (UA σ J)) (x : Fin n → E) (Eis : ℂ → UA σ J → ℂ) :
    Prop :=
  ∃ hf : UA σ J → ℝ, IsIwaHt K x hf ∧
    (∀ g, ∃ (p k : UA σ J) (l : (AE F E)ˣ), k ∈ K ∧ mat p *ᵥ incV F x = l.1 • incV F x ∧ g = p * k) ∧
    ∀ T : Set (UA σ J), T ⊆ ratU σ J → (∀ γ ∈ ratU σ J, ∃! t, t ∈ T ∧ ∃ l : (AE F E)ˣ,
        mat (γ * t⁻¹) *ᵥ incV F x = l.1 • incV F x) →
      ∀ s : ℂ, ((n : ℝ) - 1) / 2 < s.re → ∀ g,
        HasSum (fun t : T => (hf (t.1 * g) : ℂ) ^ (s + ((n : ℂ) - 1) / 2)) (Eis s g)
def EisAtMinusRho : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ K : Subgroup (UA σ G.V'.J), IsStab B K → ∃ Eis : ℂ → UA σ G.V'.J → ℂ, IsEisSer K H.x Eis ∧
      (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → UA σ G.V'.J → ℂ) (C : ℝ) (N : ℕ), U ∈ 𝓝 s₀ ∧
        (∀ s ∈ U, s ≠ s₀ → ∀ g, Hol s g = (s - s₀) ^ k * Eis s g) ∧ (∀ g, DifferentiableOn ℂ (Hol · g) U) ∧
        ∀ s ∈ U, ∀ g, ‖Hol s g‖ ≤ C * (ht g : ℝ) ^ N) ∧
      ∃ U ∈ 𝓝 (-((((b + 2 : ℕ) : ℂ) - 1) / 2)), ∃ (C : ℝ) (N : ℕ), ∀ g, DifferentiableOn ℂ (Eis · g) U ∧
        (∀ s ∈ U, ‖Eis s g‖ ≤ C * (ht g : ℝ) ^ N) ∧ Eis (-((((b + 2 : ℕ) : ℂ) - 1) / 2)) g = 1
end GlobalTheory.ConeSmall
end


