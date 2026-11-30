-- Prove2me | Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T06:48:24.127947+00:00
-- url     : https://prove2.me/theorems/e12d3166-d72a-43e8-a822-2f3f301f0774
-- title:
--   Siegel Mean Cc
-- statement:
--   Definitions and structural lemmas for Siegel Mean Cc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/SiegelMeanCc.lean

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.GaussMean
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
def OneVectorCc : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    SW1a1 F E σ M J ∧
    (3 ≤ M → ∀ (β : F), β ≠ 0 → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E)
      (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) (Φi : (Fin 1 → Fin M → Ainf F ⊗[F] E) → ℂ)
      (Φf : (Fin 1 → Fin M → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E) → ℂ)
      (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin 1 → Fin M → Fv F v ⊗[F] E) → ℂ),
      Continuous Φi → HasCompactSupport Φi →
      (∀ (N : ℕ) (e : (Fin 1 → Fin M → Ainf F ⊗[F] E) ≃+ (Fin N → ℝ)), Continuous e → Continuous e.symm →
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Φi ∘ e.symm)) →
      IsPureFin b Φf Φv → IsProdInfFin Φ Φi Φf →
      AllSome (IsCharAF F) fun ψ =>
      OnH F E σ M J fun μ 𝓕 =>
      OnSD F E σ M J ψ 1 (Ainf F) (Fv F) (fun s t => psiInf F ψ (s * t)) (fun v s t => psiV F ψ v (s * t))
        fun μi νi μv νv =>
        ∃ (Fi : Ainf F → ℂ) (Fl : ∀ v, Fv F v → ℂ),
          IsContDensityOn μi (fun X => qR (Ainf F) σ J (X 0)) id νi {c | IsUnit c} Φi Fi ∧
          (∀ v, IsContDensityOn (μv v) (fun X => qR (Fv F v) σ J (X 0)) id (νv v) {c | c ≠ 0} (Φv v) (Fl v)) ∧
          Multipliable (fun v => Fl v (algebraMap F (Fv F v) β)) ∧
          meanC μ 𝓕 (thSum F E σ M J Φ {x | hE σ J (x 0) (x 0) = algebraMap F E β}) =
            Fi (algebraMap F (Ainf F) β) * ∏' v, Fl v (algebraMap F (Fv F v) β))
def IsDens {n : ℕ} (ε : Fin n → Bool) (φ : (Fin n → ℂ) → ℝ) (D : ℝ → ℝ) : Prop :=
  ContinuousOn D {t | t ≠ 0} ∧ ∀ S : Set ℝ, IsCompact S → S ⊆ {t | t ≠ 0} →
    ∫ y in {y | qEps ε y ∈ S}, φ y = ∫ t in S, D t
def SiegelMeanCc : Prop :=
  ∀ (I : AutInst), 3 ≤ I.n → ∀ (s : Bool) (μf : Measure I.Gf) [SigmaFinite μf] [μf.IsHaarMeasure]
    (fund : Set I.GA), I.IsFundDom (I.muA μf) fund →
    I.muA μf fund < ⊤ ∧
    ∀ (φ : InfinitePlace I.F → (Fin I.n → ℂ) → ℝ) (D : InfinitePlace I.F → ℝ → ℝ),
      (∀ v, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ v) ∧ HasCompactSupport (φ v) ∧ (∀ y, 0 ≤ φ v y) ∧
        IsDens (I.ε v) (φ v) (D v)) →
      ∫⁻ x in fund, (∑' y : {y : Fin I.n → I.E // y ∈ lamX I x ∧ star y ⬝ᵥ (I.J *ᵥ y) = sgn I.E s},
          ENNReal.ofReal (∏ v, φ v (((uMat (x.1 v))⁻¹ * (I.P v)⁻¹) *ᵥ fun i => I.φ v (y.1 i)))) ∂(I.muA μf) =
        I.muA μf fund * ENNReal.ofReal (meanConst I.E I.n * ∏ v, D v (sgn ℝ s))
end GlobalTheory.GaussMean


