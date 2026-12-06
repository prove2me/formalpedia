-- Prove2me | Definitions.hex_b6.hex_90.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_QuadAtOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:04:20.810802+00:00
-- url     : https://prove2.me/theorems/b690b22d-563e-526a-a5b3-255ad287d222
-- title:
--   Quad At Of
-- statement:
--   Definitions and structural lemmas for Quad At Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/QuadAtOf.lean

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
namespace PositivityTheory.SiegelWeilFormula.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def QuadHyp (σ : E →ₐ[F] E) {d : ℕ} (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
    (S : Subring (Fv F v ⊗[F] E)) (σS : S →+* S) (ϖ : v.adicCompletionIntegers F) : Prop :=
  IsCMExt F E σ ∧ IntAt v (basisSet σ bs) ∧ (S : Set (Fv F v ⊗[F] E)) = Rv bs v ∧
    (∀ x : S, ((σS x : S) : Fv F v ⊗[F] E) = sigR (Fv F v) σ x) ∧ (ϖ : Fv F v) ≠ 0 ∧ ‖(ϖ : Fv F v)‖ < 1 ∧
    (∀ x : v.adicCompletionIntegers F, ‖(x : Fv F v)‖ < 1 → ϖ ∣ x) ∧
    Nat.card (v.adicCompletionIntegers F ⧸ Ideal.span {ϖ}) = Ideal.absNorm v.asIdeal
def Q1 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (S : Subring (Fv F v ⊗[F] E)) (σS : S →+* S)
    (ϖ : v.adicCompletionIntegers F), QuadHyp σ bs v S σS ϖ →
  ∀ hϖ : algebraMap (Fv F v) (Fv F v ⊗[F] E) ϖ ∈ S,
    (∀ a, σS (σS a) = a) ∧ σS ⟨_, hϖ⟩ = ⟨_, hϖ⟩ ∧ IsSMulRegular S (⟨_, hϖ⟩ : S) ∧ ¬ IsUnit (⟨_, hϖ⟩ : S) ∧
    1 < Ideal.absNorm v.asIdeal
def Q2 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (S : Subring (Fv F v ⊗[F] E)) (σS : S →+* S)
    (ϖ : v.adicCompletionIntegers F), QuadHyp σ bs v S σS ϖ →
  ∀ hϖ : algebraMap (Fv F v) (Fv F v ⊗[F] E) ϖ ∈ S,
    (∀ a : S, (∀ k, a ∈ lev (⟨_, hϖ⟩ : S) k) → a = 0) ∧
    ∀ f : ℕ → S, (∀ k, f (k + 1) - f k ∈ lev (⟨_, hϖ⟩ : S) k) → ∃ a, ∀ k, a - f k ∈ lev (⟨_, hϖ⟩ : S) k
def Q3 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (S : Subring (Fv F v ⊗[F] E)) (σS : S →+* S)
    (ϖ : v.adicCompletionIntegers F), QuadHyp σ bs v S σS ϖ →
  ∀ hϖ : algebraMap (Fv F v) (Fv F v ⊗[F] E) ϖ ∈ S,
    Nat.card (S ⧸ lev (⟨_, hϖ⟩ : S) 1) = Ideal.absNorm v.asIdeal ^ 2
def Q4 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (S : Subring (Fv F v ⊗[F] E)) (σS : S →+* S)
    (ϖ : v.adicCompletionIntegers F), QuadHyp σ bs v S σS ϖ →
  ∀ hϖ : algebraMap (Fv F v) (Fv F v ⊗[F] E) ϖ ∈ S,
    (∀ a : S, σS a = a → a ∉ lev (⟨_, hϖ⟩ : S) 1 → IsUnit a) ∧
    ∃ u : S, IsUnit (u - σS u) ∧ ∀ a, ∃ x y, σS x = x ∧ σS y = y ∧ a = x + y * u
def Q5 : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ)
    (bs : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (S : Subring (Fv F v ⊗[F] E)) (σS : S →+* S)
    (ϖ : v.adicCompletionIntegers F), QuadHyp σ bs v S σS ϖ →
  ∀ hϖ : algebraMap (Fv F v) (Fv F v ⊗[F] E) ϖ ∈ S,
    (IsField (Fv F v ⊗[F] E) ↔ IsField (S ⧸ lev (⟨_, hϖ⟩ : S) 1))
end PositivityTheory.SiegelWeilFormula.Gunr
end


