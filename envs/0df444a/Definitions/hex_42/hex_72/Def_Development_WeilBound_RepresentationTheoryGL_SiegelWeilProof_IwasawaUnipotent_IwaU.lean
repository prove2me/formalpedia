-- Prove2me | Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:44:30.450665+00:00
-- url     : https://prove2.me/theorems/42727188-0bda-503d-baab-c75f5e3bfcd5
-- title:
--   Iwa U
-- statement:
--   Definitions and structural lemmas for Iwa U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/IwasawaUnipotent/IwaU.lean

import Definitions.hex_8f.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_SectionTrace_SecOf
import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PositivityTheory.Rg.SwEis
def IwaU : Prop := ∀ (D : D7) (χ : (AE D)ˣ →* Circle) (n : ℕ),
  Iwa ((adCM D.sp.cm.sig χ).uQ (-1) (Set.univ : Set (Fin n))) ((adCM D.sp.cm.sig χ).uK (-1) (Fin n))
def EIwa : Prop := Chart → IwaU
def Far : Prop :=
  ∀ (G G' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [T2Space G'] [LocallyCompactSpace G'] (Φ : G ≃ₜ* G') (Γ P : Subgroup G) (Γ' K' P' : Subgroup G') (c : G' → ℂ) (η : G' → ℝ)
    (R : ℝ), IsCompact (K' : Set G') → IsPar Γ' K' P' c → IsHt Γ' K' P' η → (∀ g, g ∈ Γ ↔ Φ g ∈ Γ') → (∀ g, g ∈ P ↔ Φ g ∈ P') →
    (∀ x : ℝ, R < x → Conv Γ' P' fun g => x * η g) →
    ∀ f : G → ℂ, Continuous f → (∀ q ∈ P, ∀ g, f (q * g) = c (Φ q) * f g) →
      (∀ z : ℂ, R < z.re → ∀ C : Set G, IsCompact C → ∃ u : GlobalTheory.Eis.Cosets P Γ → ℝ, Summable u ∧
        ∀ g ∈ C, ∀ q, ‖GlobalTheory.Eis.term P Γ (fun x => Complex.exp (z * η (Φ x)) * f x) g q‖ ≤ u q) ∧
      (∀ g, DifferentiableOn ℂ (fun z => GlobalTheory.Eis.cosetSum P Γ (fun x => Complex.exp (z * η (Φ x)) * f x) g) {z | R < z.re}) ∧
      ContinuousOn (fun y : ℂ × G => GlobalTheory.Eis.cosetSum P Γ (fun x => Complex.exp (y.1 * η (Φ x)) * f x) y.2)
        ({z | R < z.re} ×ˢ Set.univ) ∧
      ∀ z : ℂ, ∀ γ ∈ Γ, ∀ g, GlobalTheory.Eis.cosetSum P Γ (fun x => Complex.exp (z * η (Φ x)) * f x) (γ * g) =
        GlobalTheory.Eis.cosetSum P Γ (fun x => Complex.exp (z * η (Φ x)) * f x) g
def EFar : Prop := HtLip → Far
def Glue : Prop :=
  ∀ (X I : Type) [TopologicalSpace X] (T : I → X → X) (e H : ℂ → X → ℂ) (A : ℂ → ℂ) (R : ℝ), Differentiable ℂ A → (∃ z, A z ≠ 0) →
    (∀ x, Differentiable ℂ (H · x)) → Continuous (fun y : ℂ × X => H y.1 y.2) →
    (∀ z : ℂ, R < z.re → ∀ x, H z x = A z * e z x) → (∀ x, DifferentiableOn ℂ (e · x) {z | R < z.re}) →
    ContinuousOn (fun y : ℂ × X => e y.1 y.2) ({z | R < z.re} ×ˢ Set.univ) → (∀ z i x, e z (T i x) = e z x) → ∀ s₀ : ℂ,
    ∃ (U : Set ℂ) (d : Polynomial ℂ) (E : ℂ → X → ℂ), IsOpen U ∧ IsRightDomain U ∧ s₀ ∈ U ∧ d ≠ 0 ∧
      (∀ x, DifferentiableOn ℂ (E · x) U) ∧ ContinuousOn (fun y : ℂ × X => E y.1 y.2) (U ×ˢ Set.univ) ∧
      (∀ z ∈ U, ∀ i x, E z (T i x) = E z x) ∧ ∀ z : ℂ, R < z.re → ∀ x, E z x = d.eval z * e z x
def ETop : Prop := Dict → DictInf → CMGood → GrpTop → BdetLaw → ExtLaw → ParLaw → SgAll → TStd → IwaU → Scal → Far → Glue →
  PositivityTheory.Rg.Sw.Glob.EisStrong
end PositivityTheory.Rg.SwEis
end


