-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTermsContribution.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:23:51.50661+00:00
-- url     : https://prove2.me/submissions/5ca3ec95-0467-41b8-8edc-fbf87980254e

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_1b.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentTermsContributionProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTermsContribution
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.UnipotentTermsContribution
theorem _root_.solution (hP : Pres (PG F) (volume : Measure D.Xs))
    {ι : Type} [Fintype ι] (k : I → ℕ) (a : ι → Gf) (T : ℝ)
    (hkk : ∀ (δ γ : PG F) y, D.kk k a (δ * γ * δ⁻¹) (δ • y) = D.kk k a γ y)
    (hLam : ∀ (γ δ : PG F) y, δ • y ∈ D.LamF T (δ * γ * δ⁻¹) ↔ y ∈ D.LamF T γ)
    (γ : PG F) (ω : D.Om) (δ γ' : PG F) (hγ' : δ * γ * δ⁻¹ = γ')
    (h : ∀ β : D.Xs → ℝ, IsCut (MulAction.stabilizer (PG F) ((γ', δ • ω) : D.Cj × D.Om)) β →
      Integrable (fun z => β z • (D.LamF T γ').indicator (D.kk k a γ') (δ • ω, z)) →
      ∫ z, β z • (D.LamF T γ').indicator (D.kk k a γ') (δ • ω, z) = 0)
    (β : D.Xs → ℝ) (hβ : IsCut (MulAction.stabilizer (PG F) ((γ, ω) : D.Cj × D.Om)) β)
    (hint : Integrable (fun z => β z • (D.LamF T γ).indicator (D.kk k a γ) (ω, z))) :
    ∫ z, β z • (D.LamF T γ).indicator (D.kk k a γ) (ω, z) = 0 := by
  subst hγ'
  set p : D.Cj × D.Om := (γ, ω) with hp
  have hq : δ • p = ((δ * γ * δ⁻¹ : PG F), δ • ω) := rfl
  have mem : ∀ g : PG F, g ∈ MulAction.stabilizer (PG F) (δ • p) ↔ δ⁻¹ * g * δ ∈ MulAction.stabilizer (PG F) p := by
    intro g
    simp only [MulAction.mem_stabilizer_iff, mul_smul]
    rw [inv_smul_eq_iff]
  let φ : MulAction.stabilizer (PG F) p ≃ MulAction.stabilizer (PG F) (δ • p) :=
    { toFun := fun x => ⟨δ * x * δ⁻¹, (mem _).2 (by
        have e : δ⁻¹ * (δ * (x : PG F) * δ⁻¹) * δ = x := by group
        rw [e]; exact x.2)⟩
      invFun := fun g => ⟨δ⁻¹ * g * δ, (mem _).1 g.2⟩
      left_inv := fun x => Subtype.ext (by change δ⁻¹ * (δ * (x : PG F) * δ⁻¹) * δ = x; group)
      right_inv := fun g => Subtype.ext (by change δ * (δ⁻¹ * (g : PG F) * δ) * δ⁻¹ = g; group) }
  let e : D.Xs ≃ᵐ D.Xs :=
    { toEquiv := MulAction.toPerm δ⁻¹
      measurable_toFun := (hP δ⁻¹).measurable
      measurable_invFun := (hP δ⁻¹⁻¹).measurable }
  have hme : MeasurePreserving e volume volume := hP δ⁻¹
  have he : ∀ w, e w = δ⁻¹ • w := fun _ => rfl
  set f : D.Xs → ℂ := fun z => β z • (D.LamF T γ).indicator (D.kk k a γ) (ω, z) with hf
  have key : ∀ w, f (e w) = β (δ⁻¹ • w) • (D.LamF T (δ * γ * δ⁻¹)).indicator (D.kk k a (δ * γ * δ⁻¹)) (δ • ω, w) := by
    intro w
    have hy : ((δ • ω, w) : D.Y) = δ • ((ω, δ⁻¹ • w) : D.Y) := by
      rw [Prod.smul_mk, smul_inv_smul]
    rw [hy, hf, he]
    beta_reduce
    congr 1
    by_cases hm : ((ω, δ⁻¹ • w) : D.Y) ∈ D.LamF T γ
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((hLam γ δ _).2 hm), hkk]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h' => hm ((hLam γ δ _).1 h'))]
  let β' : D.Xs → ℝ := fun w => β (δ⁻¹ • w)
  have hβ' : IsCut (MulAction.stabilizer (PG F) (δ • p)) β' := by
    refine ⟨hβ.meas.comp (hP δ⁻¹).measurable, fun w => hβ.nonneg _, fun w => ?_⟩
    rw [← φ.hasSum_iff]
    convert hβ.sum (δ⁻¹ • w) using 2 with x
    change β (δ⁻¹ • (δ * (x : PG F) * δ⁻¹) • w) = β ((x : PG F) • δ⁻¹ • w)
    simp only [smul_smul, show δ⁻¹ * (δ * (x : PG F) * δ⁻¹) = (x : PG F) * δ⁻¹ by group]
  have hint' : Integrable (fun w => β' w • (D.LamF T (δ * γ * δ⁻¹)).indicator (D.kk k a (δ * γ * δ⁻¹)) (δ • ω, w)) := by
    have := (hme.integrable_comp_emb e.measurableEmbedding).2 hint
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    exact key w
  have h0 := h β' (hq ▸ hβ') hint'
  rw [← hme.integral_comp' f]
  rw [← h0]
  exact integral_congr_ae (Filter.Eventually.of_forall key)
end UpperTheory.Esk.UnipotentTermsContribution
