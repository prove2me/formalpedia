-- Prove2me | solution 1 for UpperTheory.Esk.DiagonalTermsContribution.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:18:19.430164+00:00
-- url     : https://prove2.me/submissions/36679c4e-7474-479c-8ef8-f53dd010298b

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_12.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTermsContributionProof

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.DiagonalTermsContribution
open UpperTheory.Esk
namespace UpperTheory.Esk.DiagonalTermsContribution
theorem _root_.solution {I : Type} [Fintype I] [DecidableEq I] [SigmaFinite (volume : Measure P)] (v : I)
    {ν : Measure {y : ℝ // y ≠ 0}} [SFinite ν]
    (E : ℝ × {y : ℝ // y ≠ 0} ≃ᵐ P) (hE : MeasurePreserving E ((volume : Measure ℝ).prod ν) volume)
    (φ : ℝ → ℂ) (hφ : ∫ x, φ x = 0) (fac : I → P → ℂ) (hfac : ∀ x y, fac v (E (x, y)) = φ x)
    (c : ℂ) (b : X I → ℝ)
    (hb : ∀ (z : X I) x y, b (Function.update z v (E (x, y))) = b (Function.update z v (E (0, y))))
    (hint : Integrable (fun z : X I => b z • (c * ∏ i, fac i (z i)))) :
    ∫ z : X I, b z • (c * ∏ i, fac i (z i)) = 0 := by
  let _ : Unique {i // i = v} := ⟨⟨⟨v, rfl⟩⟩, fun a => Subtype.ext a.2⟩
  let Φ : X I ≃ᵐ P × ({i // ¬ i = v} → P) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => P) (fun i => i = v)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {i // i = v} P) (MeasurableEquiv.refl _))
  have hΦm : MeasurePreserving Φ volume ((volume : Measure P).prod volume) := by
    have h1 := measurePreserving_piEquivPiSubtypeProd (fun _ : I => (volume : Measure P)) (fun i => i = v)
    have h2 : MeasurePreserving (Prod.map (MeasurableEquiv.funUnique {i // i = v} P) id)
        ((@Measure.pi {i // i = v} (fun _ => P) (Subtype.fintype (fun i => i = v)) _ fun _ => (volume : Measure P)).prod
          (Measure.pi fun _ : {i // ¬ i = v} => (volume : Measure P)))
        ((volume : Measure P).prod (Measure.pi fun _ : {i // ¬ i = v} => (volume : Measure P))) := by
      convert (measurePreserving_funUnique (volume : Measure P) {i // i = v}).prod
        (MeasurePreserving.id (Measure.pi fun _ : {i // ¬ i = v} => (volume : Measure P))) <;> rfl
    exact h2.comp h1
  have hΦapp : ∀ z : X I, Φ z = (z v, fun i => z i.1) := fun z => rfl
  have hΦs : ∀ w r, Φ.symm (w, r) = Function.update (Φ.symm (iP, r)) v w := by
    intro w r
    apply Φ.injective
    have h0 := Φ.apply_symm_apply (iP, r)
    rw [Φ.apply_symm_apply, hΦapp]
    rw [hΦapp] at h0
    refine Prod.ext ?_ ?_
    · show w = Function.update (Φ.symm (iP, r)) v w v
      rw [Function.update_self]
    · funext i
      have h1 : Φ.symm (iP, r) i.1 = r i := congrFun (congrArg Prod.snd h0) i
      show r i = Function.update (Φ.symm (iP, r)) v w i.1
      rw [Function.update_of_ne i.2, h1]
  have hsymm := MeasurePreserving.symm Φ hΦm
  have hint2 : Integrable (fun q => b (Φ.symm q) • (c * ∏ i, fac i (Φ.symm q i))) ((volume : Measure P).prod volume) :=
    (hsymm.integrable_comp_emb Φ.symm.measurableEmbedding).2 hint
  have inner : ∀ r, ∫ w, b (Φ.symm (w, r)) • (c * ∏ i, fac i (Φ.symm (w, r) i)) = 0 := by
    intro r
    have e1 : ∀ w, b (Φ.symm (w, r)) • (c * ∏ i, fac i (Φ.symm (w, r) i)) =
        (b (Function.update (Φ.symm (iP, r)) v w) : ℂ) * (c * (fac v w * ∏ i ∈ Finset.univ.erase v, fac i (Φ.symm (iP, r) i))) := by
      intro w
      have hp : ∏ i ∈ Finset.univ.erase v, fac i (Function.update (Φ.symm (iP, r)) v w i) =
          ∏ i ∈ Finset.univ.erase v, fac i (Φ.symm (iP, r) i) :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hΦs w r, Complex.real_smul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Function.update_self, hp]
    simp_rw [e1]
    generalize (∏ i ∈ Finset.univ.erase v, fac i (Φ.symm (iP, r) i)) = K
    generalize Φ.symm (iP, r) = z0
    rw [← hE.integral_comp']
    have e2 : (fun q : ℝ × {y : ℝ // y ≠ 0} => (b (Function.update z0 v (E q)) : ℂ) * (c * (fac v (E q) * K))) =
        fun q => (fun x : ℝ => c * K * φ x) q.1 * (fun y : {y : ℝ // y ≠ 0} => (b (Function.update z0 v (E (0, y))) : ℂ)) q.2 := by
      funext q; obtain ⟨x, y⟩ := q; simp only [hfac]; rw [hb _ x y]; ring
    rw [e2, integral_prod_mul (fun x : ℝ => c * K * φ x) (fun y : {y : ℝ // y ≠ 0} => (b (Function.update z0 v (E (0, y))) : ℂ)),
      integral_const_mul, hφ]
    simp
  rw [← hsymm.integral_comp', integral_prod_symm _ hint2]
  simp only [inner, integral_zero]
end UpperTheory.Esk.DiagonalTermsContribution
