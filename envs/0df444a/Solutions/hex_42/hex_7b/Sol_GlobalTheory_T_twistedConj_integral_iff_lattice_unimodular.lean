-- Prove2me | solution 1 for GlobalTheory.T.twistedConj_integral_iff_lattice_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:22:20.806261+00:00
-- url     : https://prove2.me/submissions/a0ee9b82-79be-48d0-9206-6a2523083283

import Mathlib
import Definitions.hex_25.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodular
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_0a.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjIntegralIffLatticeUnimodularStatement
import Theorems.hex_e2.hex_f3.Thm_GlobalTheory_TwOrbLat_crd_injective
import Theorems.hex_88.hex_9c.Thm_GlobalTheory_TwOrbLat_crd_ofCrd
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_TwOrbLat_crd_smul
import Theorems.hex_3f.hex_e3.Thm_GlobalTheory_TwOrbLat_crd_sum
import Theorems.hex_7c.hex_dd.Thm_GlobalTheory_TwOrbLat_latOf_eq
import Theorems.hex_4e.hex_a0.Thm_GlobalTheory_TwOrbUnimod_PhiU_mem
import Theorems.hex_f5.hex_f2.Thm_GlobalTheory_TwOrbUnimod_herm_add_left
import Theorems.hex_e7.hex_f3.Thm_GlobalTheory_TwOrbUnimod_herm_crd
import Theorems.hex_c0.hex_ef.Thm_GlobalTheory_TwOrbUnimod_herm_smul_left
import Theorems.hex_02.hex_2b.Thm_GlobalTheory_TwOrbUnimod_herm_zero_left
import Theorems.hex_6b.hex_0a.Thm_GlobalTheory_TwOrbUnimod_invT_mem_iff
import Theorems.hex_55.hex_65.Thm_GlobalTheory_TwOrbUnimod_mem_GLint_iff_dual
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
noncomputable section
namespace GlobalTheory.TwOrbUnimod
open GlobalTheory.TwOrbLat
theorem twist_integral_iff_unimodular : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → (∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) → ∀ (a : ℕ) (B : GlobalTheory.UnitLemma.InvAlg K) (β : B.Aˣ) (b : Module.Basis (Fin a) K.E B.A) (δ : GLw a w), (∀ i j, ((δ.val * GlobalTheory.Tw.Phi a (w.adicCompletion E))⁻¹)ᵀ i j = e (B.herm β (b i) (b j))) → ∀ q : GLw a w, (q⁻¹ * δ * thL a w q ∈ GlobalTheory.LFun.KGL w a ↔ ∀ z, z ∈ GlobalTheory.TwLat.lat e b q ↔ ∀ y ∈ GlobalTheory.TwLat.lat e b q, B.herm β y z ∈ (algebraMap K.O K.E).range) := by
  intro E _ _ _ w hw K e he hO a B β b δ hG q
  set F := w.adicCompletion E
  set c := cj w
  have hS : ∀ x : F, x ∈ Ov E w ↔ Valued.v x ≤ 1 := fun x => by
    simp only [Ov]
    first
    | exact Iff.rfl
    | exact IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers E w
    | exact Valued.mem_integer_iff _ _
  have hR : ∀ x, x ∈ (algebraMap K.O K.E).range ↔ e x ∈ Ov E w := fun x => by rw [hO, hS]
  have hc2 : ∀ x, c (c x) = x := fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he, ← he, K.c_c]
  have hcR : ∀ x, K.c x ∈ (algebraMap K.O K.E).range ↔ x ∈ (algebraMap K.O K.E).range := by
    have h1 : ∀ x, x ∈ (algebraMap K.O K.E).range → K.c x ∈ (algebraMap K.O K.E).range := by
      rintro _ ⟨o, rfl⟩
      obtain ⟨o', ho'⟩ := K.c_int o
      exact ⟨o', ho'.symm⟩
    exact fun x => ⟨fun h => K.c_c x ▸ h1 _ h, h1 x⟩
  have hcS : ∀ x, c x ∈ Ov E w ↔ x ∈ Ov E w := fun x => by
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [← he, ← hR, ← hR, hcR]
  have hGram : GlobalTheory.TwLat.gram e b (β : B.A) = ((δ.val * GlobalTheory.Tw.Phi a F)⁻¹)ᵀ := by
    exact Matrix.ext fun i j => (hG i j).symm
  set Yg : GLw a w := invT a F (q⁻¹ * (δ * PhiU a F) * invT a F (GeneralLinearGroup.map c q)) with hYg
  have hY : Yg.val = q.valᵀ * GlobalTheory.TwLat.gram e b (β : B.A) * q.val.map c := by
    rw [hGram]
    show ((q⁻¹ * (δ * PhiU a F) * invT a F (GeneralLinearGroup.map c q))⁻¹).valᵀ = _
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, ← map_inv (invT a F)]
    simp only [Units.val_mul, Matrix.transpose_mul]
    have h2 : (invT a F (GeneralLinearGroup.map c q)⁻¹).val = (GeneralLinearGroup.map c q).valᵀ := by
      show ((GeneralLinearGroup.map c q)⁻¹⁻¹).valᵀ = _
      rw [inv_inv]
    rw [h2, Matrix.transpose_transpose, Matrix.coe_units_inv, Units.val_mul]
    rfl
  have step1 : q⁻¹ * δ * thL a w q ∈ GlobalTheory.LFun.KGL w a ↔ Yg ∈ GlobalTheory.LFun.KGL w a := by
    have hth : thL a w q = PhiU a F * invT a F (GeneralLinearGroup.map c q) * (PhiU a F)⁻¹ := by
      simp only [GlobalTheory.BCT.thL, if_neg hw]
      rfl
    have hP : PhiU a F ∈ GlobalTheory.LFun.KGL w a := PhiU_mem _
    rw [hth, show q⁻¹ * δ * (PhiU a F * invT a F (GeneralLinearGroup.map c q) * (PhiU a F)⁻¹) =
      (q⁻¹ * (δ * PhiU a F) * invT a F (GeneralLinearGroup.map c q)) * (PhiU a F)⁻¹ by group,
      Subgroup.mul_mem_cancel_right _ (inv_mem hP), hYg, invT_mem_iff]
  have step2 : (∀ z, z ∈ GlobalTheory.TwLat.lat e b q ↔ ∀ y ∈ GlobalTheory.TwLat.lat e b q, B.herm β y z ∈ (algebraMap K.O K.E).range) ↔
      ∀ u : Fin a → F, (∀ j, u j ∈ Ov E w) ↔ ∀ i, (Yg.1 *ᵥ (c ∘ u)) i ∈ Ov E w := by
    set y : Fin a → B.A := fun j => ofCrd e b fun i => q.val i j with hy
    have hcrdy : ∀ j, crd e b (y j) = fun i => q.val i j := fun j => crd_ofCrd e b _
    have hL : GlobalTheory.TwLat.lat e b q = Submodule.span K.O (Set.range y) := latOf_eq e b q
    have hcomb : ∀ t : Fin a → K.E, crd e b (∑ j, t j • y j) = q.val *ᵥ fun j => e (t j) := by
      intro t
      rw [crd_sum]
      funext i
      simp [crd_smul, hcrdy, Finset.sum_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hinv : ∀ u v : Fin a → F, q.val *ᵥ u = q.val *ᵥ v → u = v := by
      intro u v h
      have := congrArg (fun x => (q⁻¹).val *ᵥ x) h
      simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] using this
    let zOf : (Fin a → F) → B.A := fun u => ofCrd e b (q.val *ᵥ u)
    have hz : ∀ u, crd e b (zOf u) = q.val *ᵥ u := fun u => crd_ofCrd e b _
    have hsurj : ∀ z, ∃ u, z = zOf u := fun z => ⟨(q⁻¹).val *ᵥ crd e b z, by
      apply crd_injective e b
      rw [hz, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]⟩
    have hmem : ∀ u, zOf u ∈ GlobalTheory.TwLat.lat e b q ↔ ∀ j, u j ∈ Ov E w := by
      intro u
      rw [hL, Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨f, hf⟩
        have h1 : (∑ j, f j • y j) = ∑ j, (algebraMap K.O K.E (f j)) • y j :=
          Finset.sum_congr rfl fun j _ => (algebraMap_smul K.E (f j) (y j)).symm
        have h2 := congrArg (crd e b) (h1.symm.trans hf)
        rw [hcomb, hz] at h2
        have h3 := hinv _ _ h2
        intro j
        rw [← h3]
        exact (hR _).1 ⟨f j, rfl⟩
      · intro hu
        choose o ho using fun j => (hR (e.symm (u j))).2 (by rw [RingEquiv.apply_symm_apply]; exact hu j)
        refine ⟨o, ?_⟩
        apply crd_injective e b
        rw [show (∑ j, o j • y j) = ∑ j, (algebraMap K.O K.E (o j)) • y j from
          Finset.sum_congr rfl fun j _ => (algebraMap_smul K.E (o j) (y j)).symm, hcomb, hz]
        congr 1
        funext j
        rw [ho, RingEquiv.apply_symm_apply]
    have hdual : ∀ z, (∀ x ∈ GlobalTheory.TwLat.lat e b q, B.herm β x z ∈ (algebraMap K.O K.E).range) ↔
        ∀ i, B.herm β (y i) z ∈ (algebraMap K.O K.E).range := by
      intro z
      rw [hL]
      constructor
      · intro h i; exact h _ (Submodule.subset_span ⟨i, rfl⟩)
      · intro h x hx
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
        | zero => rw [herm_zero_left]; exact zero_mem _
        | add x x' _ _ hx hx' => rw [herm_add_left]; exact add_mem hx hx'
        | smul o x _ hx => rw [← algebraMap_smul K.E o x, herm_smul_left]; exact mul_mem ⟨o, rfl⟩ hx
    have hform : ∀ u i, e (B.herm β (y i) (zOf u)) = (Yg.1 *ᵥ (c ∘ u)) i := by
      intro u i
      rw [herm_crd e b c he, hcrdy, hz, hY]
      have hcu : c ∘ (q.val *ᵥ u) = q.val.map c *ᵥ (c ∘ u) := funext fun k => RingHom.map_mulVec c _ _ k
      rw [hcu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    constructor
    · intro h u
      rw [← hmem, h, hdual]
      exact forall_congr' fun i => by rw [hR, hform]
    · intro h z
      obtain ⟨u, rfl⟩ := hsurj z
      rw [hmem, hdual, h u]
      exact forall_congr' fun i => by rw [hR, hform]
  rw [step1, step2]
  exact mem_GLint_iff_dual c hc2 hcS Yg
end GlobalTheory.TwOrbUnimod
end
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), ¬ IsSplitAt w → ∀ (K : GlobalTheory.UnitLemma.UQ) (e : K.E ≃+* w.adicCompletion E), (∀ x, e (K.c x) = cj w (e x)) → (∀ x, x ∈ (algebraMap K.O K.E).range ↔ Valued.v (e x) ≤ 1) → ∀ (a : ℕ) (B : GlobalTheory.UnitLemma.InvAlg K) (β : B.Aˣ) (b : Module.Basis (Fin a) K.E B.A) (δ : GLw a w), (∀ i j, ((δ.val * GlobalTheory.Tw.Phi a (w.adicCompletion E))⁻¹)ᵀ i j = e (B.herm β (b i) (b j))) → ∀ q : GLw a w, (q⁻¹ * δ * thL a w q ∈ GlobalTheory.LFun.KGL w a ↔ ∀ z, z ∈ GlobalTheory.TwLat.lat e b q ↔ ∀ y ∈ GlobalTheory.TwLat.lat e b q, B.herm β y z ∈ (algebraMap K.O K.E).range) := by
  first | exact @GlobalTheory.TwOrbUnimod.twist_integral_iff_unimodular | exact GlobalTheory.TwOrbUnimod.twist_integral_iff_unimodular | (intros; apply GlobalTheory.TwOrbUnimod.twist_integral_iff_unimodular <;> assumption)
