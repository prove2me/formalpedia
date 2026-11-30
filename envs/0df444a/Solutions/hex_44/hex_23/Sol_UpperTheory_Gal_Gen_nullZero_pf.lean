-- Prove2me | solution 1 for UpperTheory.Gal.Gen.nullZero_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:53:41.13727+00:00
-- url     : https://prove2.me/submissions/18af239d-993b-4548-9cda-1b6dfec3ba7c

import Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
import Definitions.hex_c2.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_NullZero
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


section
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen
private lemma pt_coe {n : ℕ} (θ : Fin n → UnitAddCircle) (i : Fin n) :
    ((pt θ i : ℂˣ) : ℂ) = ((AddCircle.toCircle (θ i) : Circle) : ℂ) := rfl
private lemma eval_cons_pt {n : ℕ} (s : UnitAddCircle) (θ : Fin n → UnitAddCircle)
    (p : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.eval (fun i => (pt (Fin.cons s θ : Fin (n + 1) → UnitAddCircle) i : ℂ)) p =
      Polynomial.eval ((AddCircle.toCircle s : Circle) : ℂ)
        (Polynomial.map (MvPolynomial.eval (fun i => (pt θ i : ℂ))) (MvPolynomial.finSuccEquiv ℂ n p)) := by
  rw [← MvPolynomial.eval_eq_eval_mv_eval']
  have h : (fun i => (pt (Fin.cons s θ : Fin (n + 1) → UnitAddCircle) i : ℂ)) =
      (Fin.cons ((AddCircle.toCircle s : Circle) : ℂ) (fun i => (pt θ i : ℂ)) : Fin (n + 1) → ℂ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [pt_coe]
  rw [h]
private lemma continuous_eval_pt {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Continuous fun θ : Fin n → UnitAddCircle => MvPolynomial.eval (fun i => (pt θ i : ℂ)) p := by
  have h1 : Continuous fun x : Fin n → ℂ => MvPolynomial.eval x p := MvPolynomial.continuous_eval p
  have h2 : Continuous fun θ : Fin n → UnitAddCircle => (fun i => (pt θ i : ℂ)) := by
    refine continuous_pi fun i => ?_
    simp only [pt_coe]
    exact continuous_subtype_val.comp ((AddCircle.continuous_toCircle).comp (continuous_apply i))
  exact h1.comp h2
private lemma circle_zero_null (r : Polynomial ℂ) (hr : r ≠ 0) :
    volume {s : UnitAddCircle | r.eval ((AddCircle.toCircle s : Circle) : ℂ) = 0} = 0 := by
  haveI : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun x => by
    have h := AddCircle.volume_closedBall (T := (1 : ℝ)) (x := x) 0
    simpa using h⟩
  have hinj : Function.Injective fun s : UnitAddCircle => ((AddCircle.toCircle s : Circle) : ℂ) :=
    Circle.coe_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have hfin : ({s : UnitAddCircle | r.eval ((AddCircle.toCircle s : Circle) : ℂ) = 0}).Finite := by
    refine Set.Finite.of_finite_image (f := fun s : UnitAddCircle => ((AddCircle.toCircle s : Circle) : ℂ)) ?_ hinj.injOn
    refine (Polynomial.finite_setOf_isRoot hr).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hs
  exact hfin.measure_zero _
end

set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen
namespace UpperTheory.Gal.Gen
theorem _root_.solution :
    UpperTheory.Gal.Gen.NullZero := by
  intro n
  induction n with
  | zero =>
    intro p hp
    obtain ⟨a, rfl⟩ : ∃ a, p = MvPolynomial.C a := ⟨_, MvPolynomial.eq_C_of_isEmpty p⟩
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hp
    refine Filter.Eventually.of_forall fun θ => ?_
    simpa using ha
  | succ n ih =>
    intro p hp
    have hq : MvPolynomial.finSuccEquiv ℂ n p ≠ 0 := by
      simpa using hp
    have hc := ih (MvPolynomial.finSuccEquiv ℂ n p).leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => UnitAddCircle) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => UnitAddCircle) 0 with he
    have hclosed : IsClosed {θ : Fin (n + 1) → UnitAddCircle |
        MvPolynomial.eval (fun i => (pt θ i : ℂ)) p = 0} :=
      isClosed_eq (continuous_eval_pt p) continuous_const
    have hm : MeasurableSet {z : UnitAddCircle × (Fin n → UnitAddCircle) |
        MvPolynomial.eval (fun i => (pt (e.symm z) i : ℂ)) p ≠ 0} :=
      e.symm.measurable hclosed.measurableSet.compl
    have hsymm : ∀ (s : UnitAddCircle) (θ : Fin n → UnitAddCircle),
        e.symm (s, θ) = (Fin.cons s θ : Fin (n + 1) → UnitAddCircle) := by
      intro s θ
      simp [he, MeasurableEquiv.piFinSuccAbove, Fin.insertNth_zero']
      rfl
    have hprod : ∀ᵐ z ∂(volume.prod volume : Measure (UnitAddCircle × (Fin n → UnitAddCircle))),
        MvPolynomial.eval (fun i => (pt (e.symm z) i : ℂ)) p ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
      refine (Measure.ae_ae_comm hm).2 ?_
      filter_upwards [hc] with θ' hθ'
      have hr : Polynomial.map (MvPolynomial.eval (fun i => (pt θ' i : ℂ)))
          (MvPolynomial.finSuccEquiv ℂ n p) ≠ 0 := by
        intro h
        apply hθ'
        rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero]
      refine ae_iff.2 (measure_mono_null ?_ (circle_zero_null _ hr))
      intro s hs
      have hs' : MvPolynomial.eval (fun i => (pt (e.symm (s, θ')) i : ℂ)) p = 0 := by
        by_contra h
        exact hs h
      rw [hsymm, eval_cons_pt] at hs'
      exact hs'
    have := hmp.quasiMeasurePreserving.ae hprod
    filter_upwards [this] with θ hθ
    rw [e.symm_apply_apply] at hθ
    exact hθ
end UpperTheory.Gal.Gen
