-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.independentRestrictedProjectionFactor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:55:55.102671+00:00
-- url     : https://prove2.me/submissions/567e4ac6-0854-46a6-baaa-3fb9c2cf0dcf

import Theorems.hex_7b.hex_ba.Thm_Kyprianou_Ch06_WorkerC_independentRestrictedProjectionProduct
open MeasureTheory Measure ProbabilityTheory Set Function
open scoped ENNReal
set_option autoImplicit false

/-- If each of two independent restricted marginal laws is a scalar multiple
of another restricted law, arbitrary joint projected events factor likewise. -/
theorem solution {Omega A B C D : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → A) (V : Omega → B) (hU : Measurable U) (hV : Measurable V)
    (hI : IndepFun U V P)
    (f : A → C) (g : B → D) (hf : Measurable f) (hg : Measurable g)
    (E E0 : Set A) (K K0 : Set B)
    (hE : MeasurableSet E) (hE0 : MeasurableSet E0)
    (hK : MeasurableSet K) (hK0 : MeasurableSet K0)
    (p q : ENNReal)
    (h1 : ∀ A : Set C, MeasurableSet A →
      P (U ⁻¹' E ∩ (f ∘ U) ⁻¹' A) = p * P (U ⁻¹' E0 ∩ (f ∘ U) ⁻¹' A))
    (h2 : ∀ B : Set D, MeasurableSet B →
      P (V ⁻¹' K ∩ (g ∘ V) ⁻¹' B) = q * P (V ⁻¹' K0 ∩ (g ∘ V) ⁻¹' B))
    (J : Set (C × D)) (hJ : MeasurableSet J) :
    P ((U ⁻¹' E ∩ V ⁻¹' K) ∩ (fun w => (f (U w),g (V w))) ⁻¹' J) =
      (p*q) * P ((U ⁻¹' E0 ∩ V ⁻¹' K0) ∩ (fun w => (f (U w),g (V w))) ⁻¹' J) := by
  let A1 := ((P.map U).restrict E).map f
  let A0 := ((P.map U).restrict E0).map f
  let B1 := ((P.map V).restrict K).map g
  let B0 := ((P.map V).restrict K0).map g
  have hA : A1 = p • A0 := by
    ext A hA
    simp only [A1,A0,Measure.map_apply hf hA,Measure.restrict_apply (hf hA),
      Measure.map_apply hU ((hf hA).inter hE),Measure.map_apply hU ((hf hA).inter hE0),
      Measure.smul_apply,smul_eq_mul]
    simpa only [preimage_inter,preimage_comp,inter_comm] using h1 A hA
  have hB : B1 = q • B0 := by
    ext B hB
    simp only [B1,B0,Measure.map_apply hg hB,Measure.restrict_apply (hg hB),
      Measure.map_apply hV ((hg hB).inter hK),Measure.map_apply hV ((hg hB).inter hK0),
      Measure.smul_apply,smul_eq_mul]
    simpa only [preimage_inter,preimage_comp,inter_comm] using h2 B hB
  let H : Omega → C × D := fun w => (f (U w),g (V w))
  have hH : Measurable H := (hf.comp hU).prodMk (hg.comp hV)
  have hp := Kyprianou.Ch06.WorkerC.independentRestrictedProjectionProduct
    P U V hU hV hI f g hf hg E K hE hK
  have hp0 := Kyprianou.Ch06.WorkerC.independentRestrictedProjectionProduct
    P U V hU hV hI f g hf hg E0 K0 hE0 hK0
  have he : (P.restrict (U ⁻¹' E ∩ V ⁻¹' K)).map H =
      (p*q) • (P.restrict (U ⁻¹' E0 ∩ V ⁻¹' K0)).map H := by
    change (P.restrict (U ⁻¹' E ∩ V ⁻¹' K)).map H = _
    rw [hp,hp0]
    change A1.prod B1 = (p*q) • A0.prod B0
    rw [hA,hB]
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have hh := congrArg (fun mu : Measure (C × D) => mu J) he
  rw [Measure.map_apply hH hJ,Measure.smul_apply,Measure.map_apply hH hJ,
    Measure.restrict_apply (hH hJ),Measure.restrict_apply (hH hJ)] at hh
  simpa only [inter_comm,smul_eq_mul] using hh
