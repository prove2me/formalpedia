-- Prove2me | solution 1 for ExPostPrivacy.fixed_bridge_residual
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:27:27.388098+00:00
-- url     : https://prove2.me/submissions/0c1d7643-1fbd-43b3-8608-ffed90f73a5e

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges
open MeasureTheory ProbabilityTheory Filter Topology ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {μ : Measure Ω}

private abbrev U := Set.Iic (1:ℝ≥0)
private abbrev P (t : ℝ≥0) := {s : ℝ≥0 // s ≤ t ∨ s = 1}
private def aT (t : ℝ≥0) (u : U) := t + (1-t) * u.val
private def rr (t : ℝ≥0) (z : ℝ≥0 → ℝ) (u : U) :=
  (Real.sqrt (1-(t:ℝ)))⁻¹ * ((z (aT t u) - z t) - (u.val:ℝ) * (z 1 - z t))
private def old (t : ℝ≥0) (z : ℝ≥0 → ℝ) (s : P t) := z s.val

private theorem time_le {t : ℝ≥0} (ht : t < 1) (u : U) : aT t u ≤ 1 := by
  unfold aT
  calc
    _ ≤ t + (1-t)*1 := by gcongr; exact u.property
    _ = 1 := by rw [mul_one, add_tsub_cancel_of_le ht.le]

private theorem indep_rr {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) {t : ℝ≥0} (ht : t < 1) :
    IndepFun (fun w => old t (fun s => B s w)) (fun w => rr t (fun s => B s w)) μ := by
  have : IsProbabilityMeasure μ := h.isGaussianProcess.isProbabilityMeasure
  let X := fun s : P t => B s.val
  let Y := fun (u : U) w => rr t (fun s => B s w) u
  have hg : IsGaussianProcess (Sum.elim X Y) μ := by
    apply h.isGaussianProcess.of_isGaussianProcess
    rintro (s|u)
    · exact ⟨{s.val},
        { toFun := fun x => x ⟨s.val,by simp⟩
          map_add' := by intro; intros; rfl
          map_smul' := by intro; intros; rfl
          cont := by fun_prop }, fun _ => rfl⟩
    · exact ⟨{t,1,aT t u},
        { toFun := fun x => (Real.sqrt (1-(t:ℝ)))⁻¹ *
            ((x ⟨aT t u,by simp⟩ - x ⟨t,by simp⟩) -
             (u.val:ℝ)*(x ⟨1,by simp⟩ - x ⟨t,by simp⟩))
          map_add' := by intro x y; simp; ring
          map_smul' := by intro r x; simp; ring
          cont := by fun_prop }, fun _ => rfl⟩
  have h2 (s : ℝ≥0) := (h.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero hg
    (fun s => (hm s.val).aemeasurable) (fun u => by unfold Y rr; fun_prop)
  intro s u
  change covariance (B s.val)
    ((Real.sqrt (1-(t:ℝ)))⁻¹ • ((B (aT t u) - B t) - (u.val:ℝ) • (B 1 - B t))) μ = 0
  rw [covariance_smul_right, covariance_sub_right (h2 _) ((h2 _).sub (h2 _))
    (((h2 _).sub (h2 _)).const_smul _), covariance_smul_right,
    covariance_sub_right (h2 _) (h2 _) (h2 _), covariance_sub_right (h2 _) (h2 _) (h2 _),
    h.covariance_eval, h.covariance_eval, h.covariance_eval]
  rcases s.property with hs|hs
  · have hs' : s.val ≤ aT t u := hs.trans (le_add_right le_rfl)
    rw [min_eq_left hs', min_eq_left hs, min_eq_left (hs.trans ht.le)]
    ring
  · rw [hs,min_eq_right (time_le ht u), min_eq_right ht.le, min_self]
    simp only [aT, NNReal.coe_add,NNReal.coe_mul,NNReal.coe_sub ht.le,NNReal.coe_one]
    ring

private def pin (z : ℝ≥0 → ℝ) (u : U) := z u.val - (u.val:ℝ) * z 1

private theorem rr_law {B : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal B μ)
    (hm : ∀ t, Measurable (B t)) {t : ℝ≥0} (ht : t < 1) :
    μ.map (fun w => rr t (fun s => B s w)) = μ.map (fun w => pin (fun s => B s w)) := by
  have : IsProbabilityMeasure μ := h.isGaussianProcess.isProbabilityMeasure
  let C := fun s w => (Real.sqrt ((1-t:ℝ≥0):ℝ))⁻¹ * (B (t+(1-t)*s) w - B t w)
  have hc : IsBrownianReal C μ := (h.shift t).smul (tsub_pos_of_lt ht).ne'
  have mc : Measurable (fun w s => C s w) := by unfold C; fun_prop
  have mb : Measurable (fun w s => B s w) := measurable_pi_lambda _ hm
  have he : μ.map (fun w s => C s w) = μ.map (fun w s => B s w) := by
    refine (map_eq_iff_forall_finset_map_restrict_eq (X := C) (Y := B)
      mc.aemeasurable mb.aemeasurable).mpr (fun I => ?_)
    exact (hc.hasLaw I).map_eq.trans (h.hasLaw I).map_eq.symm
  have hp : Measurable pin := by unfold pin; fun_prop
  have heq : (fun w => rr t (fun s => B s w)) = pin ∘ (fun w s => C s w) := by
    funext w u
    simp only [pin, Function.comp_apply, C, rr, aT, mul_one, add_tsub_cancel_of_le ht.le,
      NNReal.coe_sub ht.le, NNReal.coe_one]
    ring
  rw [heq, ← Measure.map_map hp mc, he, Measure.map_map hp mb]
  rfl

private theorem assoc_indep {A F R : Type} [MeasurableSpace A] [MeasurableSpace F]
    [MeasurableSpace R] [IsProbabilityMeasure μ] {a : Ω → A} {f : Ω → F} {r : Ω → R}
    (ma : Measurable a) (mf : Measurable f) (mr : Measurable r)
    (hi : IndepFun a (fun w => (f w,r w)) μ) (h : IndepFun f r μ) :
    IndepFun (fun w => (a w,f w)) r μ := by
  have hi' := hi.comp measurable_id measurable_fst
  apply (indepFun_iff_map_prod_eq_prod_map_map (ma.prodMk mf).aemeasurable mr.aemeasurable).mpr
  have ha : IndepFun a f μ := hi'
  rw [ha.map_prod_eq_prod_map_map ma.aemeasurable mf.aemeasurable,
    ← MeasurableEquiv.prodAssoc.map_measurableEquiv_injective.eq_iff,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((ma.prodMk mf).prodMk mr),
    Measure.prodAssoc_prod]
  change μ.map (fun w => (a w,f w,r w)) = _
  rw [hi.map_prod_eq_prod_map_map ma.aemeasurable (mf.prodMk mr).aemeasurable,
      h.map_prod_eq_prod_map_map mf.aemeasurable mr.aemeasurable]

private def prev (t : ℝ≥0) (B : ℝ≥0 → Ω → Vec d) (w : Ω) (i : Fin d) :=
  old t (fun s => B s w i)
private def arc (t : ℝ≥0) (B : ℝ≥0 → Ω → Vec d) (w : Ω) (i : Fin d) :=
  rr t (fun s => B s w i)
private def std (B : ℝ≥0 → Ω → Vec d) (w : Ω) (i : Fin d) :=
  pin (fun s => B s w i)
private theorem meas_B {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) (s : ℝ≥0) : Measurable (B s) :=
  hB.2.1.comp (measurable_const.prodMk measurable_id)
private theorem meas_prev {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) (t : ℝ≥0) :
    Measurable (prev t B) := by
  have := meas_B hB
  unfold prev old
  fun_prop
private theorem meas_arc {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) (t : ℝ≥0) :
    Measurable (arc t B) := by
  have := meas_B hB
  unfold arc rr
  fun_prop

private theorem vec_indep {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) {t : ℝ≥0} (ht : t < 1) :
    IndepFun (prev t B) (arc t B) μ ∧ μ.map (arc t B) = μ.map (std B) := by
  have : IsProbabilityMeasure μ := hB.1
  let F := fun i w => prev t B w i
  let R := fun i w => arc t B w i
  let Z := fun i w => std B w i
  have mb (i : Fin d) (s : ℝ≥0) : Measurable (fun w => B s w i) :=
    (measurable_pi_apply i).comp (meas_B hB s)
  have hf (i : Fin d) : Measurable (F i) :=
    (measurable_pi_apply i).comp (meas_prev hB t)
  have hr (i : Fin d) : Measurable (R i) :=
    (measurable_pi_apply i).comp (meas_arc hB t)
  have hz (i : Fin d) : Measurable (Z i) := by
    have := meas_B hB
    unfold Z std pin
    fun_prop
  have ifr : iIndepFun (fun i w => (F i w, R i w)) μ :=
    hB.2.2.2.comp (γ := fun _ => (P t → ℝ) × (U → ℝ))
      (fun _ z => (old t z,rr t z)) (by intro; unfold old rr; fun_prop)
  have iF : iIndepFun F μ := ifr.comp (γ := fun _ => P t → ℝ)
    (fun _ => Prod.fst) (fun _ => measurable_fst)
  have iR : iIndepFun R μ := ifr.comp (γ := fun _ => U → ℝ)
    (fun _ => Prod.snd) (fun _ => measurable_snd)
  have iZ : iIndepFun Z μ := hB.2.2.2.comp (γ := fun _ => U → ℝ)
    (fun _ => pin) (by intro; unfold pin; fun_prop)
  have hF : μ.map (prev t B) = Measure.pi (fun i => μ.map (F i)) :=
    iF.map_fun_eq_pi_map (fun i => (hf i).aemeasurable)
  have hR : μ.map (arc t B) = Measure.pi (fun i => μ.map (R i)) :=
    iR.map_fun_eq_pi_map (fun i => (hr i).aemeasurable)
  constructor
  · have : ∀ i, IsProbabilityMeasure (μ.map (F i)) :=
      fun i => Measure.isProbabilityMeasure_map (hf i).aemeasurable
    have : ∀ i, IsProbabilityMeasure (μ.map (R i)) :=
      fun i => Measure.isProbabilityMeasure_map (hr i).aemeasurable
    apply (indepFun_iff_map_prod_eq_prod_map_map
      (meas_prev hB t).aemeasurable (meas_arc hB t).aemeasurable).mpr
    have hfr (i : Fin d) : μ.map (fun w => (F i w, R i w)) = (μ.map (F i)).prod (μ.map (R i)) :=
      (indep_rr (hB.2.2.1 i) (mb i) ht).map_prod_eq_prod_map_map
        (hf i).aemeasurable (hr i).aemeasurable
    have he := ifr.map_fun_eq_pi_map (fun i => ((hf i).prodMk (hr i)).aemeasurable)
    simp_rw [hfr] at he
    have e := measurePreserving_arrowProdEquivProdArrow _ _ (Fin d)
      (fun i => μ.map (F i)) (fun i => μ.map (R i))
    rw [hF, hR, ← e.map_eq, ← he, Measure.map_map e.measurable
      (measurable_pi_lambda _ (fun i => (hf i).prodMk (hr i)))]
    rfl
  · have hv (i : Fin d) : μ.map (R i) = μ.map (Z i) :=
      rr_law (hB.2.2.1 i) (mb i) ht
    rw [hR]
    simp_rw [hv]
    exact (iZ.map_fun_eq_pi_map (fun i => (hz i).aemeasurable)).symm

private def transposeArc (z : Fin d → U → ℝ) : UnitArc d := fun u i => z i u

omit [MeasurableSpace Ω] in
private theorem transposeArc_arc {t : ℝ≥0} (ht : t < 1) (B : ℝ≥0 → Ω → Vec d) (A : Ω → Vec d) (b : Vec d) :
    residualArc (pinned 1 A b B) (fun _ => t) b = transposeArc ∘ arc t B := by
  funext w u i
  change (Real.sqrt (1-(t:ℝ)))⁻¹ *
      (pinned 1 A b B (aT t u) w i - interpolate u.val (pinned 1 A b B t w) b i) = arc t B w i u
  simp only [pinned,interpolate,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,NNReal.coe_one,
    div_one,arc,rr]
  have he : (aT t u:ℝ) = t + (1-(t:ℝ))*u.val := by
    simp only [aT, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub ht.le, NNReal.coe_one]
  rw [he]
  ring

omit [MeasurableSpace Ω] in
private theorem transposeArc_std (B : ℝ≥0 → Ω → Vec d) :
    (fun w (u : U) => pinned 1 (fun _ => 0) 0 B u.val w) = transposeArc ∘ std B := by
  funext w u i
  simp [pinned,interpolate,transposeArc,std,pin]

private theorem hist_indep {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ)
    {A : Ω → Vec d} (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) {t : ℝ≥0} (ht : t < 1) :
    IndepFun (fun w (s : Set.Iic t) => pinned 1 A b B s.val w)
      (residualArc (pinned 1 A b B) (fun _ => t) b) μ := by
  have : IsProbabilityMeasure μ := hB.1
  let pair := fun (z : ℝ≥0 → Vec d) =>
    (fun (i : Fin d) => old t (fun s => z s i), fun i => rr t (fun s => z s i))
  have hm : Measurable pair := by unfold pair old rr; fun_prop
  have hi : IndepFun A (fun w => (prev t B w,arc t B w)) μ := hind.comp measurable_id hm
  have hj := assoc_indep hA (meas_prev hB t) (meas_arc hB t) hi (vec_indep hB ht).1
  let F := fun (p : Vec d × (Fin d → P t → ℝ)) (s : Set.Iic t) =>
    interpolate ((s.val:ℝ)/(↑(1:ℝ≥0):ℝ)) p.1 b +
      (fun i => p.2 i ⟨s.val,Or.inl s.property⟩) -
      ((s.val:ℝ)/(↑(1:ℝ≥0):ℝ)) • (fun i => p.2 i ⟨1,Or.inr rfl⟩)
  have hf : Measurable F := by unfold F interpolate; fun_prop
  have hg : Measurable (transposeArc (d := d)) := by unfold transposeArc; fun_prop
  rw [transposeArc_arc ht]
  exact hj.comp hf hg
theorem solution {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ) (t : ℝ≥0) (ht : t < 1) :
    let X := pinned 1 A b B
    let Z := pinned 1 (fun _ => 0) 0 B
    ∀ E : Set Ω, MeasurableSet E → MeasurableSet[bridgeField X t] E →
      ∀ S : Set (UnitArc d), MeasurableSet S →
        μ (E ∩ (residualArc X (fun _ => t) b ⁻¹' S)) = μ E * (segmentLaw μ 1 Z) S := by
  intro X Z E _ he S hs
  have hi := hist_indep hB hA b hind ht
  have hg : Measurable (transposeArc (d := d)) := by unfold transposeArc; fun_prop
  have hm : Measurable (residualArc X (fun _ => t) b) := by
    unfold X
    rw [transposeArc_arc ht]
    exact hg.comp (meas_arc hB t)
  have hms : Measurable (std B) := by
    have := meas_B hB
    unfold std pin
    fun_prop
  have heq : μ.map (residualArc X (fun _ => t) b) = segmentLaw μ 1 Z := by
    unfold X Z segmentLaw
    rw [transposeArc_arc ht, transposeArc_std, ← Measure.map_map hg (meas_arc hB t),
      ← Measure.map_map hg hms, (vec_indep hB ht).2]
  rw [← heq, Measure.map_apply hm hs]
  exact hi.meas_inter he ⟨S,hs,rfl⟩
