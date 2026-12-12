-- Prove2me | solution 1 for ExPostPrivacy.vector_brownian_grid
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:06:38.04968+00:00
-- url     : https://prove2.me/submissions/86ea694d-0533-4928-8b1e-82b407126777

import Theorems.hex_b7.hex_09.Thm_EthierKurtz_exists_isStandardBrownian
import Definitions.hex_c0.hex_06.Def_ExPostPrivacy_Adaptive
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section

private def inc (g : Schedule) (n : ℕ) (i : Fin (n+1)) (z : ℝ≥0 → ℝ) : ℝ :=
  if i.val = n then z (g.t n).toNNReal
  else z (g.t i.val).toNNReal - z (g.t (i.val+1)).toNNReal

private def varAt (g : Schedule) (n : ℕ) (i : Fin (n+1)) : ℝ≥0 :=
  Real.toNNReal (if i.val = n then g.t n else g.t i.val - g.t (i.val+1))

private theorem inc_meas (g : Schedule) (n : ℕ) (i : Fin (n+1)) : Measurable (inc g n i) := by
  unfold inc
  split_ifs
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply _).sub (measurable_pi_apply _)

private theorem inc_indep {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (g : Schedule) (n : ℕ) :
    iIndepFun (fun i w => inc g n i (fun t => B t w)) μ := by
  let r : ℕ → ℝ≥0 := fun k => if k = 0 then 0 else (g.t (n+1-k)).toNNReal
  have hr : Monotone r := by
    intro k l h
    by_cases hk : k = 0
    · simp [r, hk]
    have hl : l ≠ 0 := by omega
    simp only [r, if_neg hk, if_neg hl]
    exact Real.toNNReal_mono (g.dec (by omega))
  let f := fun i : Fin (n+1) => n-i.val
  have hf : Function.Injective f := by
    intro i j h
    unfold f at h
    omega
  have h := (hB.hasIndepIncrements.nat hr).precomp hf
  refine iIndepFun.congr ?_ h
  intro i
  filter_upwards [hB.eval_zero_ae_eq_zero] with w hw
  have e : n+1-(n-i.val+1) = i.val := by omega
  have e' : n+1-(n-i.val) = i.val+1 := by omega
  by_cases hi : i.val = n
  · simp [inc, f, r, hi, hw]
  · have he : n-i.val ≠ 0 := by omega
    simp [inc, f, r, hi, he, e, e']

private theorem inc_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (g : Schedule) (n : ℕ) (i : Fin (n+1)) :
    HasLaw (fun w => inc g n i (fun t => B t w)) (gaussianReal 0 (varAt g n i)) μ := by
  unfold inc varAt
  split_ifs
  · exact hB.hasLaw_eval _
  · have he : nndist ((g.t i.val).toNNReal : ℝ) ((g.t (i.val+1)).toNNReal : ℝ) =
        (g.t i.val - g.t (i.val+1)).toNNReal := by
      apply NNReal.eq
      rw [coe_nndist, Real.coe_toNNReal _ (g.pos _).le, Real.coe_toNNReal _ (g.pos _).le,
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (g.dec (Nat.le_succ _))),
        Real.coe_toNNReal _ (sub_nonneg.mpr (g.dec (Nat.le_succ _)))]
    rw [← he]
    exact hB.hasLaw_sub _ _

private theorem matrix_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {d m : ℕ} (V : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (V i)]
    (X : Fin d → Fin m → Ω → ℝ) (hm : ∀ j i, Measurable (X j i))
    (h1 : iIndepFun (fun j w i => X j i w) μ) (h2 : ∀ j, iIndepFun (X j) μ)
    (h3 : ∀ j i, HasLaw (X j i) (V i) μ) :
    HasLaw (fun w i j => X j i w) (Measure.pi (fun i => Measure.pi (fun _ : Fin d => V i))) μ := by
  let L := fun i => Measure.pi (fun _ : Fin d => V i)
  let ν := Measure.pi L
  let G := fun p : Fin m × Fin d => V p.1
  let Y := fun (i : Fin m) (j : Fin d) (y : Fin m → Vec d) => y i j
  have hx : iIndepFun (fun (p : Fin m × Fin d) w => X p.2 p.1 w) μ :=
    (iIndepFun_uncurry' hm h1 h2).precomp (Equiv.prodComm (Fin m) (Fin d)).injective
  have hX : HasLaw (fun w (p : Fin m × Fin d) => X p.2 p.1 w) (Measure.pi G) μ :=
    hx.hasLaw_pi (fun p => h3 _ _)
  have hY (i : Fin m) (j : Fin d) : HasLaw (Y i j) (V i) ν :=
    (measurePreserving_eval (fun _ : Fin d => V i) j).hasLaw.comp
      (measurePreserving_eval L i).hasLaw
  have hy1 : iIndepFun (fun i w j => Y i j w) ν :=
    iIndepFun_pi (μ := L) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hy2 (i : Fin m) : iIndepFun (Y i) ν :=
    (iIndepFun_iff_hasLaw_pi_pi (hY i)).mpr (measurePreserving_eval L i).hasLaw
  have hy : HasLaw (fun y (p : Fin m × Fin d) => Y p.1 p.2 y) (Measure.pi G) ν :=
    (iIndepFun_uncurry' (X := Y) (by intro i j; unfold Y; fun_prop) hy1 hy2).hasLaw_pi
      (fun p => hY _ _)
  let F := fun (x : Fin m × Fin d → ℝ) i j => x (i,j)
  have hf : Measurable F := by unfold F; fun_prop
  have hF : HasLaw F ν (Measure.pi G) := by
    refine ⟨hf.aemeasurable, ?_⟩
    rw [← hy.map_eq, Measure.map_map hf (by unfold Y; fun_prop)]
    exact Measure.map_id
  exact hF.comp hX

private theorem real_grid {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → Vec d} (hB : VectorBM B μ) (g : Schedule) :
    BrownianPath g (μ.map (fun w n => B (g.t n).toNNReal w)) := by
  let W := fun (w : Ω) n => B (g.t n).toNNReal w
  have hw : Measurable W := measurable_pi_lambda _ (fun n =>
    hB.2.1.comp (measurable_const.prodMk measurable_id))
  have : IsProbabilityMeasure μ := hB.1
  have hP : IsProbabilityMeasure (μ.map W) := Measure.isProbabilityMeasure_map hw.aemeasurable
  refine ⟨hP,?_⟩
  intro n
  let V := fun i => gaussianReal 0 (varAt g n i)
  let X := fun (j : Fin d) (i : Fin (n+1)) w => inc g n i (fun t => B t w j)
  have hm (j : Fin d) (i : Fin (n+1)) : Measurable (X j i) := by
    have hb (t : ℝ≥0) : Measurable (fun w => B t w j) :=
      (measurable_pi_apply j).comp (hB.2.1.comp (measurable_const.prodMk measurable_id))
    exact (inc_meas g n i).comp (measurable_pi_lambda _ hb)
  have hi : iIndepFun (fun j w i => X j i w) μ :=
    hB.2.2.2.comp (γ := fun _ => Fin (n+1) → ℝ) (fun _ z i => inc g n i z)
      (fun _ => measurable_pi_lambda _ (inc_meas g n))
  have hl := matrix_law V X hm hi
    (fun j => inc_indep (hB.2.2.1 j).toIsPreBrownianReal g n)
    (fun j => inc_law (hB.2.2.1 j).toIsPreBrownianReal g n)
  let L := fun i => Measure.pi (fun _ : Fin d => V i)
  have hparts : Measurable (fun (w : Trace d) i => parts n i w) := by
    apply measurable_pi_lambda
    intro i
    unfold parts
    split_ifs
    · exact measurable_pi_apply _
    · exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  have ha : HasLaw (fun (w : Trace d) i => parts n i w) (Measure.pi L) (μ.map W) := by
    refine ⟨hparts.aemeasurable,?_⟩
    rw [Measure.map_map hparts hw, ← hl.map_eq]
    apply congrArg (fun f => μ.map f)
    funext w i j
    simp only [Function.comp_apply, parts, X, W, inc]
    split_ifs <;> rfl
  have hlaw (i : Fin (n+1)) : HasLaw (parts n i) (L i) (μ.map W) :=
    (measurePreserving_eval L i).hasLaw.comp ha
  exact ⟨(iIndepFun_iff_hasLaw_pi_pi hlaw).mpr ha, fun i => (hlaw i).map_eq⟩

theorem solution (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (B : ℝ≥0 → Ω → Vec d),
      VectorBM B μ ∧ ∀ g : Schedule, BrownianPath g (μ.map (fun w n => B (g.t n).toNNReal w)) := by
  obtain ⟨Ω,inst,μ,hμ,W,hmeas,hcont,hbrown,hind⟩ := EthierKurtz.exists_isStandardBrownian d
  let B := fun t w (i : Fin d) => W t w i
  have hm : Measurable (Function.uncurry B) := by
    have hw := measurable_uncurry_of_continuous_of_measurable hcont hmeas
    apply measurable_pi_lambda
    intro i
    exact (PiLp.continuous_apply 2 _ i).measurable.comp hw
  have hb : VectorBM B μ := ⟨hμ,hm,hbrown,hind⟩
  exact ⟨Ω,inst,μ,B,hb,real_grid hb⟩
