-- Prove2me | solution 1 for ExPostPrivacy.whitehouse_theorem_D_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:40:07.239571+00:00
-- url     : https://prove2.me/submissions/ea62ecd7-fbb7-4bea-b755-6c1e3d2567d4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_8a.hex_b8.Thm_ExPostPrivacy_jump_scalar_increments
open MeasureTheory ProbabilityTheory ExPostPrivacy
open scoped ENNReal NNReal

private def markAt (k : ℕ) (z : Marks) : ℝ × ℝ :=
  if h : k < z.1 then z.2 ⟨k,h⟩ else 0

private theorem marks_meas {Y : Type} [MeasurableSpace Y] {f : Marks → Y}
    (h : ∀ n, Measurable (fun x : Fin n → ℝ × ℝ => f ⟨n,x⟩)) : Measurable f := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun n => h n hA

private theorem jumps_meas (η U : ℝ) :
    Measurable (fun p : ℝ≥0 × JumpSeed => jumps η U p.1 p.2) := by
  have hm (k : ℕ) : Measurable (markAt k) := by
    apply marks_meas
    intro n
    by_cases h : k < n
    · simpa [markAt,h] using measurable_pi_apply (⟨k,h⟩ : Fin n) (X := fun _ => ℝ × ℝ)
    · simp [markAt,h,measurable_const]
  have hn : Measurable (fun z : Marks => z.1) := marks_meas (fun _ => measurable_const)
  let f (n : ℕ) (p : ℝ≥0 × JumpSeed) := p.2.1 + ∑ i : Fin n,
    let r := jumpTime η U (markAt i.val p.2.2).1
    if r ≤ p.1 then r * (markAt i.val p.2.2).2 else 0
  have hf (n : ℕ) : Measurable (f n) := by
    apply Measurable.add measurable_snd.fst
    apply Finset.measurable_fun_sum
    intro i _
    have hz : Measurable (fun p : ℝ≥0 × JumpSeed => markAt i.val p.2.2) := (hm i.val).comp measurable_snd.snd
    have hr : Measurable (fun p : ℝ≥0 × JumpSeed => jumpTime η U (markAt i.val p.2.2).1) :=
      measurable_const.mul (hz.fst.mul measurable_const).exp
    exact Measurable.ite (measurableSet_le hr measurable_fst.coe_nnreal_real)
      (hr.mul hz.snd) measurable_const
  have h : Measurable (fun p : ℕ × (ℝ≥0 × JumpSeed) => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hh : Measurable (fun p : ℝ≥0 × JumpSeed => f p.2.2.1 p) :=
    h.comp ((hn.comp measurable_snd.snd).prodMk measurable_id)
  convert hh using 1
  funext p
  unfold jumps f
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [markAt,dif_pos i.isLt]

private theorem rows_indep {I J Ω : Type} [Fintype I] [Fintype J] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : I → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f μ) :
    iIndepFun (fun i (w : J → Ω) j => f i (w j)) (Measure.pi (fun _ : J => μ)) := by
  let P := Measure.pi (fun _ : J => μ)
  let X := fun (j : J) i (w : J → Ω) => f i (w j)
  have hX (j : J) (i : I) : Measurable (X j i) := (hf i).comp (measurable_pi_apply j)
  have htot : iIndepFun (fun j w i => X j i w) P :=
    iIndepFun_pi (μ := fun _ : J => μ) (X := fun _ z i => f i z)
      (fun _ => (measurable_pi_lambda _ hf).aemeasurable)
  have he (j : J) : P.map (fun w => w j) = μ :=
    (measurePreserving_eval (fun _ : J => μ) j).map_eq
  have hpart (j : J) : iIndepFun (X j) P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (hX j)]
    have eq (i : I) : P.map (X j i) = μ.map (f i) := by
      change P.map (f i ∘ (fun w => w j)) = _
      rw [← Measure.map_map (hf i) (measurable_pi_apply j), he]
    change P.map ((fun z i => f i z) ∘ (fun w => w j)) = _
    rw [← Measure.map_map (measurable_pi_lambda _ hf) (measurable_pi_apply j), he,
      hi.map_fun_eq_infinitePi_map hf]
    simp_rw [eq]
  have hflat : iIndepFun (fun (p : I × J) w => X p.2 p.1 w) P :=
    (iIndepFun_uncurry' (X := X) hX htot hpart).precomp (Equiv.prodComm I J).injective
  have hrow (i : I) : iIndepFun (fun j => X j i) P :=
    hflat.precomp (show Function.Injective (Prod.mk i : J → I × J) from
      fun _ _ e => congrArg Prod.snd e)
  have hprob (i : I) (j : J) : IsProbabilityMeasure (P.map (X j i)) :=
    Measure.isProbabilityMeasure_map (hX j i).aemeasurable
  change iIndepFun (fun i w j => X j i w) P
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i =>
    measurable_pi_lambda _ (fun j => hX j i))]
  change P.map ((MeasurableEquiv.curry I J ℝ) ∘ (fun w (p : I × J) => X p.2 p.1 w)) = _
  rw [← Measure.map_map (MeasurableEquiv.curry I J ℝ).measurable
    (measurable_pi_lambda _ fun p => hX p.2 p.1)]
  have hflatmap := iIndepFun.map_fun_eq_infinitePi_map (X := fun (p : I × J) w => X p.2 p.1 w) (P := P) (fun p => hX p.2 p.1) hflat
  refine (congrArg (fun ν => Measure.map (MeasurableEquiv.curry I J ℝ) ν) hflatmap).trans ?_
  refine (Measure.infinitePi_map_curry (fun i j => P.map (X j i))).trans ?_
  exact congrArg Measure.infinitePi (funext fun i =>
    ((hrow i).map_fun_eq_infinitePi_map (fun j => hX j i)).symm)


theorem solution (η U : ℝ) (hη : 0 < η) (hU : η ≤ U) :
    IsProbabilityMeasure (jumpLaw η U) ∧
    (∀ t : ℝ≥0, η ≤ t → (t : ℝ) ≤ U →
      (jumpLaw η U).map (jumps η U t) = PrivLearn.Generic.laplace t) ∧
    ∀ (d : ℕ) (g : Schedule), (∀ n, η ≤ g.t n ∧ g.t n ≤ U) →
      LaplacePath g ((jumpProduct d η U).map
        (fun w n => jumpVector η U (g.t n).toNNReal w)) := by

  obtain ⟨hμ,hgrid⟩ := jump_scalar_increments η U hη hU
  refine ⟨hμ,?_,?_⟩
  · intro t ht ht'
    let g : Schedule := ⟨fun _ => (t : ℝ),fun _ => hη.trans_le ht,antitone_const⟩
    have h := (hgrid g (fun _ => ⟨ht,ht'⟩) 0).2 0
    simpa [g] using h
  intro d g hg
  let W := fun (w : Fin d → JumpSeed) (i : ℕ) => jumpVector η U (g.t i).toNNReal w
  have hJ (i : ℕ) : Measurable (jumps η U (g.t i).toNNReal) :=
    (jumps_meas η U).comp (measurable_const.prodMk measurable_id)
  have hW : Measurable W :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      (hJ i).comp (measurable_pi_apply j)
  have : IsProbabilityMeasure (jumpProduct d η U) := by unfold jumpProduct; infer_instance
  have hwp : IsProbabilityMeasure ((jumpProduct d η U).map W) :=
    Measure.isProbabilityMeasure_map hW.aemeasurable
  refine ⟨hwp,?_⟩
  intro n
  let f := fun (i : Fin (n+1)) (z : JumpSeed) =>
      if i.val = n then jumps η U (g.t n).toNNReal z
      else jumps η U (g.t i.val).toNNReal z - jumps η U (g.t (i.val+1)).toNNReal z
  have hfm (i : Fin (n+1)) : Measurable (f i) := by
    unfold f
    split_ifs
    · exact hJ n
    · exact (hJ i.val).sub (hJ (i.val+1))
  have hparts (i : Fin (n+1)) : Measurable (parts (d := d) n i) := by
    unfold parts
    split_ifs
    · exact measurable_pi_apply n
    · exact (measurable_pi_apply i.val).sub (measurable_pi_apply (i.val+1))
  let P := jumpProduct d η U
  have he (i : Fin (n+1)) : (parts n i) ∘ W =
      (fun w (j : Fin d) => f i (w j)) := by
    funext w j
    by_cases h : i.val = n <;> simp [Function.comp,parts,W,f,jumpVector,h]
  have hlaw (i : Fin (n+1)) :
      (P.map W).map (parts n i) = P.map (fun w (j : Fin d) => f i (w j)) := by
    rw [Measure.map_map (hparts i) hW, he]
  constructor
  · have hvec := rows_indep (J := Fin d) _ f hfm (hgrid g hg n).1
    have hm (i : Fin (n+1)) : Measurable (fun w : Fin d → JumpSeed =>
        fun j => f i (w j)) :=
      measurable_pi_lambda _ fun j => (hfm i).comp (measurable_pi_apply j)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hparts,
      Measure.map_map (measurable_pi_lambda _ hparts) hW]
    have hh : (fun w i => parts n i w) ∘ W =
        (fun w i (j : Fin d) => f i (w j)) := funext fun w =>
      funext fun i => congrFun (he i) w
    rw [hh]
    refine (hvec.map_fun_eq_infinitePi_map hm).trans ?_
    exact (congrArg Measure.infinitePi (funext hlaw)).symm
  · intro i
    rw [hlaw i]
    refine (Measure.pi_map_pi (μ := fun _ : Fin d => jumpLaw η U)
      (f := fun _ => f i) (fun _ => (hfm i).aemeasurable)).trans ?_
    exact congrArg Measure.pi (funext fun _ => (hgrid g hg n).2 i)
