-- Prove2me | solution 1 for ActiveSaddleSGD.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:13:36.380427+00:00
-- url     : https://prove2.me/submissions/a961331c-2611-40e6-96f2-38f3c7eb0a3e

import Mathlib
import Definitions.hex_00.hex_cd.Def_ActiveSaddleSGD_CenterStable

set_option autoImplicit false

open Topology Matrix Asymptotics Filter

namespace ActiveSaddleSGD

/-- `matCLM A x = A *ᵥ x` on Euclidean space (componentwise). -/
lemma matCLM_apply' {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matCLM A x = A *ᵥ x := by
  ext i
  simp only [matCLM, PiLp.ext_iff]
  rfl

lemma matCLM_add_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matCLM (A + B) x = matCLM A x + matCLM B x := by simp [matCLM]

lemma matCLM_neg_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matCLM (-A) x = - matCLM A x := by simp [matCLM]

lemma matCLM_sub_apply {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matCLM (A - B) x = matCLM A x - matCLM B x := by simp [matCLM, sub_eq_add_neg]

/-- The Euclidean norm is bounded by the `l1` norm of the coordinates. -/
lemma norm_le_sum_abs {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ∑ i, |x.ofLp i| := by
  rw [EuclideanSpace.norm_eq]
  have h : √(∑ i, ‖x.ofLp i‖ ^ 2) ≤ ∑ i, |x.ofLp i| := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hh : ∀ i ∈ Finset.univ, ‖x.ofLp i‖ ^ 2 ≤ (∑ j, |x.ofLp j|) * |x.ofLp i| := by
      intro i _
      have hi : |x.ofLp i| ≤ ∑ j, |x.ofLp j| :=
        Finset.single_le_sum (f := fun j => |x.ofLp j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      have e : ‖x.ofLp i‖ ^ 2 = |x.ofLp i| * |x.ofLp i| := by
        simp [Real.norm_eq_abs, sq_abs, pow_two]
      calc ‖x.ofLp i‖ ^ 2 = |x.ofLp i| * |x.ofLp i| := e
        _ ≤ (∑ j, |x.ofLp j|) * |x.ofLp i| := mul_le_mul_of_nonneg_right hi (abs_nonneg _)
    calc ∑ i, ‖x.ofLp i‖ ^ 2 ≤ ∑ i, (∑ j, |x.ofLp j|) * |x.ofLp i| := Finset.sum_le_sum hh
      _ = (∑ j, |x.ofLp j|) * (∑ i, |x.ofLp i|) := by rw [Finset.mul_sum]
      _ = (∑ i, |x.ofLp i|) ^ 2 := by ring
  exact h

/-- Each coordinate is bounded by the Euclidean norm. -/
lemma abs_coord_le_norm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |x.ofLp i| ≤ ‖x‖ := by
  have h : ‖x.ofLp i‖ ≤ ‖x‖ := by
    rw [EuclideanSpace.norm_eq]
    have h1 : ‖x.ofLp i‖ ^ 2 ≤ ∑ j, ‖x.ofLp j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖x.ofLp j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.le_sqrt (norm_nonneg _)]
    · exact h1
    · exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  rwa [Real.norm_eq_abs] at h

/-- Expand a vector in the standard basis of `EuclideanSpace ℝ (Fin m)`. -/
lemma euclid_eq_sum_single {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    x = ∑ j, (x.ofLp j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  show x.ofLp i = (∑ j, (x.ofLp j) • EuclideanSpace.single j (1 : ℝ)).ofLp i
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [PiLp.smul_apply]
  · intro j _ hji
    simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    rw [if_neg (show ¬ (i = j) from fun heq => hji heq.symm)]
    ring
  · simp

/-- The defect as a function of the second component, at fixed first component. -/
noncomputable def defectInSnd {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (w1 : EuclideanSpace ℝ (Fin dp)) :
    EuclideanSpace ℝ (Fin dm) → EuclideanSpace ℝ (Fin dm) :=
  fun v => graphDefect Jp Jm R G (w1, v)

/-- The derivative of the defect in its second argument: a continuous linear map
obtained by differentiating `v ↦ graphDefect ... (w.1, v)`.  When `R` is smooth
near the point `(w.1, G w.1)` this is defined by the chain rule and equals the
matrix of the defect's `w.2`-Jacobian; we take `fderiv` directly (junk `0` off
the smooth locus, unused there). -/
noncomputable def defectDeriv {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :
    EuclideanSpace ℝ (Fin dm) →L[ℝ] EuclideanSpace ℝ (Fin dm) :=
  fderiv ℝ (defectInSnd Jp Jm R G w.1) 0

/-- The `Δ w` of Lemma 7 as a matrix: the matrix of `defectDeriv w + matCLM Jm`,
read off entrywise.  Then `-Jm + Δ w` has `matCLM` equal to `defectDeriv w`,
and the defect identity follows from the mean-value bound applied to
`v ↦ defectInSnd ... v - defectDeriv ... v` together with vanishing of the
defect at `v = 0` near `0`. -/
noncomputable def deltaMat {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :
    Matrix (Fin dm) (Fin dm) ℝ :=
  fun i j =>
    ((defectDeriv Jp Jm R G w + matCLM Jm) (EuclideanSpace.single j (1 : ℝ))).ofLp i

/-- `matCLM (deltaMat ...) = defectDeriv + matCLM Jm`, by entrywise matrix algebra. -/
lemma matCLM_deltaMat {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :
    matCLM (deltaMat Jp Jm R G w) = defectDeriv Jp Jm R G w + matCLM Jm := by
  ext x i
  rw [matCLM_apply']
  simp only [Matrix.mulVec, dotProduct, deltaMat]
  have hx : x = ∑ j, (x.ofLp j) • EuclideanSpace.single j (1 : ℝ) := euclid_eq_sum_single x
  have hRHS : ((defectDeriv Jp Jm R G w + matCLM Jm) x).ofLp i =
      ∑ j, x.ofLp j * ((defectDeriv Jp Jm R G w + matCLM Jm) (EuclideanSpace.single j (1:ℝ))).ofLp i := by
    conv_lhs => rw [hx]
    rw [map_sum, WithLp.ofLp_sum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, _root_.add_apply, PiLp.add_apply]
  rw [hRHS]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `-Jm + Δ w` acts as `defectDeriv w`. -/
lemma matCLM_negJm_add_deltaMat {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) (x : EuclideanSpace ℝ (Fin dm)) :
    matCLM (-Jm + deltaMat Jp Jm R G w) x = defectDeriv Jp Jm R G w x := by
  have h := matCLM_deltaMat Jp Jm R G w
  rw [show matCLM (-Jm + deltaMat Jp Jm R G w) = matCLM (deltaMat Jp Jm R G w) - matCLM Jm from by
    ext y
    simp only [matCLM_add_apply, matCLM_neg_apply, ContinuousLinearMap.sub_apply]
    abel ]
  rw [h]
  simp

/-- The defect at `v = 0` vanishes when the first component lies in `𝒰`: this is
exactly the invariance of the graph, in the form that the field is tangent to the
graph.  Follows from `IsCenterStableGraph.invariant` applied to a solution through
`(w.1, G w.1)` and differentiation at `t = 0`. -/
lemma graphDefect_snd_zero {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (𝒰 : Set (EuclideanSpace ℝ (Fin dp)))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (hG : IsCenterStableGraph Jp Jm R 𝒰 G)
    (w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) (hw : w.1 ∈ 𝒰)
    (hRcd : ContDiffAt ℝ 1 R (w.1, G w.1)) :
    graphDefect Jp Jm R G (w.1, 0) = 0 := by
  set F : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) :=
    fun y => -blockField Jp Jm R y with hFdef
  have hFcd : ContDiffAt ℝ 1 F (w.1, G w.1) := by
    have hf : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => y.1) (w.1, G w.1) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
    have hs : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => y.2) (w.1, G w.1) :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
    have h1 : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) =>
        (matCLM Jp y.1, matCLM Jm y.2)) (w.1, G w.1) := by
      apply ContDiffAt.prodMk
      · exact (matCLM Jp).contDiff.contDiffAt.comp _ hf
      · exact (matCLM Jm).contDiff.contDiffAt.comp _ hs
    have h2 : ContDiffAt ℝ 1 (fun y => (matCLM Jp y.1, matCLM Jm y.2) - R y) (w.1, G w.1) :=
      h1.sub hRcd
    have h3 := h2.neg
    rw [hFdef]
    exact h3
  obtain ⟨y, hy0, a, ha, hyderiv⟩ :=
    hFcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (x₀ := (w.1, G w.1)) 0
  obtain ⟨t₀, ht₀, hstay⟩ := hG.invariant y a ha (fun t ht => by
    have h := hyderiv t (by simpa using ht)
    simpa [hFdef] using h) ⟨by rw [hy0]; exact hw, by rw [hy0]⟩
  have hdiffG : DifferentiableAt ℝ G w.1 := by
    have h := hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hw)
    exact h.differentiableAt (by norm_num)
  have h0mem : (0 : ℝ) ∈ Set.Ioo (0 - a) (0 + a) := by simp only [zero_sub, zero_add, Set.mem_Ioo]; constructor <;> linarith [ha]
  have hy0deriv := hyderiv 0 h0mem
  have hy1 : HasDerivAt (fun t => (y t).1) (F (y 0)).1 0 := by
    have h := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) hy0deriv rfl
    exact h
  have hy2 : HasDerivAt (fun t => (y t).2) (F (y 0)).2 0 := by
    have h := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0:ℝ)) hy0deriv rfl
    exact h
  have hcomp : HasDerivAt (fun t => G (y t).1) (fderiv ℝ G ((y 0).1) (F (y 0)).1) 0 := by
    have hG' := hdiffG.hasFDerivAt
    have hy0eq : (y 0).1 = w.1 := by rw [hy0]
    rw [← hy0eq] at hG'
    exact hG'.comp_hasDerivAt_of_eq (x := (0:ℝ)) hy1 rfl
  have heq : (fun t => (y t).2) =ᶠ[𝓝 0] (fun t => G (y t).1) := by
    have hmem : Set.Ioo (-t₀) t₀ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith [ht₀]) ht₀
    filter_upwards [hmem] with t ht
    exact (hstay t ht).2
  have hy2' : HasDerivAt (fun t => G (y t).1) (F (y 0)).2 0 := hy2.congr_of_eventuallyEq heq.symm
  have huniq := hcomp.unique hy2'
  -- huniq : fderiv ℝ G ((y 0).1) (F (y 0)).1 = (F (y 0)).2
  have hy0' : y 0 = (w.1, G w.1) := hy0
  rw [hy0'] at huniq
  simp only [hFdef] at huniq
  show graphDefect Jp Jm R G (w.1, 0) = 0
  unfold graphDefect
  simp only [zero_add, Prod.mk.injEq, neg_add_rev]
  -- goal: -(blockField ..).2 + fderiv G .. (blockField ..).1 = 0
  have hB1 : (blockField Jp Jm R (w.1, G w.1)).1 = (matCLM Jp w.1 - (R (w.1, G w.1)).1) := rfl
  have hB2 : (blockField Jp Jm R (w.1, G w.1)).2 = (matCLM Jm (G w.1) - (R (w.1, G w.1)).2) := rfl
  rw [hB1, hB2]
  -- huniq in terms of -blockField:
  simp only [Prod.fst_neg, Prod.snd_neg] at huniq
  rw [hB1, hB2] at huniq
  -- huniq : fderiv G w.1 (-(matCLM Jp w.1 - (R ..).1)) = -(matCLM Jm (G w.1) - (R ..).2)
  have e1 : fderiv ℝ G w.1 (matCLM Jp w.1 - (R (w.1, G w.1)).1) =
      matCLM Jm (G w.1) - (R (w.1, G w.1)).2 := by
    have := congrArg Neg.neg huniq
    simp only [map_neg, neg_neg] at this
    exact this
  rw [e1]
  simp


/-- Block-diagonal linear map `y ↦ (J⁺y⁺, J⁻y⁻)` as a single CLM (explicit, for field notation). -/
noncomputable def blockLinCLM {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ) :
    (EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) →L[ℝ]
      (EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :=
  ContinuousLinearMap.prod
    ((matCLM Jp).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))))
    ((matCLM Jm).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))))

lemma blockLinCLM_apply {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :
    blockLinCLM Jp Jm y = (matCLM Jp y.1, matCLM Jm y.2) := rfl

/-- The linear functional (`-D̃⁻ + J_G D̃⁺`) as a CLM at first component `a`. -/
noncomputable def psiCLM {dp dm : ℕ} (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (a : EuclideanSpace ℝ (Fin dp)) :
    (EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) →L[ℝ] EuclideanSpace ℝ (Fin dm) :=
  ((fderiv ℝ G a).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))))
    - (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm)))

/-- Second-variable derivative of the defect, as an explicit CLM composition
(with `ContinuousLinearMap.inr` named explicitly, per Probe35). -/
noncomputable def sndDerivCLM {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (z : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :
    EuclideanSpace ℝ (Fin dm) →L[ℝ] EuclideanSpace ℝ (Fin dm) :=
  (psiCLM G z.1).comp ((blockLinCLM Jp Jm - fderiv ℝ R (z.1, z.2 + G z.1)).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))))

lemma sndDerivCLM_hasFDeriv_slice {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (a : EuclideanSpace ℝ (Fin dp)) (v : EuclideanSpace ℝ (Fin dm))
    (hR : DifferentiableAt ℝ R (a, v + G a)) :
    HasFDerivAt (fun s => graphDefect Jp Jm R G (a, s)) (sndDerivCLM Jp Jm R G (a, v)) v := by
  have hσ : HasFDerivAt (fun s : EuclideanSpace ℝ (Fin dm) => (a, s + G a))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))) v := by
    have heq : (fun s : EuclideanSpace ℝ (Fin dm) => (a, s + G a)) =
        fun s => (a, G a) + (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))) s := by
      funext s
      simp [ContinuousLinearMap.inr_apply, Prod.add_def, add_comm]
    rw [heq]
    exact HasFDerivAt.const_add (a, G a) (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).hasFDerivAt
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => (matCLM Jp y.1, matCLM Jm y.2))
      (blockLinCLM Jp Jm) (a, v + G a) := (blockLinCLM Jp Jm).hasFDerivAt
  have hB : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => blockField Jp Jm R y)
      (blockLinCLM Jp Jm - fderiv ℝ R (a, v + G a)) (a, v + G a) := hlin.sub hR.hasFDerivAt
  have hcomp := hB.comp v hσ
  have hΨ := (psiCLM G a).hasFDerivAt.comp v hcomp
  have hfun : (fun s => graphDefect Jp Jm R G (a, s)) =
      (fun s => (psiCLM G a) (blockField Jp Jm R (a, s + G a))) := by
    funext s
    simp only [graphDefect, psiCLM]
    simp [sub_eq_add_neg, add_comm]
  rw [hfun]
  exact hΨ

lemma sndDerivCLM_contDiffAt {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (z : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (hG2 : ContDiffAt ℝ 2 G z.1)
    (hR3 : ContDiffAt ℝ 3 R (z.1, z.2 + G z.1)) :
    ContDiffAt ℝ 1 (sndDerivCLM Jp Jm R G) z := by
  have hfst : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => y.1) z :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
  have hsnd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => y.2) z :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
  have hGw1 : ContDiffAt ℝ 1 (fun y => G y.1) z :=
    (hG2.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp z hfst
  have hshift : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => (y.1, y.2 + G y.1)) z :=
    hfst.prodMk (hsnd.add hGw1)
  have hfdG : ContDiffAt ℝ 1 (fun y => fderiv ℝ G y.1) z :=
    (hG2.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).comp z hfst
  have hpsi : ContDiffAt ℝ 1 (fun y => psiCLM G y.1) z := by
    have h1 : ContDiffAt ℝ 1 (fun y => (fderiv ℝ G y.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm)))) z :=
      hfdG.clm_comp contDiffAt_const
    have h2 : ContDiffAt ℝ 1 (fun y => (fderiv ℝ G y.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))) - ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))) z := h1.sub (contDiffAt_const (c := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))))
    exact h2
  have hfdR : ContDiffAt ℝ 1 (fun y => fderiv ℝ R (y.1, y.2 + G y.1)) z :=
    ((hR3.fderiv_right (by norm_num : (2:WithTop ℕ∞) + 1 ≤ 3)).of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp z hshift
  have hinner : ContDiffAt ℝ 1 (fun y => (blockLinCLM Jp Jm - fderiv ℝ R (y.1, y.2 + G y.1)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm)))) z :=
    ((contDiffAt_const (c := blockLinCLM Jp Jm)).sub hfdR).clm_comp (contDiffAt_const (c := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))))
  have hcomp := hpsi.clm_comp hinner
  exact hcomp

/-- Matrix of a CLM on Euclidean space, read off entrywise. -/
noncomputable def matOfCLM {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (L (EuclideanSpace.single j (1 : ℝ))).ofLp i

lemma matCLM_matOfCLM {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    matCLM (matOfCLM L) = L := by
  ext x i
  rw [matCLM_apply']
  simp only [Matrix.mulVec, dotProduct, matOfCLM]
  have hx : x = ∑ j, (x.ofLp j) • EuclideanSpace.single j (1 : ℝ) := euclid_eq_sum_single x
  conv_rhs => rw [hx]
  rw [map_sum, WithLp.ofLp_sum]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- Integral average of the second-variable derivative along the segment `s • w`. -/
noncomputable def avgDerivCLM {dp dm : ℕ}
    (Jp : Matrix (Fin dp) (Fin dp) ℝ) (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) :
    EuclideanSpace ℝ (Fin dm) →L[ℝ] EuclideanSpace ℝ (Fin dm) :=
  ∫ s in (0:ℝ)..1, sndDerivCLM Jp Jm R G (w.1, s • w.2)

set_option maxHeartbeats 800000 in
/-- **Lemma 7** (Bianchi–Hachem–Schechtman, arXiv:2108.02072v4, p.26):
the graph defect factors as `(-J⁻ + Δ w) w⁻` with `Δ(w) = O(‖w‖)` near `0`. -/
theorem lemma_7 {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ)
    (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (hsys : IsBlockSystem Jp Jm R) (𝒰 : Set (EuclideanSpace ℝ (Fin dp)))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (hG : IsCenterStableGraph Jp Jm R 𝒰 G) :
    ∃ (Δ : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
        Matrix (Fin dm) (Fin dm) ℝ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm), ‖w‖ < δ →
        ‖matCLM (Δ w)‖ ≤ C * ‖w‖ ∧
          graphDefect Jp Jm R G w = matCLM (-Jm + Δ w) w.2 := by
  obtain ⟨V_R, hV_R_nhd, hV_R_cd⟩ := hsys.contDiffOn
  obtain ⟨rV, hrV, hVball⟩ := Metric.mem_nhds_iff.mp hV_R_nhd
  obtain ⟨rU, hrU, hUball⟩ := Metric.mem_nhds_iff.mp (hG.isOpen.mem_nhds hG.zero_mem)
  -- Continuity of `G` at `0` with `G 0 = 0`: shrink so `‖G a‖` is small.
  have hGcont0 : ContinuousAt G 0 :=
    hG.contDiffOn.continuousOn.continuousAt (hG.isOpen.mem_nhds hG.zero_mem)
  have hGsmall : ∃ ρG > 0, ∀ a : EuclideanSpace ℝ (Fin dp), ‖a‖ < ρG → ‖G a‖ < rV / 4 := by
    have h : Tendsto (fun a => ‖G a‖) (𝓝 0) (𝓝 0) := by
      have ht := tendsto_norm.comp hGcont0
      rwa [hG.map_zero, norm_zero] at ht
    obtain ⟨ρG, hρG, hsub⟩ := Metric.mem_nhds_iff.mp (h.eventually (gt_mem_nhds (by positivity : (0:ℝ) < rV / 4)))
    exact ⟨ρG, hρG, fun a ha => hsub (by rw [Metric.mem_ball, dist_zero_right]; exact ha)⟩
  obtain ⟨ρG, hρGpos, hGsmall⟩ := hGsmall
  set ρ : ℝ := min (min rV rU / 4) ρG with hρdef
  have hρ : 0 < ρ := lt_min (by positivity) hρGpos
  have hρV : ρ ≤ rV / 4 := by
    have h1 : ρ ≤ min rV rU / 4 := min_le_left _ _
    have h2 : min rV rU ≤ rV := min_le_left _ _
    linarith
  have hρU : ρ ≤ rU := by
    have h1 : ρ ≤ min rV rU / 4 := min_le_left _ _
    have h2 : min rV rU ≤ rU := min_le_right _ _
    linarith [hrU]
  -- The defect map is C^1 at each point of the ball of radius ρ.
  have hPhi : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ,
      ContDiffAt ℝ 1 (fun w' => graphDefect Jp Jm R G w') w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw1 : ‖w.1‖ < ρ := lt_of_le_of_lt (by rw [Prod.norm_def]; exact le_max_left _ _) hw
    have hw2 : ‖w.2‖ < ρ := lt_of_le_of_lt (by rw [Prod.norm_def]; exact le_max_right _ _) hw
    have hw1U : w.1 ∈ 𝒰 := hUball (by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hw1 hρU)
    have hGw1norm : ‖G w.1‖ < rV / 4 :=
      hGsmall w.1 (lt_of_lt_of_le hw1 (min_le_right _ _))
    have hpoint_mem : (w.1, w.2 + G w.1) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) rV := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have h1 : ‖w.2 + G w.1‖ ≤ ‖w.2‖ + ‖G w.1‖ := norm_add_le _ _
      have h2 : ‖w.1‖ < rV / 4 := lt_of_lt_of_le hw1 hρV
      have h3 : ‖w.2‖ < rV / 4 := lt_of_lt_of_le hw2 hρV
      have hmax : max ‖w.1‖ ‖w.2 + G w.1‖ < rV := by
        rw [max_lt_iff]
        constructor
        · linarith [hrV]
        · linarith [h1, hGw1norm, hrV]
      exact hmax
    have hRcd : ContDiffAt ℝ 1 R (w.1, w.2 + G w.1) := by
      have hmemV : (w.1, w.2 + G w.1) ∈ V_R := hVball hpoint_mem
      have hnhd : V_R ∈ 𝓝 ((w.1, w.2 + G w.1)) := by
        have hball2 : Metric.ball (w.1, w.2 + G w.1) (rV / 2) ⊆ V_R := by
          intro z hz
          apply hVball
          rw [Metric.mem_ball] at hz ⊢
          have h1 : dist z 0 ≤ dist z (w.1, w.2 + G w.1) + dist (w.1, w.2 + G w.1) 0 := dist_triangle _ _ _
          have hp0 : dist (w.1, w.2 + G w.1) (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) < rV / 2 := by
            rw [dist_zero_right, Prod.norm_def]
            have hpm : max ‖w.1‖ ‖w.2 + G w.1‖ < rV := by
              have := hpoint_mem
              rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at this
              exact this
            have hh1 : ‖w.2 + G w.1‖ ≤ ‖w.2‖ + ‖G w.1‖ := norm_add_le _ _
            have hh2 : ‖w.1‖ < rV / 4 := lt_of_lt_of_le hw1 hρV
            have hh3 : ‖w.2‖ < rV / 4 := lt_of_lt_of_le hw2 hρV
            rw [max_lt_iff]
            refine ⟨by linarith [hrV], ?_⟩
            linarith [hh1, hGw1norm, hrV, lt_of_le_of_lt (le_max_right _ _) hpm]
          linarith [hz, hp0, hrV]
        have hpos : (0:ℝ) < rV / 2 := by positivity
        exact mem_nhds_iff.mpr ⟨Metric.ball (w.1, w.2 + G w.1) (rV / 2), hball2, Metric.isOpen_ball, Metric.mem_ball_self hpos⟩
      exact (hV_R_cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 3)).contDiffAt hnhd
    have hGcd : ContDiffAt ℝ 2 G w.1 :=
      hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hw1U)
    have hfst : ContDiffAt ℝ 1 (fun w' : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => w'.1) w :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
    have hsnd : ContDiffAt ℝ 1 (fun w' : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => w'.2) w :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
    have hGw1 : ContDiffAt ℝ 1 (fun w' => G w'.1) w :=
      (hGcd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp w hfst
    have hshift : ContDiffAt ℝ 1 (fun w' : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => (w'.1, w'.2 + G w'.1)) w :=
      hfst.prodMk (hsnd.add hGw1)
    have hlin : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) =>
        (matCLM Jp y.1, matCLM Jm y.2)) (w.1, w.2 + G w.1) := by
      have hf : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => y.1) (w.1, w.2 + G w.1) :=
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
      have hs : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) => y.2) (w.1, w.2 + G w.1) :=
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin dp)) (EuclideanSpace ℝ (Fin dm))).contDiff.contDiffAt
      exact ((matCLM Jp).contDiff.contDiffAt.comp _ hf).prodMk ((matCLM Jm).contDiff.contDiffAt.comp _ hs)
    have hblock : ContDiffAt ℝ 1 (fun w' => blockField Jp Jm R (w'.1, w'.2 + G w'.1)) w := by
      have hsub : ContDiffAt ℝ 1 (fun y => (matCLM Jp y.1, matCLM Jm y.2) - R y) (w.1, w.2 + G w.1) :=
        hlin.sub hRcd
      exact hsub.comp w hshift
    have hfdG : ContDiffAt ℝ 1 (fun w' => fderiv ℝ G w'.1) w :=
      (hGcd.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).comp w hfst
    have hterm2 : ContDiffAt ℝ 1 (fun w' => fderiv ℝ G w'.1 (blockField Jp Jm R (w'.1, w'.2 + G w'.1)).1) w :=
      hfdG.clm_apply hblock.fst
    have hterm1 : ContDiffAt ℝ 1 (fun w' => -(blockField Jp Jm R (w'.1, w'.2 + G w'.1)).2) w :=
      hblock.snd.neg
    exact hterm1.add hterm2
  -- Bound on `fderiv Φ` near `0`, hence on `defectDeriv`.
  have hPhi0 : ContDiffAt ℝ 1 (fun w' => graphDefect Jp Jm R G w') 0 :=
    hPhi 0 (by rw [Metric.mem_ball, dist_self]; exact hρ)
  obtain ⟨C0, hC0pos, hC0ev⟩ : ∃ C : ℝ, 0 < C ∧
      ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)),
        ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') w‖ ≤ C := by
    have hcont : ContinuousAt (fderiv ℝ (fun w' => graphDefect Jp Jm R G w')) 0 :=
      hPhi0.continuousAt_fderiv (by norm_num)
    have ht : Tendsto (fun w => ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') w‖) (𝓝 0)
        (𝓝 ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') 0‖) :=
      tendsto_norm.comp hcont
    have hev : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)),
        ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') w‖ <
          ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') 0‖ + 1 :=
      ht.eventually (gt_mem_nhds (show ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') 0‖ <
        ‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') 0‖ + 1 by linarith))
    exact ⟨‖fderiv ℝ (fun w' => graphDefect Jp Jm R G w') 0‖ + 1, by positivity,
      hev.mono fun w hw => le_of_lt hw⟩
  obtain ⟨δ₁, hδ₁pos, hδ₁ball⟩ := Metric.mem_nhds_iff.mp hC0ev
  -- C¹ regularity of the explicit second-variable derivative `Q`.
  have hQcd : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ,
      ContDiffAt ℝ 1 (sndDerivCLM Jp Jm R G) z := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz1 : ‖z.1‖ < ρ := lt_of_le_of_lt (by rw [Prod.norm_def]; exact le_max_left _ _) hz
    have hz2 : ‖z.2‖ < ρ := lt_of_le_of_lt (by rw [Prod.norm_def]; exact le_max_right _ _) hz
    have hz1U : z.1 ∈ 𝒰 := hUball (by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hz1 hρU)
    have hGz : ‖G z.1‖ < rV / 4 :=
      hGsmall z.1 (lt_of_lt_of_le hz1 (min_le_right _ _))
    have hpoint_mem : (z.1, z.2 + G z.1) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) rV := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have h1 : ‖z.2 + G z.1‖ ≤ ‖z.2‖ + ‖G z.1‖ := norm_add_le _ _
      have h2 : ‖z.1‖ < rV / 4 := lt_of_lt_of_le hz1 hρV
      have h3 : ‖z.2‖ < rV / 4 := lt_of_lt_of_le hz2 hρV
      rw [max_lt_iff]
      constructor
      · linarith [hrV]
      · linarith [h1, hGz, hrV]
    have hRcd3 : ContDiffAt ℝ 3 R (z.1, z.2 + G z.1) := by
      have hmemV : (z.1, z.2 + G z.1) ∈ V_R := hVball hpoint_mem
      have hnhd : V_R ∈ 𝓝 ((z.1, z.2 + G z.1)) := by
        have hball2 : Metric.ball (z.1, z.2 + G z.1) (rV / 2) ⊆ V_R := by
          intro zz hzz
          apply hVball
          rw [Metric.mem_ball] at hzz ⊢
          have h1 : dist zz 0 ≤ dist zz (z.1, z.2 + G z.1) + dist (z.1, z.2 + G z.1) 0 := dist_triangle _ _ _
          have hp0 : dist (z.1, z.2 + G z.1) (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) < rV / 2 := by
            rw [dist_zero_right, Prod.norm_def]
            have hpm : max ‖z.1‖ ‖z.2 + G z.1‖ < rV := by
              have hh := hpoint_mem
              rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hh
              exact hh
            have hh1 : ‖z.2 + G z.1‖ ≤ ‖z.2‖ + ‖G z.1‖ := norm_add_le _ _
            have hh2 : ‖z.1‖ < rV / 4 := lt_of_lt_of_le hz1 hρV
            have hh3 : ‖z.2‖ < rV / 4 := lt_of_lt_of_le hz2 hρV
            rw [max_lt_iff]
            refine ⟨by linarith [hrV], ?_⟩
            linarith [hh1, hGz, hrV, lt_of_le_of_lt (le_max_right _ _) hpm]
          linarith [hzz, hp0, hrV]
        have hpos : (0:ℝ) < rV / 2 := by positivity
        exact mem_nhds_iff.mpr ⟨Metric.ball (z.1, z.2 + G z.1) (rV / 2), hball2, Metric.isOpen_ball, Metric.mem_ball_self hpos⟩
      exact hV_R_cd.contDiffAt hnhd
    have hGcd2 : ContDiffAt ℝ 2 G z.1 :=
      hG.contDiffOn.contDiffAt (hG.isOpen.mem_nhds hz1U)
    exact sndDerivCLM_contDiffAt Jp Jm R G z hGcd2 hRcd3
  have hQcont0 : ContinuousAt (sndDerivCLM Jp Jm R G) 0 :=
    (hQcd 0 (by rw [Metric.mem_ball, dist_self]; exact hρ)).continuousAt
  obtain ⟨K1, hK1, hK1ev⟩ : ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)),
        ‖sndDerivCLM Jp Jm R G z‖ ≤ K := by
    have ht : Tendsto (fun z => ‖sndDerivCLM Jp Jm R G z‖) (𝓝 0) (𝓝 ‖sndDerivCLM Jp Jm R G 0‖) :=
      tendsto_norm.comp hQcont0.tendsto
    have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)),
        ‖sndDerivCLM Jp Jm R G z‖ < ‖sndDerivCLM Jp Jm R G 0‖ + 1 :=
      ht.eventually (gt_mem_nhds (show ‖sndDerivCLM Jp Jm R G 0‖ < ‖sndDerivCLM Jp Jm R G 0‖ + 1 by linarith))
    exact ⟨‖sndDerivCLM Jp Jm R G 0‖ + 1, by positivity, hev.mono fun z hz => le_of_lt hz⟩
  obtain ⟨δ₂, hδ₂pos, hδ₂ball⟩ := Metric.mem_nhds_iff.mp hK1ev
  obtain ⟨L1, hL1, hL1ev⟩ : ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)),
        ‖fderiv ℝ (sndDerivCLM Jp Jm R G) z‖ ≤ L := by
    have hcont : ContinuousAt (fderiv ℝ (sndDerivCLM Jp Jm R G)) 0 :=
      (hQcd 0 (by rw [Metric.mem_ball, dist_self]; exact hρ)).continuousAt_fderiv (by norm_num)
    have ht : Tendsto (fun z => ‖fderiv ℝ (sndDerivCLM Jp Jm R G) z‖) (𝓝 0)
        (𝓝 ‖fderiv ℝ (sndDerivCLM Jp Jm R G) 0‖) := by
      have h2 := tendsto_norm.comp hcont.tendsto (f := (fderiv ℝ (sndDerivCLM Jp Jm R G)))
      exact h2
    have hev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)),
        ‖fderiv ℝ (sndDerivCLM Jp Jm R G) z‖ < ‖fderiv ℝ (sndDerivCLM Jp Jm R G) 0‖ + 1 :=
      ht.eventually (gt_mem_nhds (show ‖fderiv ℝ (sndDerivCLM Jp Jm R G) 0‖ < ‖fderiv ℝ (sndDerivCLM Jp Jm R G) 0‖ + 1 by linarith))
    exact ⟨‖fderiv ℝ (sndDerivCLM Jp Jm R G) 0‖ + 1, by positivity, hev.mono fun z hz => le_of_lt hz⟩
  obtain ⟨δ₃, hδ₃pos, hδ₃ball⟩ := Metric.mem_nhds_iff.mp hL1ev
  -- Forget the old δ₁-based bound (unused now); shrink δ to also lie in δ₂, δ₃ balls.
  -- (hC0ev/δ₁ remain as harmless context.)
  -- Choose δ small enough for all closeness requirements.
  set δ : ℝ := min ρ δ₁ / 2 with hδdef
  have hδpos : 0 < δ := by positivity
  have hmin1 : min ρ δ₁ ≤ ρ := min_le_left _ _
  have hmin2 : min ρ δ₁ ≤ δ₁ := min_le_right _ _
  have hδρ : δ ≤ ρ := by rw [hδdef]; linarith [hmin1, hρ]
  have hδ₁le : δ ≤ δ₁ := by rw [hδdef]; linarith [hmin2, hδ₁pos]
  have hδ_lt_ρ : δ < ρ := by rw [hδdef]; have := hmin1; linarith [hρ]
  have hδ_lt_δ₁ : δ < δ₁ := by rw [hδdef]; have := hmin2; linarith [hδ₁pos]
  -- Shrink δ to lie in the δ₂ (‖Q‖ bound) and δ₃ (‖D Q‖ bound) neighbourhoods too.
  -- We repackage: use δF := min δ (min δ₂ δ₃) / 2 as the final radius, and
  -- `s = δF` so all points on segments from 0 within the ball stay inside.
  set δF : ℝ := min δ (min δ₂ δ₃) / 2 with hδFdef
  have hδFpos : 0 < δF := by positivity
  have hδF_le_δ : δF ≤ δ := by
    rw [hδFdef]
    have h1 : min δ (min δ₂ δ₃) ≤ δ := min_le_left _ _
    linarith [hδpos]
  have hδF_lt_δ : δF < δ := by
    rw [hδFdef]
    have h1 : min δ (min δ₂ δ₃) ≤ δ := min_le_left _ _
    linarith [hδpos]
  have hδFmin2 : min δ (min δ₂ δ₃) ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδFmin3 : min δ (min δ₂ δ₃) ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hδF_le_δ₂ : δF ≤ δ₂ := by rw [hδFdef]; linarith [hδFmin2, hδ₂pos]
  have hδF_le_δ₃ : δF ≤ δ₃ := by rw [hδFdef]; linarith [hδFmin3, hδ₃pos]
  have hδF_lt_ρ : δF < ρ := lt_of_lt_of_le hδF_lt_δ hδρ
  -- The averaged derivative at base point 0, and `Δ`.
  set Q0 : EuclideanSpace ℝ (Fin dm) →L[ℝ] EuclideanSpace ℝ (Fin dm) := sndDerivCLM Jp Jm R G 0 with hQ0def
  set Δfun : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) → Matrix (Fin dm) (Fin dm) ℝ :=
    fun w => matOfCLM (avgDerivCLM Jp Jm R G w - Q0) + matOfCLM Q0 + Jm with hΔdef
  -- `Q0 = -matCLM Jm` at the origin (using `fderiv G 0 = 0`, `fderiv R 0 = 0`, `G 0 = 0`).
  have hQ0_eq : Q0 = - matCLM Jm := by
    have hfdR0 : fderiv ℝ R ((0, 0) : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) = 0 :=
      hsys.fderiv_zero.fderiv
    rw [hQ0def, sndDerivCLM, psiCLM, blockLinCLM]
    simp only [Prod.fst_zero, Prod.snd_zero, hG.map_zero, hG.fderiv_zero]
    ext y
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
    simp [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, hfdR0]
  -- Constant for the O(‖w‖) bound.
  set Cfin : ℝ := L1 + ‖matCLM Jm‖ + 1 with hCfindef
  have hCfinpos : 0 < Cfin := by
    rw [hCfindef]
    have := norm_nonneg (matCLM Jm)
    linarith [hL1]
  refine ⟨Δfun, Cfin, δF, hCfinpos, hδFpos, ?_⟩
  intro w hw
  -- membership helpers
  have hwδ : ‖w‖ < δ := lt_of_lt_of_le hw hδF_le_δ
  have hwρ : ‖w‖ < ρ := lt_of_lt_of_le hw hδF_lt_ρ.le
  have hw2 : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hw1 : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hw1U : w.1 ∈ 𝒰 := hUball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (lt_of_le_of_lt hw1 hwρ) hρU)
  -- For s ∈ [0,1], z_s := (w.1, s • w.2) lies in ball ρ and in δ₂,δ₃ balls.
  have hz_ball : ∀ s : ℝ, |s| ≤ 1 → (w.1, s • w.2) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    have h1 : ‖w.1‖ < ρ := lt_of_le_of_lt hw1 hwρ
    have h2 : ‖s • w.2‖ ≤ ‖w.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      simpa using this
    rw [max_lt_iff]
    exact ⟨h1, lt_of_le_of_lt h2 (lt_of_le_of_lt hw2 hwρ)⟩
  have hz_δ₂ : ∀ s : ℝ, |s| ≤ 1 → ‖sndDerivCLM Jp Jm R G (w.1, s • w.2)‖ ≤ K1 := by
    intro s hs
    have hmem : (w.1, s • w.2) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have h1 : ‖w.1‖ ≤ ‖w‖ := hw1
      have h2 : ‖s • w.2‖ ≤ ‖w.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hh : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        simpa using hh
      have h3 : ‖w.2‖ ≤ ‖w‖ := hw2
      have hmax : max ‖w.1‖ ‖s • w.2‖ ≤ ‖w‖ := max_le (le_trans h1 le_rfl) (le_trans h2 h3)
      have hw' : ‖w‖ < δF := hw
      have hδF2 : δF ≤ δ₂ := hδF_le_δ₂
      exact lt_of_le_of_lt hmax (lt_of_lt_of_le hw' (by linarith [hδF2, hδ₂pos] : δF ≤ δ₂)) |>.trans_eq rfl
    exact hδ₂ball hmem
  have hz_δ₃ : ∀ s : ℝ, |s| ≤ 1 → ‖fderiv ℝ (sndDerivCLM Jp Jm R G) (w.1, s • w.2)‖ ≤ L1 := by
    intro s hs
    have hmem : (w.1, s • w.2) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have h2 : ‖s • w.2‖ ≤ ‖w.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hh : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        simpa using hh
      have hmax : max ‖w.1‖ ‖s • w.2‖ ≤ ‖w‖ := max_le hw1 (le_trans h2 hw2)
      exact lt_of_le_of_lt hmax (lt_of_lt_of_le hw hδF_le_δ₃)
    exact hδ₃ball hmem
  -- Differentiability of R at shifted points (for the slice FTC).
  have hRdiff : ∀ s : ℝ, |s| ≤ 1 → DifferentiableAt ℝ R (w.1, s • w.2 + G w.1) := by
    intro s hs
    -- point lies in ball 0 rV hence in V_R, and V_R is a neighbourhood
    have hpt : (w.1, s • w.2) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ := hz_ball s hs
    have hnorm : ‖(w.1, s • w.2)‖ < ρ := by
      rwa [Metric.mem_ball, dist_zero_right] at hpt
    have h1 : ‖w.1‖ < ρ := lt_of_le_of_lt (by rw [Prod.norm_def]; exact le_max_left _ _) hnorm
    have h2 : ‖s • w.2‖ < ρ := lt_of_le_of_lt (by rw [Prod.norm_def]; exact le_max_right _ _) hnorm
    have hGw1 : ‖G w.1‖ < rV / 4 := hGsmall w.1 (lt_of_lt_of_le h1 (min_le_right _ _))
    have hmem_ball : (w.1, s • w.2 + G w.1) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) rV := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have hh1 : ‖s • w.2 + G w.1‖ ≤ ‖s • w.2‖ + ‖G w.1‖ := norm_add_le _ _
      have hh2 : ‖w.1‖ < rV / 4 := lt_of_lt_of_le h1 hρV
      have hh3 : ‖s • w.2‖ ≤ ‖w.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hhh : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        simpa using hhh
      have hh4 : ‖w.2‖ < rV / 4 := by
        have hw2ρ : ‖w.2‖ ≤ ‖w‖ := hw2
        have : ‖w‖ < rV / 4 := lt_of_lt_of_le hwρ hρV
        linarith [hw2ρ, this]
      rw [max_lt_iff]
      constructor
      · linarith [hrV]
      · linarith [hh1, hGw1, hh3, hh4, hrV]
    have hmemV : (w.1, s • w.2 + G w.1) ∈ V_R := hVball hmem_ball
    have hnhd : V_R ∈ 𝓝 ((w.1, s • w.2 + G w.1)) := by
      have hball2 : Metric.ball (w.1, s • w.2 + G w.1) (rV / 2) ⊆ V_R := by
        intro zz hzz
        apply hVball
        rw [Metric.mem_ball] at hzz ⊢
        have hh1 : dist zz 0 ≤ dist zz (w.1, s • w.2 + G w.1) + dist (w.1, s • w.2 + G w.1) 0 := dist_triangle _ _ _
        have hp0 : dist (w.1, s • w.2 + G w.1) (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) < rV / 2 := by
          rw [dist_zero_right, Prod.norm_def]
          have hpm := hmem_ball
          rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hpm
          have hh1' : ‖s • w.2 + G w.1‖ ≤ ‖s • w.2‖ + ‖G w.1‖ := norm_add_le _ _
          have hh2 : ‖w.1‖ < rV / 4 := lt_of_lt_of_le h1 hρV
          have hh3 : ‖s • w.2‖ < rV / 4 := by
            have hhh : ‖s • w.2‖ ≤ ‖w‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              have hhh2 : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
              have : |s| * ‖w.2‖ ≤ ‖w.2‖ := by simpa using hhh2
              exact le_trans this hw2
            have hwV : ‖w‖ < rV / 4 := lt_of_lt_of_le hwρ hρV
            linarith [hhh, hwV]
          have hh4 : ‖w.2‖ < rV / 4 := by
            have hwV : ‖w‖ < rV / 4 := lt_of_lt_of_le hwρ hρV
            linarith [hw2, hwV]
          have hh5 : ‖s • w.2‖ ≤ ‖w.2‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            have hhh2 : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
            simpa using hhh2
          rw [max_lt_iff]
          refine ⟨by linarith [hrV], ?_⟩
          linarith [hh1', hGw1, hh3, hh5, hh4, hrV, lt_of_le_of_lt (le_max_right _ _) hpm]
        linarith [hzz, hp0, hrV]
      have hpos : (0:ℝ) < rV / 2 := by positivity
      exact mem_nhds_iff.mpr ⟨Metric.ball (w.1, s • w.2 + G w.1) (rV / 2), hball2, Metric.isOpen_ball, Metric.mem_ball_self hpos⟩
    have hcd := (hV_R_cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 3)).contDiffAt hnhd
    exact hcd.differentiableAt (by norm_num)
  -- Integrability + continuity of the integrand along the segment.
  have hsegcont : ContinuousOn (fun s => sndDerivCLM Jp Jm R G (w.1, s • w.2)) (Set.uIcc (0:ℝ) 1) := by
    have hcontQ : ContinuousOn (sndDerivCLM Jp Jm R G) (Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ) := by
      intro z hz
      exact ((hQcd z hz).continuousAt).continuousWithinAt
    have hseg : ContinuousOn (fun s : ℝ => (w.1, s • w.2)) (Set.uIcc (0:ℝ) 1) := by
      apply ContinuousOn.prodMk
      · exact continuousOn_const
      · exact (continuous_id.smul continuous_const).continuousOn
    exact hcontQ.comp hseg (fun s hs => hz_ball s (by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith))
  have hsegInt : IntervalIntegrable (fun s => sndDerivCLM Jp Jm R G (w.1, s • w.2)) MeasureTheory.volume 0 1 := by
    have hIcc := hsegcont
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hIcc
    exact hIcc.intervalIntegrable_of_Icc (by norm_num)
  have hsegInt' : IntervalIntegrable (fun s => sndDerivCLM Jp Jm R G (w.1, s • w.2) w.2) MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun s => sndDerivCLM Jp Jm R G (w.1, s • w.2) w.2) (Set.uIcc (0:ℝ) 1) :=
      hsegcont.clm_apply continuousOn_const
    have hIcc := hcont
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hIcc
    exact hIcc.intervalIntegrable_of_Icc (by norm_num)
  -- FTC along the slice.
  have hFTC : (∫ s in (0:ℝ)..1, sndDerivCLM Jp Jm R G (w.1, s • w.2) w.2)
      = graphDefect Jp Jm R G w - graphDefect Jp Jm R G (w.1, 0) := by
    have hderiv : ∀ s ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => graphDefect Jp Jm R G (w.1, t • w.2))
        (sndDerivCLM Jp Jm R G (w.1, s • w.2) w.2) s := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      have hs01 : 0 ≤ s ∧ s ≤ 1 := by
        rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs01.1], hs01.2⟩
      have hslice := sndDerivCLM_hasFDeriv_slice Jp Jm R G w.1 (s • w.2) (hRdiff s habs)
      have hpath : HasDerivAt (fun t : ℝ => t • w.2) w.2 s := by
        simpa using (hasDerivAt_id s).smul_const w.2
      have hcomp := hslice.comp_hasDerivAt s hpath
      -- hcomp is about ((fun s => graphDefect ...) ∘ (fun t => t • w.2)); convert.
      have heq : ((fun s => graphDefect Jp Jm R G (w.1, s)) ∘ (fun t : ℝ => t • w.2)) =
          (fun t => graphDefect Jp Jm R G (w.1, t • w.2)) := rfl
      rw [← heq]
      exact hcomp
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsegInt'
    -- h : ∫ = f 1 - f 0 where f t = Φ(w.1, t•w.2)
    have e1 : (1 : ℝ) • w.2 = w.2 := one_smul _ _
    have e0 : (0 : ℝ) • w.2 = 0 := zero_smul _ _
    rw [e1, e0] at h
    exact h
  -- Vanishing at the second component 0.
  have hR0 : ContDiffAt ℝ 1 R (w.1, G w.1) := by
    have hpt := hRdiff 0 (by simp)
    have hcd0 : ContDiffAt ℝ 1 R (w.1, G w.1) := by
      -- from hRdiff proof ingredients: reuse via hV_R_cd at (w.1, G w.1)
      have hmem_ball : (w.1, G w.1) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) rV := by
        rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
        have hGw1 : ‖G w.1‖ < rV / 4 := hGsmall w.1 (lt_of_lt_of_le (lt_of_le_of_lt hw1 hwρ) (min_le_right _ _))
        have hh1 : ‖w.1‖ < rV / 4 := by
          have hhh : ‖w.1‖ ≤ ‖w‖ := hw1
          have hwV : ‖w‖ < rV / 4 := lt_of_lt_of_le hwρ hρV
          linarith [hhh, hwV]
        rw [max_lt_iff]
        constructor <;> linarith [hrV]
      have hmemV : (w.1, G w.1) ∈ V_R := hVball hmem_ball
      have hnhd : V_R ∈ 𝓝 ((w.1, G w.1)) := by
        have hball2 : Metric.ball (w.1, G w.1) (rV / 2) ⊆ V_R := by
          intro zz hzz
          apply hVball
          rw [Metric.mem_ball] at hzz ⊢
          have hh1 : dist zz 0 ≤ dist zz (w.1, G w.1) + dist (w.1, G w.1) 0 := dist_triangle _ _ _
          have hp0 : dist (w.1, G w.1) (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) < rV / 2 := by
            rw [dist_zero_right, Prod.norm_def]
            have hpm := hmem_ball
            rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hpm
            have hGw1 : ‖G w.1‖ < rV / 4 := hGsmall w.1 (lt_of_lt_of_le (lt_of_le_of_lt hw1 hwρ) (min_le_right _ _))
            have hh2 : ‖w.1‖ < rV / 4 := by
              have hhh : ‖w.1‖ ≤ ‖w‖ := hw1
              have hwV : ‖w‖ < rV / 4 := lt_of_lt_of_le hwρ hρV
              linarith [hhh, hwV]
            rw [max_lt_iff]
            refine ⟨by linarith [hrV], ?_⟩
            linarith [hGw1, hrV, lt_of_le_of_lt (le_max_right _ _) hpm]
          linarith [hzz, hp0, hrV]
        have hpos : (0:ℝ) < rV / 2 := by positivity
        exact mem_nhds_iff.mpr ⟨Metric.ball (w.1, G w.1) (rV / 2), hball2, Metric.isOpen_ball, Metric.mem_ball_self hpos⟩
      exact (hV_R_cd.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 3)).contDiffAt hnhd
    exact hcd0
  have hzero : graphDefect Jp Jm R G (w.1, 0) = 0 :=
    graphDefect_snd_zero Jp Jm R 𝒰 G hG w hw1U hR0
  -- Identity via the average.
  have havg_apply : avgDerivCLM Jp Jm R G w w.2 =
      ∫ s in (0:ℝ)..1, sndDerivCLM Jp Jm R G (w.1, s • w.2) w.2 := by
    rw [avgDerivCLM]
    exact ContinuousLinearMap.intervalIntegral_apply hsegInt w.2
  have hΔclm : matCLM (Δfun w) = avgDerivCLM Jp Jm R G w + matCLM Jm := by
    rw [hΔdef]
    have h1 : matCLM (matOfCLM (avgDerivCLM Jp Jm R G w - Q0) + matOfCLM Q0 + Jm) =
        matCLM (matOfCLM (avgDerivCLM Jp Jm R G w - Q0)) + matCLM (matOfCLM Q0) + matCLM Jm := by
      ext y
      simp only [matCLM_add_apply, ContinuousLinearMap.add_apply]
    rw [h1, matCLM_matOfCLM, matCLM_matOfCLM]
    ext y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    abel
  have hid : graphDefect Jp Jm R G w = matCLM (-Jm + Δfun w) w.2 := by
    have hleft : graphDefect Jp Jm R G w = avgDerivCLM Jp Jm R G w w.2 := by
      rw [havg_apply, hFTC, hzero, sub_zero]
    have hright : matCLM (-Jm + Δfun w) w.2 = avgDerivCLM Jp Jm R G w w.2 := by
      have hCLM : matCLM (-Jm + Δfun w) = avgDerivCLM Jp Jm R G w := by
        have hsub : matCLM (-Jm + Δfun w) = matCLM (Δfun w) - matCLM Jm := by
          ext y
          simp only [matCLM_add_apply, matCLM_neg_apply, ContinuousLinearMap.sub_apply]
          abel
        rw [hsub, hΔclm]
        ext y
        simp
      rw [hCLM]
    rw [hleft, hright]
  -- Norm bound ‖Δ w‖ ≤ C‖w‖.
  have hsegQ : ∀ s ∈ Set.uIcc (0:ℝ) 1, ‖sndDerivCLM Jp Jm R G (w.1, s • w.2) - Q0‖ ≤ L1 * ‖w‖ := by
    intro s hs
    rw [Set.mem_uIcc] at hs
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by
      rcases hs with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs01.1], hs01.2⟩
    have hpt : (w.1, s • w.2) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have hh2 : ‖s • w.2‖ ≤ ‖w.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hhh : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        simpa using hhh
      have hmax : max ‖w.1‖ ‖s • w.2‖ ≤ ‖w‖ := max_le hw1 (le_trans hh2 hw2)
      exact lt_of_le_of_lt hmax (lt_of_lt_of_le hw hδF_le_δ₃)
    have h0pt : (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ := by
      rw [Metric.mem_ball, dist_self]; exact hδ₃pos
    have hconv : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃) := convex_ball _ _
    -- Apply MVT on the segment [0,z_s] inside ball δ₃ ∩ ball ρ: use Convex MVT on ball 0 δ₃
    -- with differentiability provided by hQcd wherever the point is also in ball ρ.
    have hsegρ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ,
        DifferentiableAt ℝ (sndDerivCLM Jp Jm R G) z :=
      fun z hz => (hQcd z hz.2).differentiableAt (by norm_num)
    have hboundρ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ,
        ‖fderiv ℝ (sndDerivCLM Jp Jm R G) z‖ ≤ L1 := by
      intro z hz
      exact hδ₃ball hz.1
    have hconv2 : Convex ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ) :=
      (convex_ball _ _).inter (convex_ball _ _)
    have hmem_s : (w.1, s • w.2) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ := by
      refine ⟨hpt, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      have hh2 : ‖s • w.2‖ ≤ ‖w.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hhh : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        simpa using hhh
      have hmax : max ‖w.1‖ ‖s • w.2‖ ≤ ‖w‖ := max_le hw1 (le_trans hh2 hw2)
      exact lt_of_le_of_lt hmax hwρ
    have hmem_0 : (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) δ₃ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm)) ρ := by
      refine ⟨?_, ?_⟩ <;> rw [Metric.mem_ball, dist_self] <;> [exact hδ₃pos; exact hρ]
    have hmvt := hconv2.norm_image_sub_le_of_norm_fderiv_le hsegρ hboundρ hmem_0 hmem_s
    -- hmvt : ‖Q z_s - Q 0‖ ≤ L1 * ‖z_s - 0‖ ≤ L1 * ‖w‖
    have hznorm : ‖(w.1, s • w.2)‖ ≤ ‖w‖ := by
      rw [Prod.norm_def]
      have hh2 : ‖s • w.2‖ ≤ ‖w.2‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hhh : |s| * ‖w.2‖ ≤ 1 * ‖w.2‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
        simpa using hhh
      exact max_le hw1 (le_trans hh2 hw2)
    have hQ0' : sndDerivCLM Jp Jm R G 0 = Q0 := rfl
    rw [hQ0'] at hmvt
    have hdist : ‖(w.1, s • w.2) - 0‖ = ‖(w.1, s • w.2)‖ := by simp
    rw [hdist] at hmvt
    calc ‖sndDerivCLM Jp Jm R G (w.1, s • w.2) - Q0‖ ≤ L1 * ‖(w.1, s • w.2)‖ := hmvt
      _ ≤ L1 * ‖w‖ := mul_le_mul_of_nonneg_left hznorm hL1
  have havg_bound : ‖avgDerivCLM Jp Jm R G w - Q0‖ ≤ L1 * ‖w‖ := by
    have heq : avgDerivCLM Jp Jm R G w - Q0 =
        ∫ s in (0:ℝ)..1, (sndDerivCLM Jp Jm R G (w.1, s • w.2) - Q0) := by
      rw [avgDerivCLM]
      have hconst : (∫ s in (0:ℝ)..1, Q0) = Q0 := by simp [intervalIntegral.integral_const]
      conv_lhs => rw [← hconst]
      rw [← intervalIntegral.integral_sub hsegInt (intervalIntegrable_const)]
    rw [heq]
    have hbound : ∀ s ∈ Set.uIoc (0:ℝ) 1, ‖sndDerivCLM Jp Jm R G (w.1, s • w.2) - Q0‖ ≤ L1 * ‖w‖ := by
      intro s hs
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hs
      have hs01 : 0 ≤ s ∧ s ≤ 1 := ⟨hs.1.le, hs.2⟩
      have hsIcc : s ∈ Set.uIcc (0:ℝ) 1 := Set.mem_uIcc.mpr (Or.inl ⟨hs01.1, hs01.2⟩)
      exact hsegQ s hsIcc
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    simpa using h
  constructor
  · -- ‖matCLM (Δ w)‖ ≤ C‖w‖
    rw [hΔdef]
    have hCLMΔ : matCLM (matOfCLM (avgDerivCLM Jp Jm R G w - Q0) + matOfCLM Q0 + Jm) =
        (avgDerivCLM Jp Jm R G w - Q0) + Q0 + matCLM Jm := by
      ext y
      simp only [matCLM_add_apply, matCLM_matOfCLM, ContinuousLinearMap.add_apply]
    rw [hCLMΔ]
    have hnormeq : ‖(avgDerivCLM Jp Jm R G w - Q0) + Q0 + matCLM Jm‖ ≤ L1 * ‖w‖ + ‖Q0 + matCLM Jm‖ := by
      calc ‖(avgDerivCLM Jp Jm R G w - Q0) + Q0 + matCLM Jm‖
          = ‖(avgDerivCLM Jp Jm R G w - Q0) + (Q0 + matCLM Jm)‖ := by congr 1; abel
        _ ≤ ‖avgDerivCLM Jp Jm R G w - Q0‖ + ‖Q0 + matCLM Jm‖ := norm_add_le _ _
        _ ≤ L1 * ‖w‖ + ‖Q0 + matCLM Jm‖ := by linarith [havg_bound]
    have hQ0Jm : Q0 + matCLM Jm = 0 := by rw [hQ0_eq]; simp
    rw [hQ0Jm, norm_zero, add_zero] at hnormeq
    calc ‖(avgDerivCLM Jp Jm R G w - Q0) + Q0 + matCLM Jm‖ ≤ L1 * ‖w‖ := hnormeq
      _ ≤ Cfin * ‖w‖ := by
        rw [hCfindef]
        have hw_nn : 0 ≤ ‖w‖ := norm_nonneg _
        have hJm : 0 ≤ ‖matCLM Jm‖ := norm_nonneg _
        have h1 : L1 * ‖w‖ ≤ (L1 + ‖matCLM Jm‖ + 1) * ‖w‖ := by
          apply mul_le_mul_of_nonneg_right _ hw_nn
          linarith [hL1, hJm]
        exact h1
  · exact hid

end ActiveSaddleSGD

theorem solution {dp dm : ℕ} (Jp : Matrix (Fin dp) (Fin dp) ℝ)
    (Jm : Matrix (Fin dm) (Fin dm) ℝ)
    (R : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
      EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm))
    (hsys : ActiveSaddleSGD.IsBlockSystem Jp Jm R) (𝒰 : Set (EuclideanSpace ℝ (Fin dp)))
    (G : EuclideanSpace ℝ (Fin dp) → EuclideanSpace ℝ (Fin dm))
    (hG : ActiveSaddleSGD.IsCenterStableGraph Jp Jm R 𝒰 G) :
    ∃ (Δ : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm) →
        Matrix (Fin dm) (Fin dm) ℝ) (C δ : ℝ), 0 < C ∧ 0 < δ ∧
      ∀ w : EuclideanSpace ℝ (Fin dp) × EuclideanSpace ℝ (Fin dm), ‖w‖ < δ →
        ‖ActiveSaddleSGD.matCLM (Δ w)‖ ≤ C * ‖w‖ ∧
          ActiveSaddleSGD.graphDefect Jp Jm R G w =
            ActiveSaddleSGD.matCLM (-Jm + Δ w) w.2 :=
  ActiveSaddleSGD.lemma_7 Jp Jm R hsys 𝒰 G hG

#print axioms solution
