-- Prove2me | solution 1 for ExpConeIPM.Corrector.barrier_sum_tau
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:41.276475+00:00
-- url     : https://prove2.me/submissions/ca47c11b-039c-488f-82f5-ced49ac3adb9

import Mathlib
import Definitions.hex_f1.hex_67.Def_SelfScaledIPM_ShortStep_Setting
import Definitions.hex_9c.hex_a6.Def_ExpConeIPM_Corrector_HomogeneousModel

open scoped InnerProductSpace
open Filter Topology SelfScaledIPM.ShortStep ExpConeIPM.Corrector

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def splitCoords (n : ℕ) : V (n + 1) ≃L[ℝ] V n × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (hatPart x, lastCoord x)
      invFun := fun p => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) p.1.ofLp p.2)
      left_inv := by
        intro x
        apply PiLp.ext
        intro i
        cases i using Fin.lastCases <;> simp [hatPart, lastCoord]
      right_inv := by
        intro p
        apply Prod.ext
        · apply PiLp.ext
          intro i
          simp [hatPart]
        · simp [lastCoord]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

variable {n : ℕ} {K : Set (V n)} {f : V n → ℝ} {ν : ℝ}

private lemma mem_aug_int {x : V (n + 1)} :
    x ∈ interior (augCone K) ↔ hatPart x ∈ interior K ∧ 0 < lastCoord x := by
  change x ∈ interior ((splitCoords n).toHomeomorph ⁻¹' (K ×ˢ Set.Ici (0 : ℝ))) ↔ _
  rw [← Homeomorph.preimage_interior, interior_prod_eq, interior_Ici]
  rfl

private lemma aug_zero {x : V (n + 1)} (h : hatPart x = 0) (ht : lastCoord x = 0) :
    x = 0 := by
  apply (splitCoords n).injective
  rw [map_zero]
  exact Prod.ext h ht

private lemma aug_proper (hK : IsProperCone K) : IsProperCone (augCone K) := by
  rcases hK with ⟨hc, hv, hs, hp, y, hy⟩
  refine ⟨(hc.prod isClosed_Ici).preimage (splitCoords n).continuous,
    (hv.prod (convex_Ici (0 : ℝ))).linear_preimage (splitCoords n).toLinearEquiv.toLinearMap,
    ?_, ?_, ?_⟩
  · intro x hx t ht
    exact ⟨hs _ hx.1 t ht, mul_nonneg ht hx.2⟩
  · intro x hx hn
    have hn' : 0 ≤ -lastCoord x := hn.2
    exact aug_zero (hp _ hx.1 hn.1) (le_antisymm (neg_nonneg.mp hn') hx.2)
  · obtain ⟨x, hx⟩ := (splitCoords n).surjective (y, 1)
    refine ⟨x, mem_aug_int.mpr ?_⟩
    change (splitCoords n x).1 ∈ interior K ∧ 0 < (splitCoords n x).2
    rw [hx]
    exact ⟨hy, zero_lt_one⟩

private lemma cont_hat : Continuous (hatPart (n := n)) :=
  (splitCoords n).continuous.fst

private lemma cont_last : Continuous (lastCoord (n := n)) :=
  (splitCoords n).continuous.snd

private lemma smooth_aug {x : V (n + 1)} (hf : ContDiffAt ℝ 3 f (hatPart x))
    (ht : 0 < lastCoord x) : ContDiffAt ℝ 3 (augBarrier f) x := by
  have h : ContDiffAt ℝ 3 (splitCoords n) x := (splitCoords n).contDiff.contDiffAt
  have h₁ : ContDiffAt ℝ 3 hatPart x := h.fst
  have h₂ : ContDiffAt ℝ 3 lastCoord x := h.snd
  exact (hf.comp x h₁).sub (h₂.log ht.ne')

private lemma convex_aug (hK : IsProperCone K) (hf : ConvexOn ℝ (interior K) f) :
    ConvexOn ℝ (interior (augCone K)) (augBarrier f) := by
  refine ⟨(aug_proper hK).2.1.interior, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨hx', hx₀⟩ := mem_aug_int.mp hx
  obtain ⟨hy', hy₀⟩ := mem_aug_int.mp hy
  have h₁ := hf.2 hx' hy' ha hb hab
  have h₂ := strictConcaveOn_log_Ioi.concaveOn.2 (x := lastCoord x) (y := lastCoord y)
    hx₀ hy₀ ha hb hab
  change f (a • hatPart x + b • hatPart y) - Real.log (a • lastCoord x + b • lastCoord y)
    ≤ a • (f (hatPart x) - Real.log (lastCoord x)) + b • (f (hatPart y) - Real.log (lastCoord y))
  rw [smul_sub, smul_sub]
  linarith only [h₁, h₂]

private lemma boundary_aug (hK : IsProperCone K) (hf : IsLogHomBarrier K f ν)
    (x : V (n + 1)) (hx : x ∈ frontier (augCone K)) :
    Tendsto (augBarrier f) (𝓝[interior (augCone K)] x) atTop := by
  let L := 𝓝[interior (augCone K)] x
  have hmem : x ∈ augCone K := (aug_proper hK).1.closure_eq ▸ hx.1
  have hp : Tendsto hatPart L (𝓝[interior K] (hatPart x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cont_hat.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun _ hy => (mem_aug_int.mp hy).1
  have ht : Tendsto lastCoord L (𝓝[Set.Ioi 0] (lastCoord x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨cont_last.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun _ hy => (mem_aug_int.mp hy).2
  have hzero (hz : lastCoord x = 0) : Tendsto (fun z => -Real.log (lastCoord z)) L atTop := by
    rw [hz] at ht
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  unfold augBarrier
  simp only [sub_eq_add_neg]
  by_cases hb : hatPart x ∈ interior K
  · have hz : lastCoord x = 0 :=
      le_antisymm (not_lt.mp fun h => hx.2 (mem_aug_int.mpr ⟨hb, h⟩)) hmem.2
    exact ((hf.1.2.1.continuousOn _ hb).tendsto.comp hp).add_atTop (hzero hz)
  · have hh := (hf.2.1 (hatPart x) ⟨subset_closure hmem.1, hb⟩).comp hp
    rcases hmem.2.eq_or_lt with he | hpos
    · exact hh.atTop_add_atTop (hzero he.symm)
    · exact hh.atTop_add ((Real.continuousAt_log hpos.ne').tendsto.comp
        (ht.mono_right nhdsWithin_le_nhds)).neg

-- Identify the first two line derivatives with the differential and the Hessian form.
private lemma line_derivs {x : V n} (hf : ContDiffAt ℝ 3 f x) (v : V n) :
    ContDiffAt ℝ 3 (fun t : ℝ => f (x + t • v)) 0 ∧
    iteratedDeriv 1 (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v ∧
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 = ⟪hess f x v, v⟫_ℝ := by
  let l := fun t : ℝ => x + t • v
  have l0 : l 0 = x := by simp [l]
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hl : ContDiffAt ℝ 3 l 0 := by unfold l; fun_prop
  have hf0 : ContDiffAt ℝ 3 f (l 0) := l0.symm ▸ hf
  have hnear : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => ⟪gradient f (l t), v⟫_ℝ := by
    filter_upwards [hl.continuousAt.eventually (hf0.eventually (by norm_num))] with t ht
    rw [inner_gradient_left]
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  refine ⟨hf0.comp 0 hl, ?_, ?_⟩
  · rw [iteratedDeriv_one]
    simpa only [l0, inner_gradient_left] using! hnear.self_of_nhds
  · have hd : DifferentiableAt ℝ (fderiv ℝ f) (l 0) :=
      (hf0.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hg : DifferentiableAt ℝ (gradient f) (l 0) :=
      (InnerProductSpace.toDual ℝ (V n)).symm.differentiable.differentiableAt.comp (l 0) hd
    have dg := hg.hasFDerivAt.comp_hasDerivAt 0 (dl 0)
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (deriv (f ∘ l)) 0 = _
    rw [hnear.deriv_eq]
    simpa only [inner_zero_right, zero_add, l0, hess] using!
      (HasDerivAt.inner ℝ dg (hasDerivAt_const (0 : ℝ) v)).deriv

private lemma log_derivs {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContDiffAt ℝ 3 (fun t : ℝ => Real.log (a + t * b)) 0 ∧
    iteratedDeriv 1 (fun t : ℝ => Real.log (a + t * b)) 0 = b / a ∧
    iteratedDeriv 2 (fun t : ℝ => Real.log (a + t * b)) 0 = -(b / a) ^ 2 ∧
    iteratedDeriv 3 (fun t : ℝ => Real.log (a + t * b)) 0 = 2 * (b / a) ^ 3 := by
  let u := fun t : ℝ => a + t * b
  let r := fun t : ℝ => b / u t
  have hu : ContDiffAt ℝ 3 u 0 := by unfold u; fun_prop
  have h0 : u 0 ≠ 0 := by simpa [u] using ha.ne'
  have hr : r 0 = b / a := by simp [r, u]
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), u t ≠ 0 := hu.continuousAt.eventually_ne h0
  have du (t : ℝ) : HasDerivAt u b t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const b).const_add a
  have dr (t : ℝ) (ht : u t ≠ 0) : HasDerivAt r (-(r t) ^ 2) t := by
    simpa only [r, div_pow, zero_mul, zero_sub, neg_div, ← sq] using!
      (hasDerivAt_const t b).fun_div (du t) ht
  have h₁ : deriv (fun t => Real.log (u t)) =ᶠ[𝓝 0] r :=
    hn.mono fun t ht => ((du t).log ht).deriv
  have h₂ : deriv r =ᶠ[𝓝 0] fun t => -(r t) ^ 2 :=
    hn.mono fun t ht => (dr t ht).deriv
  refine ⟨hu.log h0, ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one]
    exact h₁.self_of_nhds.trans hr
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h₁.deriv_eq.trans (by simpa only [hr] using (dr 0 h0).deriv)
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    refine (h₁.deriv.trans h₂).deriv_eq.trans ?_
    refine ((dr 0 h0).fun_pow 2).neg.deriv.trans ?_
    rw [hr]
    norm_num
    ring

private lemma aug_derivs (hf : IsLogHomBarrier K f ν)
    {x : V (n + 1)} (hx : x ∈ interior (augCone K)) (v : V (n + 1)) :
    fderiv ℝ (augBarrier f) x v =
      fderiv ℝ f (hatPart x) (hatPart v) - lastCoord v / lastCoord x ∧
    ⟪hess (augBarrier f) x v, v⟫_ℝ =
      ⟪hess f (hatPart x) (hatPart v), hatPart v⟫_ℝ + (lastCoord v / lastCoord x) ^ 2 ∧
    iteratedDeriv 3 (fun t : ℝ => augBarrier f (x + t • v)) 0 =
      iteratedDeriv 3 (fun t : ℝ => f (hatPart x + t • hatPart v)) 0 -
        2 * (lastCoord v / lastCoord x) ^ 3 := by
  obtain ⟨hx', ht⟩ := mem_aug_int.mp hx
  have hs := hf.1.2.1.contDiffAt (isOpen_interior.mem_nhds hx')
  obtain ⟨hc, h₁, h₂⟩ := line_derivs hs (hatPart v)
  obtain ⟨lc, l₁, l₂, l₃⟩ := log_derivs ht (lastCoord v)
  obtain ⟨_, g₁, g₂⟩ := line_derivs (smooth_aug hs ht) v
  refine ⟨g₁.symm.trans ?_, g₂.symm.trans ?_, ?_⟩
  · refine (iteratedDeriv_fun_sub (n := 1) (hc.of_le (by norm_num)) (lc.of_le (by norm_num))).trans ?_
    rw [h₁, l₁]
  · refine (iteratedDeriv_fun_sub (n := 2) (hc.of_le (by norm_num)) (lc.of_le (by norm_num))).trans ?_
    rw [h₂, l₂, sub_neg_eq_add]
  · refine (iteratedDeriv_fun_sub (n := 3) hc lc).trans ?_
    rw [l₃]

private lemma hess_nonneg (hf : IsLogHomBarrier K f ν)
    {x : V n} (hx : x ∈ interior K) (v : V n) : 0 ≤ ⟪hess f x v, v⟫_ℝ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (hf.2.2.2.2 x hx v hv).le

private lemma param_nonneg (hf : IsLogHomBarrier K f ν)
    {x : V n} (hx : x ∈ interior K) : 0 ≤ ν := by
  by_cases h : x = 0
  · subst x
    have hh := hf.2.2.2.1 0 hx 2 (by norm_num)
    rw [smul_zero] at hh
    have hz : ν * Real.log 2 = 0 := by linarith only [hh]
    exact ((mul_eq_zero.mp hz).resolve_right (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne').ge
  · have hpos := hf.2.2.2.2 x hx x h
    have hmul := (sq_nonneg _).trans (hf.2.2.1 x hx x)
    exact nonneg_of_mul_nonneg_left hmul hpos

private lemma param_ineq {q d : ℝ} (hν : 0 ≤ ν) (hq : 0 ≤ q) (hd : d ^ 2 ≤ ν * q)
    (r : ℝ) : (d - r) ^ 2 ≤ (ν + 1) * (q + r ^ 2) := by
  rcases hν.eq_or_lt with h | h
  · subst ν
    have hd0 : d = 0 := by nlinarith only [hd]
    simpa [hd0] using hq
  · apply le_of_mul_le_mul_left _ h
    nlinarith only [sq_nonneg (d + ν * r), mul_le_mul_of_nonneg_left hd
      (show 0 ≤ ν + 1 by positivity)]

private lemma third_ineq {q d : ℝ} (hq : 0 ≤ q) (hd : |d| ≤ 2 * q ^ ((3 : ℝ) / 2))
    (r : ℝ) : |d - 2 * r ^ 3| ≤ 2 * (q + r ^ 2) ^ ((3 : ℝ) / 2) := by
  have hr : (r ^ 2) ^ ((3 : ℝ) / 2) = |r| ^ 3 := by
    rw [← sq_abs r, ← Real.rpow_natCast_mul (abs_nonneg r),
      show (↑(2 : ℕ) : ℝ) * (3 / 2) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  calc
    |d - 2 * r ^ 3| ≤ |d| + |2 * r ^ 3| := abs_sub _ _
    _ ≤ 2 * (q ^ ((3 : ℝ) / 2) + (r ^ 2) ^ ((3 : ℝ) / 2)) := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), hr, mul_add]
      exact add_le_add_left hd _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.add_rpow_le_rpow_add hq (sq_nonneg r) (by norm_num)) (by norm_num)

private lemma selfConcordant_aug (hK : IsProperCone K) (hf : IsLogHomBarrier K f ν) :
    ConvexOptimization.IsSelfConcordantOn (interior (augCone K)) (augBarrier f) := by
  refine ⟨convex_aug hK hf.1.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx', ht⟩ := mem_aug_int.mp hx
    exact (smooth_aug (hf.1.2.1.contDiffAt (isOpen_interior.mem_nhds hx')) ht).contDiffWithinAt
  · intro x hx v
    obtain ⟨hx', ht⟩ := mem_aug_int.mp hx
    have hs := hf.1.2.1.contDiffAt (isOpen_interior.mem_nhds hx')
    have h₃ := hf.1.2.2 _ hx' (hatPart v)
    rw [(line_derivs hs (hatPart v)).2.2] at h₃
    obtain ⟨_, eq₂, eq₃⟩ := aug_derivs hf hx v
    rw [eq₃, (line_derivs (smooth_aug hs ht) v).2.2, eq₂]
    exact third_ineq (hess_nonneg hf hx' (hatPart v)) h₃ _

theorem solution {n : ℕ} (Khat : Set (EuclideanSpace ℝ (Fin n)))
    (Fhat : EuclideanSpace ℝ (Fin n) → ℝ) (ϑhat : ℝ)
    (hK : SelfScaledIPM.ShortStep.IsProperCone Khat)
    (hF : SelfScaledIPM.ShortStep.IsLogHomBarrier Khat Fhat ϑhat) :
    SelfScaledIPM.ShortStep.IsProperCone (augCone Khat) ∧
      SelfScaledIPM.ShortStep.IsLogHomBarrier (augCone Khat) (augBarrier Fhat) (augParam ϑhat) := by
  refine ⟨aug_proper hK, selfConcordant_aug hK hF, boundary_aug hK hF, ?_, ?_, ?_⟩
  · intro x hx v
    have hx' := (mem_aug_int.mp hx).1
    obtain ⟨eq₁, eq₂, _⟩ := aug_derivs hF hx v
    rw [eq₁, eq₂]
    exact param_ineq (param_nonneg hF hx') (hess_nonneg hF hx' (hatPart v))
      (hF.2.2.1 _ hx' (hatPart v)) _
  · intro x hx t ht
    obtain ⟨hx', htau⟩ := mem_aug_int.mp hx
    change Fhat (t • hatPart x) - Real.log (t * lastCoord x) =
      Fhat (hatPart x) - Real.log (lastCoord x) - (ϑhat + 1) * Real.log t
    rw [hF.2.2.2.1 _ hx' t ht, Real.log_mul ht.ne' htau.ne']
    ring
  · intro x hx v hv
    obtain ⟨hx', ht⟩ := mem_aug_int.mp hx
    rw [(aug_derivs hF hx v).2.1]
    by_cases h : hatPart v = 0
    · have hz : lastCoord v ≠ 0 := fun he => hv (aug_zero h he)
      exact add_pos_of_nonneg_of_pos (hess_nonneg hF hx' _) (sq_pos_of_ne_zero (div_ne_zero hz ht.ne'))
    · exact add_pos_of_pos_of_nonneg (hF.2.2.2.2 _ hx' _ h) (sq_nonneg _)
