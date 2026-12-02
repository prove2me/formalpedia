-- Prove2me | solution 1 for OpenProblems.QEDM094.claim
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-01T17:58:31.586964+00:00
-- url     : https://prove2.me/submissions/3dd368be-9ac5-4896-b009-e127d5a8cec1

import Mathlib
import Definitions.hex_5f.hex_91.Def_QED_M094

/-!
# Pointwise algebra for the bounded variable

`z = u^(1-p)/(p-1)`, `W = z + k` with `k > 0`, and `V = ((p-1) W)^(-1/(p-1))`.
The variable `V` is bounded by a constant that depends only on a lower bound
for `k`.  The last lemma is the sign step in the differential inequality for
`V`.
-/

namespace OpenProblems.QEDM094

/-- The bounded variable as a function of `W`. -/
noncomputable def boundedVar (p W : ℝ) : ℝ := ((p - 1) * W) ^ (-(1 / (p - 1)))

/-- The bounded variable is positive. -/
theorem boundedVar_pos {p W : ℝ} (hp : 1 < p) (hW : 0 < W) : 0 < boundedVar p W :=
  Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr hp) hW) _

/-- The bounded variable is decreasing in `W`. -/
theorem boundedVar_le {p W k : ℝ} (hp : 1 < p) (hk : 0 < k) (hkW : k ≤ W) :
    boundedVar p W ≤ boundedVar p k := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine Real.rpow_le_rpow_of_nonpos (mul_pos hp1 hk)
    (mul_le_mul_of_nonneg_left hkW hp1.le) ?_
  rw [neg_nonpos]
  positivity

/-- The power `V^(p-1)` in terms of `W`. -/
theorem boundedVar_rpow_sub_one {p W : ℝ} (hp : 1 < p) (hW : 0 < W) :
    boundedVar p W ^ (p - 1) = ((p - 1) * W)⁻¹ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  unfold boundedVar
  rw [← Real.rpow_mul (mul_pos hp1 hW).le, neg_mul, one_div_mul_cancel hp1.ne',
    Real.rpow_neg_one]

/-- `V' = -V^p` as a function of `W`. -/
theorem hasDerivAt_boundedVar {p W : ℝ} (hp : 1 < p) (hW : 0 < W) :
    HasDerivAt (boundedVar p) (-(boundedVar p W ^ p)) W := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hbase : 0 < (p - 1) * W := mul_pos hp1 hW
  have hin : HasDerivAt (fun x : ℝ => (p - 1) * x) (p - 1) W := by
    simpa using (hasDerivAt_id W).const_mul (p - 1)
  have h := hin.rpow_const (p := -(1 / (p - 1))) (Or.inl hbase.ne')
  refine h.congr_deriv ?_
  have hexp : -(1 / (p - 1)) - 1 = -(1 / (p - 1)) * p := by
    field_simp
    ring
  unfold boundedVar
  rw [← Real.rpow_mul hbase.le, hexp]
  field_simp

/-- The sign step: if `0 < z ≤ W`, replacing `(W/z) |∇z|²` by `|∇z|²` only
lowers the right side. -/
theorem sign_step {p V z W A B : ℝ} (hp : 0 ≤ p) (hV : 0 ≤ V) (hz : 0 < z)
    (hzW : z ≤ W) (hA : 0 ≤ A) :
    p * V * (A - B) ≤ p * V * (W / z * A - B) := by
  have h1 : 1 ≤ W / z := (one_le_div hz).mpr hzW
  have h2 : A ≤ W / z * A := le_mul_of_one_le_left hA h1
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h2 B) (mul_nonneg hp hV)

end OpenProblems.QEDM094

/-!
# Calculus rules for the heat operator

Sum, product and chain rules at a point for `P u = u_t - Δu`, where `u_t` and
`Δu` are the directional derivatives `dt` and `lap`.  All functions are `C²` at
the point.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

/-- The `i`-th spatial direction in space-time. -/
def spaceDir {d : ℕ} (i : Fin d) : Rd d × ℝ := (Pi.single i 1, 0)

/-- The heat operator `u_t - Δu`. -/
noncomputable def heatOp {d : ℕ} (u : Rd d × ℝ → ℝ) (z : Rd d × ℝ) : ℝ :=
  dt u z - lap u z

/-- The inner product of the spatial gradients of two functions. -/
noncomputable def gradInner {d : ℕ} (u v : Rd d × ℝ → ℝ) (z : Rd d × ℝ) : ℝ :=
  ∑ i, fderiv ℝ u z (spaceDir i) * fderiv ℝ v z (spaceDir i)

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : E → ℝ} {z : E}

/-- A function that is `C²` at a point is differentiable near it. -/
theorem eventually_differentiableAt (hu : ContDiffAt ℝ 2 u z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ u y :=
  (hu.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

/-- A directional derivative of a `C²` function is differentiable. -/
theorem differentiableAt_dir (hu : ContDiffAt ℝ 2 u z) (e : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ u y e) z :=
  ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).clm_apply (differentiableAt_const e)

/-- Directional derivative of a sum. -/
theorem dir_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (e : E) :
    fderiv ℝ (fun x => u x + v x) z e = fderiv ℝ u z e + fderiv ℝ v z e := by
  rw [fderiv_fun_add hu hv]
  rfl

/-- Directional derivative of a product. -/
theorem dir_mul (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (e : E) :
    fderiv ℝ (fun x => u x * v x) z e = u z * fderiv ℝ v z e + v z * fderiv ℝ u z e := by
  rw [fderiv_fun_mul hu hv]
  rfl

/-- Directional derivative of a composition with a function of one variable. -/
theorem dir_comp {G : ℝ → ℝ} {g : ℝ} (hu : DifferentiableAt ℝ u z)
    (hG : HasDerivAt G g (u z)) (e : E) :
    fderiv ℝ (fun x => G (u x)) z e = g * fderiv ℝ u z e := by
  have h : HasFDerivAt (fun x => G (u x)) (g • fderiv ℝ u z) z :=
    hG.comp_hasFDerivAt z hu.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- Second directional derivative of a sum. -/
theorem dir_dir_add (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (e : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => u x + v x) y e) z e
      = fderiv ℝ (fun y => fderiv ℝ u y e) z e
        + fderiv ℝ (fun y => fderiv ℝ v y e) z e := by
  have hev : (fun y => fderiv ℝ (fun x => u x + v x) y e)
      =ᶠ[𝓝 z] fun y => fderiv ℝ u y e + fderiv ℝ v y e := by
    filter_upwards [eventually_differentiableAt hu, eventually_differentiableAt hv]
      with y h1 h2
    exact dir_add h1 h2 e
  rw [hev.fderiv_eq, dir_add (differentiableAt_dir hu e) (differentiableAt_dir hv e)]

/-- Second directional derivative of a product. -/
theorem dir_dir_mul (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) (e : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => u x * v x) y e) z e
      = u z * fderiv ℝ (fun y => fderiv ℝ v y e) z e
        + v z * fderiv ℝ (fun y => fderiv ℝ u y e) z e
        + 2 * (fderiv ℝ u z e * fderiv ℝ v z e) := by
  have hev : (fun y => fderiv ℝ (fun x => u x * v x) y e)
      =ᶠ[𝓝 z] fun y => u y * fderiv ℝ v y e + v y * fderiv ℝ u y e := by
    filter_upwards [eventually_differentiableAt hu, eventually_differentiableAt hv]
      with y h1 h2
    exact dir_mul h1 h2 e
  have hu1 : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hv1 : DifferentiableAt ℝ v z := hv.differentiableAt (by norm_num)
  rw [hev.fderiv_eq, dir_add (hu1.fun_mul (differentiableAt_dir hv e))
    (hv1.fun_mul (differentiableAt_dir hu e)), dir_mul hu1 (differentiableAt_dir hv e),
    dir_mul hv1 (differentiableAt_dir hu e)]
  ring

/-- Second directional derivative of a composition with a function of one
variable. -/
theorem dir_dir_comp {G G' : ℝ → ℝ} {G'' : ℝ} (hu : ContDiffAt ℝ 2 u z)
    (hG : ∀ᶠ y in 𝓝 (u z), HasDerivAt G (G' y) y) (hG' : HasDerivAt G' G'' (u z))
    (e : E) :
    fderiv ℝ (fun y => fderiv ℝ (fun x => G (u x)) y e) z e
      = G' (u z) * fderiv ℝ (fun y => fderiv ℝ u y e) z e
        + G'' * (fderiv ℝ u z e * fderiv ℝ u z e) := by
  have hev : (fun y => fderiv ℝ (fun x => G (u x)) y e)
      =ᶠ[𝓝 z] fun y => G' (u y) * fderiv ℝ u y e := by
    filter_upwards [eventually_differentiableAt hu,
      hu.continuousAt.eventually hG] with y h1 h2
    exact dir_comp h1 h2 e
  have hu1 : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hc : DifferentiableAt ℝ (fun x => G' (u x)) z :=
    (hG'.comp_hasFDerivAt z hu1.hasFDerivAt).differentiableAt
  rw [hev.fderiv_eq, dir_mul hc (differentiableAt_dir hu e), dir_comp hu1 hG']
  ring

end Directional

variable {d : ℕ} {u v : Rd d × ℝ → ℝ} {z : Rd d × ℝ}

/-- The heat operator of a sum. -/
theorem heatOp_add (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (fun y => u y + v y) z = heatOp u z + heatOp v z := by
  have ht : dt (fun y => u y + v y) z = dt u z + dt v z :=
    dir_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)) _
  have hl : lap (fun y => u y + v y) z = lap u z + lap v z := by
    unfold lap
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => dir_dir_add hu hv _
  unfold heatOp
  rw [ht, hl]
  ring

/-- The heat operator of a product. -/
theorem heatOp_mul (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    heatOp (fun y => u y * v y) z
      = u z * heatOp v z + v z * heatOp u z - 2 * gradInner u v z := by
  have ht : dt (fun y => u y * v y) z = u z * dt v z + v z * dt u z :=
    dir_mul (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)) _
  have hl : lap (fun y => u y * v y) z
      = u z * lap v z + v z * lap u z + 2 * gradInner u v z := by
    unfold lap gradInner
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => dir_dir_mul hu hv _
  unfold heatOp
  rw [ht, hl]
  ring

/-- The heat operator of a composition with a function of one variable. -/
theorem heatOp_comp {G G' : ℝ → ℝ} {G'' : ℝ} (hu : ContDiffAt ℝ 2 u z)
    (hG : ∀ᶠ y in 𝓝 (u z), HasDerivAt G (G' y) y) (hG' : HasDerivAt G' G'' (u z)) :
    heatOp (fun y => G (u y)) z = G' (u z) * heatOp u z - G'' * gradInner u u z := by
  have ht : dt (fun y => G (u y)) z = G' (u z) * dt u z :=
    dir_comp (hu.differentiableAt (by norm_num)) hG.self_of_nhds _
  have hl : lap (fun y => G (u y)) z = G' (u z) * lap u z + G'' * gradInner u u z := by
    unfold lap gradInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => dir_dir_comp hu hG hG' _
  unfold heatOp
  rw [ht, hl]
  ring

end OpenProblems.QEDM094

/-!
# The differential inequality for the bounded variable

Let `u_t - Δu = a u^p` with `u > 0`, and let `φ` satisfy `φ_t - Δφ = -a`.  For
`Z = u^(1-p)/(p-1)`, `W = Z + (N - φ)` and `V = ((p-1) W)^(-1/(p-1))`, the
oscillating term cancels and
`V_t - ΔV ≥ p |∇φ|² V^(2p-1) - 2 ∇(V^p) · ∇φ` wherever `φ ≤ N`.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

/-- The variable `Z = u^(1-p)/(p-1)` as a function of `u`. -/
noncomputable def powerVar (p y : ℝ) : ℝ := y ^ (1 - p) / (p - 1)

/-- `powerVar` is positive. -/
theorem powerVar_pos {p y : ℝ} (hp : 1 < p) (hy : 0 < y) : 0 < powerVar p y :=
  div_pos (Real.rpow_pos_of_pos hy _) (sub_pos.mpr hp)

/-- The derivative of `powerVar` is `-y^(-p)`. -/
theorem hasDerivAt_powerVar {p y : ℝ} (hp : 1 < p) (hy : 0 < y) :
    HasDerivAt (powerVar p) (-(y ^ (-p))) y := by
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have h := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hy.ne')).div_const (p - 1)
  refine h.congr_deriv ?_
  have he : 1 - p - 1 = -p := by ring
  rw [he]
  field_simp
  ring

/-- The second derivative of `powerVar` is `p y^(-p-1)`. -/
theorem hasDerivAt_powerVar_deriv {p y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x : ℝ => -(x ^ (-p))) (p * y ^ (-p - 1)) y := by
  refine (Real.hasDerivAt_rpow_const (p := -p) (Or.inl hy.ne')).fun_neg.congr_deriv ?_
  ring

/-- The second derivative of `boundedVar` is `p V^(2p-1)`. -/
theorem hasDerivAt_boundedVar_deriv {p W : ℝ} (hp : 1 < p) (hW : 0 < W) :
    HasDerivAt (fun x => -(boundedVar p x ^ p)) (p * boundedVar p W ^ (2 * p - 1)) W := by
  have hV := boundedVar_pos hp hW
  have h := ((hasDerivAt_boundedVar hp hW).rpow_const (p := p) (Or.inl hV.ne')).fun_neg
  refine h.congr_deriv ?_
  have he : boundedVar p W ^ (2 * p - 1) = boundedVar p W ^ p * boundedVar p W ^ (p - 1) := by
    rw [← Real.rpow_add hV]
    congr 1
    ring
  rw [he]
  ring

variable {d : ℕ} {u φ : Rd d × ℝ → ℝ} {z : Rd d × ℝ} {p a N : ℝ}

/-- The differential inequality for the bounded variable. -/
theorem heatOp_boundedVar_ge (hp : 1 < p) (hu : ContDiffAt ℝ 2 u z) (hpos : 0 < u z)
    (hφ : ContDiffAt ℝ 2 φ z) (hN : φ z ≤ N) (hPu : heatOp u z = a * u z ^ p)
    (hPφ : heatOp φ z = -a) :
    let V : Rd d × ℝ → ℝ := fun y => boundedVar p (powerVar p (u y) + (N - φ y))
    p * gradInner φ φ z * V z ^ (2 * p - 1) - 2 * gradInner (fun y => V y ^ p) φ z
      ≤ heatOp V z := by
  intro V
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let Z : Rd d × ℝ → ℝ := fun y => powerVar p (u y)
  let D : Rd d × ℝ → ℝ := fun y => N - φ y
  let W : Rd d × ℝ → ℝ := fun y => Z y + D y
  have hZpos : 0 < Z z := powerVar_pos hp hpos
  have hZW : Z z ≤ W z := le_add_of_nonneg_right (sub_nonneg.mpr hN)
  have hWpos : 0 < W z := hZpos.trans_le hZW
  have hVpos : 0 < V z := boundedVar_pos hp hWpos
  -- regularity
  have hZ : ContDiffAt ℝ 2 Z z :=
    (hu.rpow_const_of_ne hpos.ne').div_const _
  have hD : ContDiffAt ℝ 2 D z := contDiffAt_const.sub hφ
  have hW : ContDiffAt ℝ 2 W z := hZ.add hD
  have hu1 : DifferentiableAt ℝ u z := hu.differentiableAt (by norm_num)
  have hφ1 : DifferentiableAt ℝ φ z := hφ.differentiableAt (by norm_num)
  have hZ1 : DifferentiableAt ℝ Z z := hZ.differentiableAt (by norm_num)
  have hD1 : DifferentiableAt ℝ D z := hD.differentiableAt (by norm_num)
  have hW1 : DifferentiableAt ℝ W z := hW.differentiableAt (by norm_num)
  -- first derivatives
  have hdZ : ∀ e, fderiv ℝ Z z e = -(u z ^ (-p)) * fderiv ℝ u z e := fun e =>
    dir_comp hu1 (hasDerivAt_powerVar hp hpos) e
  have hlin : ∀ y : ℝ, HasDerivAt (fun x => N - x) (-1) y := fun y => by
    simpa using (hasDerivAt_id y).const_sub N
  have hdD : ∀ e, fderiv ℝ D z e = -fderiv ℝ φ z e := fun e => by
    rw [dir_comp (G := fun x => N - x) hφ1 (hlin _) e, neg_one_mul]
  have hdW : ∀ e, fderiv ℝ W z e = fderiv ℝ Z z e - fderiv ℝ φ z e := fun e => by
    rw [dir_add hZ1 hD1 e, hdD]
    ring
  -- the heat operator of `Z`, `D` and `W`
  have hPZ : heatOp Z z
      = -(u z ^ (-p)) * (a * u z ^ p) - p * u z ^ (-p - 1) * gradInner u u z := by
    have hev : ∀ᶠ y in 𝓝 (u z), HasDerivAt (powerVar p) (-(y ^ (-p))) y :=
      (lt_mem_nhds hpos).mono fun y hy => hasDerivAt_powerVar hp hy
    rw [← hPu]
    exact heatOp_comp hu hev (hasDerivAt_powerVar_deriv hpos)
  have hPD : heatOp D z = a := by
    have h := heatOp_comp (G := fun x => N - x) (G' := fun _ => -1) hφ
      (Eventually.of_forall hlin) (hasDerivAt_const _ _)
    rw [h, hPφ]
    ring
  have hgradZ : gradInner Z Z z = (u z ^ (-p)) ^ 2 * gradInner u u z := by
    unfold gradInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdZ]
    ring
  have hcancel : u z ^ (-p) * u z ^ p = 1 := by
    rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
  have hcoef : u z ^ (-p - 1) * ((p - 1) * Z z) = (u z ^ (-p)) ^ 2 := by
    have h1 : (p - 1) * Z z = u z ^ (1 - p) := mul_div_cancel₀ _ hp1.ne'
    rw [h1, sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    ring
  have hPW : (p - 1) * Z z * heatOp W z = -(p * gradInner Z Z z) := by
    rw [heatOp_add hZ hD, hPZ, hPD, hgradZ, ← hcoef]
    linear_combination (-(p - 1) * Z z * a) * hcancel
  -- the heat operator of `V`
  have hPV : heatOp V z = -(V z ^ p) * heatOp W z
      - p * V z ^ (2 * p - 1) * gradInner W W z := by
    have hev : ∀ᶠ y in 𝓝 (W z), HasDerivAt (boundedVar p) (-(boundedVar p y ^ p)) y :=
      (lt_mem_nhds hWpos).mono fun y hy => hasDerivAt_boundedVar hp hy
    exact heatOp_comp hW hev (hasDerivAt_boundedVar_deriv hp hWpos)
  have hVp : V z ^ p = V z ^ (2 * p - 1) * ((p - 1) * W z) := by
    have h1 : V z ^ (p - 1) = ((p - 1) * W z)⁻¹ := boundedVar_rpow_sub_one hp hWpos
    have h2 : V z ^ (2 * p - 1) = V z ^ p * V z ^ (p - 1) := by
      rw [← Real.rpow_add hVpos]
      congr 1
      ring
    rw [h2, h1, mul_assoc, inv_mul_cancel₀ (mul_pos hp1 hWpos).ne', mul_one]
  have hmain : heatOp V z
      = p * V z ^ (2 * p - 1) * (W z / Z z * gradInner Z Z z - gradInner W W z) := by
    have hPW' : heatOp W z = -(p * gradInner Z Z z) / ((p - 1) * Z z) := by
      rw [eq_div_iff (mul_pos hp1 hZpos).ne', ← hPW]
      ring
    rw [hPV, hPW', hVp]
    field_simp
  -- gradient identities
  have hdVp : ∀ e, fderiv ℝ (fun y => V y ^ p) z e
      = -(p * V z ^ (2 * p - 1)) * fderiv ℝ W z e := fun e => by
    have h := (hasDerivAt_boundedVar_deriv hp hWpos).fun_neg
    simp only [neg_neg] at h
    exact dir_comp (G := fun x => boundedVar p x ^ p) hW1 h e
  have hgradV : gradInner (fun y => V y ^ p) φ z
      = -(p * V z ^ (2 * p - 1)) * gradInner W φ z := by
    unfold gradInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdVp]
    ring
  have hsquare : gradInner Z Z z - gradInner W W z
      = gradInner φ φ z + 2 * gradInner W φ z := by
    unfold gradInner
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdW]
    ring
  have hnonneg : 0 ≤ gradInner Z Z z :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (fderiv ℝ Z z (spaceDir i))
  have hstep := sign_step (B := gradInner W W z) (zero_le_one.trans hp.le)
    (Real.rpow_pos_of_pos hVpos (2 * p - 1)).le hZpos hZW hnonneg
  rw [hmain, hgradV]
  refine le_trans (le_of_eq ?_) hstep
  rw [hsquare]
  ring

end OpenProblems.QEDM094

/-!
# The corrected variable

Let `s = (p-1)/2`, `q = 2p-1` and
`Y = V - 2 φ V^p - V^(1+s) + ψ V^q`.  If `V` satisfies the inequality of
`heatOp_boundedVar_ge` and is small, then
`Y_t - ΔY ≥ 2 div(V^p ∇φ) + (p c / 2) V^q`, where `Δφ = a` and
`Δψ = p (|∇φ|² - c)`.  In the variable `x = V^s` all the error terms are integer
powers of `x`.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

/-- Finitely many linear smallness conditions hold for all small `x`. -/
theorem exists_small {C₁ C₂ C₄ e m : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (h₄ : 0 ≤ C₄)
    (he : 0 < e) (hm : 0 < m) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ ∀ x, 0 < x → x ≤ x₀ →
      C₁ * x ≤ 1 ∧ C₂ * x ≤ e ∧ C₄ * x ≤ m := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 + C₁ + C₂ / e + C₄ / m := ⟨_, rfl⟩
  have hD2 : 0 ≤ C₂ / e := div_nonneg h₂ he.le
  have hD4 : 0 ≤ C₄ / m := div_nonneg h₄ hm.le
  have hDpos : 0 < D := by linarith
  refine ⟨1 / D, one_div_pos.mpr hDpos, (div_le_one hDpos).mpr (by linarith), ?_⟩
  intro x hx hxD
  have hDx : D * x ≤ 1 := by
    rw [le_div_iff₀ hDpos] at hxD
    linarith
  have hscale : ∀ C : ℝ, C ≤ D → C * x ≤ 1 := fun C hC =>
    (mul_le_mul_of_nonneg_right hC hx.le).trans hDx
  refine ⟨hscale C₁ (by linarith), ?_, ?_⟩
  · have h := hscale (C₂ / e) (by linarith)
    rwa [div_mul_eq_mul_div, div_le_one he] at h
  · have h := hscale (C₄ / m) (by linarith)
    rwa [div_mul_eq_mul_div, div_le_one hm] at h

/-- A bound for a product with a bounded factor. -/
theorem abs_mul_mul_le {B K t y : ℝ} (hK : 0 ≤ K) (ht : 0 ≤ t) (hy : |y| ≤ B) :
    |K * y * t| ≤ K * B * t := by
  rw [abs_mul, abs_mul, abs_of_nonneg hK, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hK) ht

/-- For `0 < x ≤ 1` and nonnegative coefficients, the polynomial
`-K φ x² - L x + R ψ x⁴` is at most `(K B + L + R B) x` in absolute value. -/
theorem abs_poly_le {B K L R x φ ψ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hx : 0 < x) (hx1 : x ≤ 1) (hφ : |φ| ≤ B) (hψ : |ψ| ≤ B) :
    |-(K * φ * x ^ 2) - L * x + R * ψ * x ^ 4| ≤ (K * B + L + R * B) * x := by
  have h1 := abs_le.mp (abs_mul_mul_le hK (sq_nonneg x) hφ)
  have h2 := abs_le.mp (abs_mul_mul_le hR (pow_nonneg hx.le 4) hψ)
  have h3 : K * B * x ^ 2 ≤ K * B * x :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx1 two_ne_zero) (mul_nonneg hK hB)
  have h4 : R * B * x ^ 4 ≤ R * B * x :=
    mul_le_mul_of_nonneg_left (pow_le_of_le_one hx.le hx1 four_ne_zero) (mul_nonneg hR hB)
  have h5 : 0 ≤ L * x := mul_nonneg hL hx.le
  rw [abs_le]
  constructor <;> linarith

/-- If `(K B + R B) x ≤ e`, then `K φ x² + 2 e x - R ψ x⁴ ≥ e x`. -/
theorem poly_ge {B K R e x φ ψ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hx : 0 < x) (hx1 : x ≤ 1) (hφ : |φ| ≤ B) (hψ : |ψ| ≤ B)
    (hsmall : (K * B + R * B) * x ≤ e) :
    e * x ≤ -(-(K * φ * x ^ 2) - 2 * e * x + R * ψ * x ^ 4) := by
  have h1 := abs_le.mp (abs_mul_mul_le hK (sq_nonneg x) hφ)
  have h2 := abs_le.mp (abs_mul_mul_le hR (pow_nonneg hx.le 4) hψ)
  have h3 : R * B * x ^ 4 ≤ R * B * x ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 (by norm_num))
      (mul_nonneg hR hB)
  have h4 := mul_le_mul_of_nonneg_right hsmall hx.le
  have h5 : (K * B + R * B) * x * x = K * B * x ^ 2 + R * B * x ^ 2 := by ring
  rw [h5] at h4
  linarith

/-- The zeroth-order error. -/
theorem zero_order_error {p A B C x h y : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hAB : A ≤ B ^ 2) (hC : 0 ≤ C * x) (hh : -(C * x) ≤ h) (hy : 0 ≤ y) :
    -(p * B ^ 2 * C * x * y) ≤ p * A * y * h := by
  have h1 : 0 ≤ p * A * y := mul_nonneg (mul_nonneg hp hA) hy
  have h2 : p * A * y ≤ p * B ^ 2 * y :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hp) hy
  have h3 := mul_le_mul_of_nonneg_left hh h1
  have h4 := mul_le_mul_of_nonneg_right h2 hC
  linarith

/-- The error linear in the gradient. -/
theorem linear_error {p q B C g x X Y h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hB : 0 ≤ B)
    (hg : 0 ≤ g) (hx : 0 < x) (hx1 : x ≤ 1) (hX : |X| ≤ B * g) (hY : |Y| ≤ B * g)
    (hh : |h| ≤ C * x) :
    -((2 * p * B * C + 2 * q * B) * x ^ 3 * g)
      ≤ -(2 * p * x ^ 2 * X * h) - 2 * q * x ^ 4 * Y := by
  have hBg : 0 ≤ B * g := mul_nonneg hB hg
  have h1 : X * h ≤ B * g * (C * x) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hX hh (abs_nonneg _) hBg
  have h2 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (mul_nonneg zero_le_two hp) (sq_nonneg x))
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self Y).trans hY)
    (mul_nonneg (mul_nonneg zero_le_two hq) (pow_nonneg hx.le 4))
  have h4 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hx.le hx1 (by norm_num : 3 ≤ 4))
    (mul_nonneg (mul_nonneg zero_le_two hq) hBg)
  linarith

/-- Completing the square absorbs the linear error. -/
theorem absorb_linear {C e g v x : ℝ} (he : 0 < e) (hv : 0 < v) (hx : 0 < x) :
    C * x ^ 3 * g ≤ e * x / v * g ^ 2 + C ^ 2 / (4 * e) * x * (v * x ^ 4) := by
  have h1 : 0 ≤ x / (4 * e * v) * (2 * e * g - C * x ^ 2 * v) ^ 2 :=
    mul_nonneg (div_nonneg hx.le (by positivity)) (sq_nonneg _)
  have h2 : x / (4 * e * v) * (2 * e * g - C * x ^ 2 * v) ^ 2
      = e * x / v * g ^ 2 + C ^ 2 / (4 * e) * x * (v * x ^ 4) - C * x ^ 3 * g := by
    field_simp
    ring
  linarith

/-- The real inequality behind the estimate.  Here `x = V^s`, `v = V`,
`g = |∇V|`, `X = ∇φ · ∇V`, `Y = ∇ψ · ∇V` and `A = |∇φ|²`. -/
theorem exists_small_remainder {p c B : ℝ} (hp : 1 < p) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ ∀ x v g X Y φ ψ A : ℝ, 0 < x → x ≤ x₀ → 0 < v →
      0 ≤ g → |X| ≤ B * g → |Y| ≤ B * g → |φ| ≤ B → |ψ| ≤ B → 0 ≤ A → A ≤ B ^ 2 →
      ∀ h k : ℝ,
        h = -(2 * p * φ * x ^ 2) - (1 + (p - 1) / 2) * x + (2 * p - 1) * ψ * x ^ 4 →
        k = -(2 * p * (p - 1) * φ * x ^ 2) - (p - 1) / 2 * (1 + (p - 1) / 2) * x
          + (2 * p - 1) * (2 * p - 2) * ψ * x ^ 4 →
        0 ≤ 1 + h ∧
        0 ≤ p * A * (v * x ^ 4) * h - 2 * p * x ^ 2 * X * h - k / v * g ^ 2
          + p * c / 2 * (v * x ^ 4) - 2 * (2 * p - 1) * x ^ 4 * Y := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 0 < 2 * p - 1 := by linarith
  have hq2 : 0 < 2 * p - 2 := by linarith
  have hK : 0 ≤ 2 * p * (p - 1) := by positivity
  have hR : 0 ≤ (2 * p - 1) * (2 * p - 2) := by positivity
  have hL : 0 ≤ 1 + (p - 1) / 2 := by positivity
  have hpc : 0 < p * c / 2 := by positivity
  -- the constants
  obtain ⟨e, he, hedef⟩ : ∃ e : ℝ, 0 < e ∧ (p - 1) / 2 * (1 + (p - 1) / 2) = 2 * e :=
    ⟨(p - 1) / 2 * (1 + (p - 1) / 2) / 2, by positivity, by ring⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ : ∃ C : ℝ, 0 ≤ C ∧
      C = 2 * p * B + (1 + (p - 1) / 2) + (2 * p - 1) * B := ⟨_, by positivity, rfl⟩
  obtain ⟨C₂, hC₂0, hC₂⟩ : ∃ C : ℝ, 0 ≤ C ∧
      C = 2 * p * (p - 1) * B + (2 * p - 1) * (2 * p - 2) * B := ⟨_, by positivity, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C : ℝ, C = 2 * p * B * C₁ + 2 * (2 * p - 1) * B := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄0, hC₄⟩ : ∃ C : ℝ, 0 ≤ C ∧
      C = p * B ^ 2 * C₁ + C₃ ^ 2 / (4 * e) := ⟨_, by positivity, rfl⟩
  obtain ⟨x₀, hx₀, hx₀1, hsmall⟩ := exists_small hC₁0 hC₂0 hC₄0 he hpc
  refine ⟨x₀, hx₀, hx₀1, ?_⟩
  intro x v g X Y φ ψ A hx hxx₀ hv hg hX hY hφ hψ hA hAB h k hh hk
  obtain ⟨hs₁, hs₂, hs₄⟩ := hsmall x hx hxx₀
  have hx1 : x ≤ 1 := hxx₀.trans hx₀1
  have hy : 0 ≤ v * x ^ 4 := mul_nonneg hv.le (pow_nonneg hx.le 4)
  have hh1 : |h| ≤ C₁ * x := by
    rw [hh, hC₁]
    exact abs_poly_le hB (by positivity) hL hq.le hx hx1 hφ hψ
  have hh2 := (abs_le.mp hh1).1
  refine ⟨by linarith, ?_⟩
  have hk1 : e * x ≤ -k := by
    rw [hC₂] at hs₂
    rw [hk, hedef]
    exact poly_ge hB hK hR hx hx1 hφ hψ hs₂
  have hk2 : e * x / v * g ^ 2 ≤ -(k / v * g ^ 2) := by
    have h1 : e * x / v * g ^ 2 ≤ -k / v * g ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk1 hv.le) (sq_nonneg g)
    rwa [neg_div, neg_mul] at h1
  have hzero := zero_order_error hp0.le hA hAB (mul_nonneg hC₁0 hx.le) hh2 hy
  have hlin := linear_error hp0.le hq.le hB hg hx hx1 hX hY hh1
  rw [← hC₃] at hlin
  have hsquare := absorb_linear (C := C₃) (g := g) he hv hx
  have hfinal := mul_le_mul_of_nonneg_right hs₄ hy
  have hsplit : C₄ * x * (v * x ^ 4) = p * B ^ 2 * C₁ * x * (v * x ^ 4)
      + C₃ ^ 2 / (4 * e) * x * (v * x ^ 4) := by
    rw [hC₄]
    ring
  linarith

variable {d : ℕ}

/-- The Cauchy-Schwarz inequality for `gradInner`. -/
theorem abs_gradInner_le {u v : Rd d × ℝ → ℝ} {z : Rd d × ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : gradInner u u z ≤ B ^ 2) : |gradInner u v z| ≤ B * √(gradInner v v z) := by
  have hcs : gradInner u v z ^ 2 ≤ gradInner u u z * gradInner v v z := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => fderiv ℝ u z (spaceDir i)) (fun i => fderiv ℝ v z (spaceDir i))
    simpa only [gradInner, sq] using h
  have hv : 0 ≤ gradInner v v z :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (fderiv ℝ v z (spaceDir i))
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hB (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hv]
  exact hcs.trans (mul_le_mul_of_nonneg_right hu hv)

/-- The corrected variable `V - 2 φ V^p - V^(1+s) + ψ V^(2p-1)`, `s = (p-1)/2`. -/
noncomputable def corrected (p : ℝ) (φ ψ V : Rd d × ℝ → ℝ) (z : Rd d × ℝ) : ℝ :=
  V z + φ z * (-2 * V z ^ p) + -(V z ^ (1 + (p - 1) / 2)) + ψ z * V z ^ (2 * p - 1)

/-- The heat operator of a power. -/
theorem heatOp_rpow {V : Rd d × ℝ → ℝ} {z : Rd d × ℝ} (hV : ContDiffAt ℝ 2 V z)
    (hpos : 0 < V z) (K r : ℝ) :
    heatOp (fun y => K * V y ^ r) z
      = K * (r * V z ^ (r - 1) * heatOp V z
        - r * (r - 1) * V z ^ (r - 2) * gradInner V V z) := by
  have h1 : ∀ᶠ y in 𝓝 (V z),
      HasDerivAt (fun x : ℝ => K * x ^ r) (K * (r * y ^ (r - 1))) y :=
    (lt_mem_nhds hpos).mono fun y hy =>
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul K
  have h2 : HasDerivAt (fun x : ℝ => K * (r * x ^ (r - 1)))
      (K * (r * ((r - 1) * V z ^ (r - 1 - 1)))) (V z) :=
    ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul r).const_mul K
  rw [heatOp_comp hV h1 h2, show r - 1 - 1 = r - 2 by ring]
  ring

/-- The gradient of a power paired with another gradient. -/
theorem gradInner_rpow {V φ : Rd d × ℝ → ℝ} {z : Rd d × ℝ} (hV : ContDiffAt ℝ 2 V z)
    (hpos : 0 < V z) (K r : ℝ) :
    gradInner φ (fun y => K * V y ^ r) z = K * (r * V z ^ (r - 1)) * gradInner φ V z := by
  unfold gradInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dir_comp (G := fun x : ℝ => K * x ^ r) (hV.differentiableAt (by norm_num))
    ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).const_mul K)]
  ring

/-- The differential inequality for the corrected variable. -/
theorem exists_heatOp_corrector_ge {p c B : ℝ} (hp : 1 < p) (hc : 0 < c) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (φ ψ V : Rd d × ℝ → ℝ) (z : Rd d × ℝ) (a : ℝ),
      ContDiffAt ℝ 2 φ z → ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 V z →
      0 < V z → V z ≤ δ → |φ z| ≤ B → |ψ z| ≤ B →
      gradInner φ φ z ≤ B ^ 2 → gradInner ψ ψ z ≤ B ^ 2 →
      heatOp φ z = -a → heatOp ψ z = -(p * (gradInner φ φ z - c)) →
      p * gradInner φ φ z * V z ^ (2 * p - 1) - 2 * gradInner (fun y => V y ^ p) φ z
        ≤ heatOp V z →
      2 * (gradInner (fun y => V y ^ p) φ z + a * V z ^ p) + p * c / 2 * V z ^ (2 * p - 1)
        ≤ heatOp (corrected p φ ψ V) z := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hs : 0 < (p - 1) / 2 := by positivity
  obtain ⟨x₀, hx₀, -, hrem⟩ := exists_small_remainder hp hc hB
  refine ⟨x₀ ^ (1 / ((p - 1) / 2)), Real.rpow_pos_of_pos hx₀ _, ?_⟩
  intro d φ ψ V z a hφ hψ hV hpos hδ hφB hψB hgφ hgψ hPφ hPψ hPV
  -- the small variable and the powers of `V`
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = V z ^ ((p - 1) / 2) := ⟨_, rfl⟩
  have hx : 0 < x := by rw [hxdef]; exact Real.rpow_pos_of_pos hpos _
  have hxx₀ : x ≤ x₀ := by
    have h := Real.rpow_le_rpow hpos.le hδ hs.le
    rwa [← Real.rpow_mul hx₀.le, one_div_mul_cancel hs.ne', Real.rpow_one, ← hxdef] at h
  have hxpow : ∀ n : ℕ, x ^ n = V z ^ ((p - 1) / 2 * n) := fun n => by
    rw [hxdef, Real.rpow_mul hpos.le, Real.rpow_natCast]
  have hmulV : ∀ r : ℝ, V z ^ (r - 1) * V z = V z ^ r := fun r => by
    rw [Real.rpow_sub_one hpos.ne', div_mul_cancel₀ _ hpos.ne']
  have e1 : V z ^ (p - 1) = x ^ 2 := by
    rw [hxpow]; congr 1; push_cast; ring
  have e2 : V z ^ (2 * p - 1 - 1) = x ^ 4 := by
    rw [hxpow]; congr 1; push_cast; ring
  have e3 : V z ^ (1 + (p - 1) / 2 - 1) = x := by
    rw [hxdef]; congr 1; ring
  have hdivV : ∀ r : ℝ, V z ^ (r - 2) = V z ^ (r - 1) / V z := fun r => by
    rw [← Real.rpow_sub_one hpos.ne']; congr 1; ring
  have e4 : V z ^ (2 * p - 1) = V z * x ^ 4 := by
    rw [← hmulV, e2, mul_comm]
  -- the heat operator of the four terms
  have hVr : ∀ r : ℝ, ContDiffAt ℝ 2 (fun y => V y ^ r) z := fun r =>
    hV.rpow_const_of_ne hpos.ne'
  have hT2 : ContDiffAt ℝ 2 (fun y => -2 * V y ^ p) z := contDiffAt_const.mul (hVr p)
  have hT3 : ContDiffAt ℝ 2 (fun y => -(V y ^ (1 + (p - 1) / 2))) z := (hVr _).neg
  have hP2 := heatOp_mul hφ hT2
  rw [heatOp_rpow hV hpos, gradInner_rpow hV hpos, hPφ, hdivV, e1] at hP2
  have hP3 : heatOp (fun y => -(V y ^ (1 + (p - 1) / 2))) z
      = -1 * ((1 + (p - 1) / 2) * x * heatOp V z
        - (1 + (p - 1) / 2) * (1 + (p - 1) / 2 - 1) * (x / V z) * gradInner V V z) := by
    have h := heatOp_rpow hV hpos (-1) (1 + (p - 1) / 2)
    rw [hdivV, e3] at h
    simpa only [neg_one_mul] using h
  have hP4 := heatOp_mul hψ (hVr (2 * p - 1))
  have h4a := heatOp_rpow hV hpos 1 (2 * p - 1)
  have h4b := gradInner_rpow (φ := ψ) hV hpos 1 (2 * p - 1)
  simp only [one_mul] at h4a h4b
  rw [h4a, h4b, hPψ, hdivV, e2] at hP4
  have hsum : heatOp (corrected p φ ψ V) z
      = heatOp V z + heatOp (fun y => φ y * (-2 * V y ^ p)) z
        + heatOp (fun y => -(V y ^ (1 + (p - 1) / 2))) z
        + heatOp (fun y => ψ y * V y ^ (2 * p - 1)) z := by
    have h12 := hV.add (hφ.mul hT2)
    unfold corrected
    rw [heatOp_add (h12.add hT3) (hψ.mul (hVr (2 * p - 1))), heatOp_add h12 hT3,
      heatOp_add hV (hφ.mul hT2)]
  -- gradient terms
  have hgV : gradInner (fun y => V y ^ p) φ z = p * x ^ 2 * gradInner φ V z := by
    have h := gradInner_rpow (φ := φ) hV hpos 1 p
    simp only [one_mul] at h
    rw [e1] at h
    rw [← h]
    unfold gradInner
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hVV : 0 ≤ gradInner V V z :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (fderiv ℝ V z (spaceDir i))
  have hφφ : 0 ≤ gradInner φ φ z :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (fderiv ℝ φ z (spaceDir i))
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = -(2 * p * φ z * x ^ 2) - (1 + (p - 1) / 2) * x
    + (2 * p - 1) * ψ z * x ^ 4 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = -(2 * p * (p - 1) * φ z * x ^ 2)
    - (p - 1) / 2 * (1 + (p - 1) / 2) * x
    + (2 * p - 1) * (2 * p - 2) * ψ z * x ^ 4 := ⟨_, rfl⟩
  obtain ⟨hh0, hrem'⟩ := hrem x (V z) (√(gradInner V V z)) (gradInner φ V z) (gradInner ψ V z)
    (φ z) (ψ z) (gradInner φ φ z) hx hxx₀ hpos (Real.sqrt_nonneg _)
    (abs_gradInner_le hB hgφ) (abs_gradInner_le hB hgψ) hφB hψB hφφ hgφ h k hh hk
  rw [Real.sq_sqrt hVV] at hrem'
  -- use the inequality for `V`
  rw [hgV, e4] at hPV
  have hmul := mul_le_mul_of_nonneg_left hPV hh0
  have hformula : heatOp (corrected p φ ψ V) z
      = (1 + h) * heatOp V z - k / V z * gradInner V V z + 2 * a * V z ^ p
        + 4 * p * x ^ 2 * gradInner φ V z
        - p * (gradInner φ φ z - c) * (V z * x ^ 4)
        - 2 * (2 * p - 1) * x ^ 4 * gradInner ψ V z := by
    rw [hsum, hP2, hP3, hP4, e4, hh, hk]
    field_simp
    ring
  rw [hformula, hgV, e4]
  linarith

end OpenProblems.QEDM094

/-!
# A minimum principle on `ℝ^d × [0,T]`

A function that is bounded below on a strip, nonnegative at time zero, and
satisfies `w_t - Δw ≥ K w` wherever it is negative is nonnegative.  The proof
minimizes the quotient of `w` by `e^(λt) (1 + |x|²)`.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

/-- Second derivative test at a local minimum, with explicit derivatives. -/
theorem second_deriv_nonneg_of_isLocalMin {f f' : ℝ → ℝ} {f'' : ℝ}
    (hf : ∀ᶠ s in 𝓝 0, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' f'' 0)
    (hmin : IsLocalMin f 0) : 0 ≤ f'' := by
  have hev : deriv f =ᶠ[𝓝 0] f' := hf.mono fun s hs => hs.deriv
  have h2 : deriv (deriv f) 0 = f'' := hev.deriv_eq.trans hf'.deriv
  by_contra hneg
  have hmax : IsLocalMax f 0 := isLocalMax_of_deriv_deriv_neg
    (by rw [h2]; exact not_le.mp hneg) hmin.deriv_eq_zero hf.self_of_nhds.continuousAt
  have hconst : f =ᶠ[𝓝 0] fun _ => f 0 :=
    eventuallyEq_of_isMinFilter_of_isMaxFilter hmin hmax
  have hzero : deriv f =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    refine hconst.deriv.trans (Eventually.of_forall fun s => ?_)
    exact deriv_const s _
  rw [← h2, hzero.deriv_eq, deriv_const] at hneg
  exact hneg le_rfl

/-- A function with a minimum over `[0,t₀]` at `t₀ > 0` has a nonpositive
derivative there. -/
theorem deriv_nonpos_of_min_right {f : ℝ → ℝ} {t₀ f' : ℝ} (ht₀ : 0 < t₀)
    (hf : HasDerivAt f f' t₀) (hmin : ∀ t ∈ Icc 0 t₀, f t₀ ≤ f t) : f' ≤ 0 := by
  have hseg : segment ℝ t₀ 0 ⊆ Icc 0 t₀ :=
    (convex_Icc 0 t₀).segment_subset (right_mem_Icc.2 ht₀.le) (left_mem_Icc.2 ht₀.le)
  have hm : IsLocalMinOn f (Icc 0 t₀) t₀ := (isMinOn_iff.2 hmin).localize
  have h := hm.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  simp only [zero_sub, map_neg, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul] at h
  nlinarith

/-- First and second derivatives of a `C²` function along a line. -/
theorem line_derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {z : E} (hw : ContDiffAt ℝ 2 w z) (v : E) :
    (∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun s : ℝ => w (z + s • v)) (fderiv ℝ w (z + s • v) v) s) ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ w (z + s • v) v)
        (fderiv ℝ (fun y => fderiv ℝ w y v) z v) 0 := by
  have hpath : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have hlim : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (hpath 0).continuousAt.tendsto
  constructor
  · have hev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ w y :=
      (hw.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
    filter_upwards [hlim.eventually hev] with s hs
    exact hs.hasFDerivAt.comp_hasDerivAt s (hpath s)
  · have hd : DifferentiableAt ℝ (fun y => fderiv ℝ w y v) z :=
      ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).clm_apply (differentiableAt_const v)
    have hd' : HasFDerivAt (fun y => fderiv ℝ w y v)
        (fderiv ℝ (fun y => fderiv ℝ w y v) z) (z + (0 : ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt 0 (hpath 0)

/-- Moving one coordinate changes `∑ xⱼ²` by `2 xᵢ s + s²`. -/
theorem sum_sq_add_single {d : ℕ} (x : Rd d) (i : Fin d) (s : ℝ) :
    ∑ j, (x + s • (Pi.single i (1 : ℝ) : Rd d)) j ^ 2
      = ∑ j, x j ^ 2 + (2 * x i * s + s ^ 2) := by
  have h : ∀ j, (x + s • (Pi.single i (1 : ℝ) : Rd d)) j ^ 2
      = x j ^ 2 + if j = i then 2 * x i * s + s ^ 2 else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one, if_true]
      ring
    · simp [hj]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Minimum principle on a strip. -/
theorem nonneg_of_supersolution {d : ℕ} {w : Rd d × ℝ → ℝ} {T K M : ℝ}
    (hC2 : ContDiffOn ℝ 2 w {z | 0 < z.2}) (hcont : ContinuousOn w {z | 0 ≤ z.2})
    (hbound : ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → -M ≤ w z)
    (hinit : ∀ x, 0 ≤ w (x, 0))
    (hsup : ∀ z : Rd d × ℝ, 0 < z.2 → z.2 ≤ T → w z < 0 →
      lap w z + K * w z ≤ dt w z) :
    ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → 0 ≤ w z := by
  intro z₁ hz₁0 hz₁T
  by_contra hneg
  rw [not_le] at hneg
  -- the weight and the quotient
  set l : ℝ := K + 2 * d + 1 with hl
  let ρ : Rd d × ℝ → ℝ := fun z => Real.exp (l * z.2) * (1 + ∑ j, z.1 j ^ 2)
  have hsq : ∀ x : Rd d, 0 ≤ ∑ j, x j ^ 2 := fun x =>
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hρ : ∀ z, 0 < ρ z := fun z =>
    mul_pos (Real.exp_pos _) (by linarith [hsq z.1])
  have hρc : Continuous ρ := by fun_prop
  let q : Rd d × ℝ → ℝ := fun z => w z / ρ z
  have hq₁ : q z₁ < 0 := div_neg_of_neg_of_pos hneg (hρ z₁)
  -- outside a large ball the quotient is above `q z₁`
  let c : ℝ := Real.exp (-(|l| * T))
  have hc : 0 < c := Real.exp_pos _
  have hexp : ∀ t, 0 ≤ t → t ≤ T → c ≤ Real.exp (l * t) := fun t ht0 htT => by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -(|l| * t) ≤ l * t := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le l) ht0
      linarith
    have h2 : |l| * t ≤ |l| * T := mul_le_mul_of_nonneg_left htT (abs_nonneg l)
    linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ, |M| / (c * -q z₁) < R := exists_gt _
  have hR0 : 0 < R := lt_of_le_of_lt
    (div_nonneg (abs_nonneg M) (mul_pos hc (neg_pos.mpr hq₁)).le) hR
  have hfar : ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → R < ∑ j, z.1 j ^ 2 →
      q z₁ < q z := fun z h0 hT hz => by
    have hM : |M| < R * (c * -q z₁) :=
      (div_lt_iff₀ (mul_pos hc (neg_pos.mpr hq₁))).mp hR
    have hρR : c * R ≤ ρ z :=
      mul_le_mul (hexp _ h0 hT) (by linarith) hR0.le (Real.exp_pos _).le
    rw [lt_div_iff₀ (hρ z)]
    have h1 : q z₁ * ρ z ≤ q z₁ * (c * R) := mul_le_mul_of_nonpos_left hρR hq₁.le
    have h2 := hbound z h0 hT
    have h3 := le_abs_self M
    nlinarith
  -- a minimum point of the quotient
  let S : Set (Rd d × ℝ) := Metric.closedBall 0 (R + 1) ×ˢ Icc 0 T
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  have hmem : ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → ∑ j, z.1 j ^ 2 ≤ R → z ∈ S :=
    fun z h0 hT hz => by
      refine ⟨?_, h0, hT⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      intro j
      have hj : z.1 j ^ 2 ≤ R :=
        (Finset.single_le_sum (f := fun j => z.1 j ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans hz
      rw [Real.norm_eq_abs]
      exact abs_le_of_sq_le_sq (by nlinarith) (by linarith)
  have hz₁S : z₁ ∈ S := hmem z₁ hz₁0 hz₁T
    (not_lt.mp fun h => lt_irrefl _ (hfar z₁ hz₁0 hz₁T h))
  have hqc : ContinuousOn q S :=
    (hcont.mono fun z hz => hz.2.1).div hρc.continuousOn fun z _ => (hρ z).ne'
  obtain ⟨z₀, hz₀S, hz₀⟩ := hS.exists_isMinOn ⟨z₁, hz₁S⟩ hqc
  have hq₀ : q z₀ < 0 := (hz₀ hz₁S).trans_lt hq₁
  have hglobal : ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → q z₀ * ρ z ≤ w z :=
    fun z h0 hT => by
      rw [← le_div_iff₀ (hρ z)]
      rcases le_or_gt (∑ j, z.1 j ^ 2) R with h | h
      · exact hz₀ (hmem z h0 hT h)
      · exact (hz₀ hz₁S).trans (hfar z h0 hT h).le
  have hw₀ : w z₀ = q z₀ * ρ z₀ := (div_mul_cancel₀ _ (hρ z₀).ne').symm
  have hw₀neg : w z₀ < 0 := by
    rw [hw₀]
    exact mul_neg_of_neg_of_pos hq₀ (hρ z₀)
  obtain ⟨x₀, t₀⟩ := z₀
  have ht₀T : t₀ ≤ T := hz₀S.2.2
  have ht₀ : 0 < t₀ := by
    refine lt_of_le_of_ne hz₀S.2.1 fun h => ?_
    subst h
    exact absurd (hinit x₀) (not_le.mpr hw₀neg)
  have hopen : IsOpen {z : Rd d × ℝ | 0 < z.2} := isOpen_lt continuous_const continuous_snd
  have hat : ContDiffAt ℝ 2 w (x₀, t₀) := hC2.contDiffAt (hopen.mem_nhds ht₀)
  set Q : ℝ := q (x₀, t₀) with hQ
  set A : ℝ := Real.exp (l * t₀) with hA
  have hApos : 0 < A := Real.exp_pos _
  -- time derivative at the minimum point
  have htime : dt w (x₀, t₀) ≤ Q * (l * A * (1 + ∑ j, x₀ j ^ 2)) := by
    have hline : HasDerivAt (fun t : ℝ => w (x₀, t)) (dt w (x₀, t₀)) t₀ :=
      (hat.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀))
    have hexp' : HasDerivAt (fun t : ℝ => Real.exp (l * t)) (A * l) t₀ := by
      simpa using ((hasDerivAt_id t₀).const_mul l).exp
    have hdiff := hline.sub ((hexp'.mul_const (1 + ∑ j, x₀ j ^ 2)).const_mul Q)
    have h := deriv_nonpos_of_min_right ht₀ hdiff fun t ht => by
      have h1 := hglobal (x₀, t) ht.1 (ht.2.trans ht₀T)
      have h2 : w (x₀, t₀) - Q * (Real.exp (l * t₀) * (1 + ∑ j, x₀ j ^ 2)) = 0 :=
        sub_eq_zero.mpr hw₀
      simp only [Pi.sub_apply]
      rw [h2]
      exact sub_nonneg.mpr h1
    linarith
  -- second spatial derivatives at the minimum point
  have hspace : ∀ i : Fin d, Q * (2 * A) ≤
      fderiv ℝ (fun y : Rd d × ℝ => fderiv ℝ w y ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)))
        (x₀, t₀) ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)) := by
    intro i
    obtain ⟨h1, h2⟩ := line_derivs hat ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ))
    have hpoly : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => Q * (A * (1 + (∑ j, x₀ j ^ 2 + (2 * x₀ i * s + s ^ 2)))))
        (Q * (A * (2 * x₀ i + 2 * s))) s := fun s => by
      have h := ((((((hasDerivAt_id s).const_mul (2 * x₀ i)).add
        ((hasDerivAt_id s).pow 2)).const_add (∑ j, x₀ j ^ 2)).const_add 1).const_mul
          A).const_mul Q
      refine h.congr_deriv ?_
      simp
    have hpoly' : HasDerivAt (fun s : ℝ => Q * (A * (2 * x₀ i + 2 * s)))
        (Q * (A * 2)) 0 := by
      have h := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add
        (2 * x₀ i)).const_mul A).const_mul Q
      refine h.congr_deriv ?_
      simp
    have h := second_deriv_nonneg_of_isLocalMin
      (h1.mono fun s hs => hs.sub (hpoly s)) (h2.sub hpoly')
      (Eventually.of_forall fun s => by
        have h3 := hglobal ((x₀, t₀) + s • ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)))
          (by simpa using ht₀.le) (by simpa using ht₀T)
        have h4 : ρ ((x₀, t₀) + s • ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)))
            = A * (1 + (∑ j, x₀ j ^ 2 + (2 * x₀ i * s + s ^ 2))) := by
          simp only [ρ, Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.fst_add,
            Prod.smul_fst, sum_sq_add_single, hA]
        have h5 : w ((x₀, t₀) + (0 : ℝ) • ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)))
            = Q * (A * (1 + (∑ j, x₀ j ^ 2 + (2 * x₀ i * 0 + 0 ^ 2)))) := by
          simpa [ρ, hA] using hw₀
        rw [h4] at h3
        simp only [Pi.sub_apply]
        rw [h5, sub_self]
        exact sub_nonneg.mpr h3)
    linarith
  have hlap : d * (Q * (2 * A)) ≤ lap w (x₀, t₀) := by
    have h := Finset.sum_le_sum fun (i : Fin d) (_ : i ∈ Finset.univ) => hspace i
    simpa [lap] using h
  -- the differential inequality gives a contradiction
  have hpde := hsup (x₀, t₀) ht₀ ht₀T hw₀neg
  rw [hw₀] at hpde
  have hρ₀ : ρ (x₀, t₀) = A * (1 + ∑ j, x₀ j ^ 2) := rfl
  rw [hρ₀] at hpde
  have hkey : 0 ≤ Q * (A * ((2 * d + 1) * (1 + ∑ j, x₀ j ^ 2) - 2 * d)) := by
    have hsum : Q * (A * ((2 * d + 1) * (1 + ∑ j, x₀ j ^ 2) - 2 * d))
        = Q * (l * A * (1 + ∑ j, x₀ j ^ 2)) - K * (Q * (A * (1 + ∑ j, x₀ j ^ 2)))
          - d * (Q * (2 * A)) := by
      rw [hl]
      ring
    rw [hsum]
    linarith
  have hpos : 0 < A * ((2 * d + 1) * (1 + ∑ j, x₀ j ^ 2) - 2 * d) := by
    refine mul_pos hApos ?_
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd (hsq x₀), hsq x₀]
  exact absurd hkey (not_le.mpr (mul_neg_of_neg_of_pos hq₀ hpos))

end OpenProblems.QEDM094

/-!
# Strict positivity

A nonnegative function with `u_t - Δu ≥ -C u` that is positive somewhere at time
zero is positive at every later time.  The comparison function is
`η e^(-λt) (r² + κt - |x - x₀|²)₊³`, whose support expands.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

/-- For `n ≥ 2`, the derivative of `(z₊)^n` is `n (z₊)^(n-1)`. -/
theorem hasDerivAt_max_zero_pow {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    HasDerivAt (fun z : ℝ => max 0 z ^ n) (n * max 0 y ^ (n - 1)) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [max_eq_left hy.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hy] with z hz
    rw [max_eq_left (le_of_lt hz), zero_pow (by omega)]
  · rw [max_self, zero_pow (by omega), mul_zero]
    have hl : HasDerivWithinAt (fun z : ℝ => max 0 z ^ n) 0 (Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr ?_ ?_
      · intro z hz
        rw [max_eq_left hz, zero_pow (by omega)]
      · rw [max_self, zero_pow (by omega)]
    have hr : HasDerivWithinAt (fun z : ℝ => max 0 z ^ n) 0 (Ici 0) 0 := by
      have h := (hasDerivAt_pow n (0 : ℝ)).hasDerivWithinAt (s := Ici 0)
      rw [zero_pow (by omega : n - 1 ≠ 0), mul_zero] at h
      refine h.congr ?_ ?_
      · intro z hz
        rw [max_eq_right hz]
      · rw [max_self]
    have h := hl.union hr
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h
  · rw [max_eq_right hy.le]
    refine (hasDerivAt_pow n y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    rw [max_eq_right (le_of_lt hz)]

/-- The function `(y₊)³` is `C²`. -/
theorem contDiff_max_zero_cube : ContDiff ℝ 2 fun y : ℝ => max 0 y ^ 3 := by
  have h1 : deriv (fun y : ℝ => max 0 y ^ 3) = fun y => ((3 : ℕ) : ℝ) * max 0 y ^ 2 :=
    funext fun y => (hasDerivAt_max_zero_pow (n := 3) (by norm_num) y).deriv
  have h2 : ∀ y : ℝ, HasDerivAt (fun y : ℝ => ((3 : ℕ) : ℝ) * max 0 y ^ 2)
      (((3 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) * max 0 y ^ 1)) y := fun y =>
    (hasDerivAt_max_zero_pow (n := 2) le_rfl y).const_mul _
  have h3 : ContDiff ℝ 1 fun y : ℝ => ((3 : ℕ) : ℝ) * max 0 y ^ 2 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (h2 y).differentiableAt, ?_⟩
    rw [funext fun y => (h2 y).deriv]
    fun_prop
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun y => (hasDerivAt_max_zero_pow (n := 3) (by norm_num) y).differentiableAt,
    by simp, ?_⟩
  rw [h1]
  exact h3

variable {d : ℕ}

/-- The squared Euclidean distance to `x₀`. -/
def distSq (x₀ x : Rd d) : ℝ := ∑ j, (x j - x₀ j) ^ 2

/-- The squared distance is nonnegative. -/
theorem distSq_nonneg (x₀ x : Rd d) : 0 ≤ distSq x₀ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The function `r + κ t - |x - x₀|²`. -/
def paraboloid (x₀ : Rd d) (r κ : ℝ) (z : Rd d × ℝ) : ℝ :=
  r + κ * z.2 - distSq x₀ z.1

/-- The paraboloid is smooth. -/
theorem contDiff_paraboloid (x₀ : Rd d) (r κ : ℝ) :
    ContDiff ℝ 2 (paraboloid x₀ r κ) := by
  unfold paraboloid distSq
  fun_prop

/-- The derivative of the paraboloid in a direction `e`. -/
theorem fderiv_paraboloid (x₀ : Rd d) (r κ : ℝ) (z e : Rd d × ℝ) :
    fderiv ℝ (paraboloid x₀ r κ) z e
      = κ * e.2 - ∑ j, 2 * (z.1 j - x₀ j) * e.1 j := by
  have hpath : HasDerivAt (fun s : ℝ => z + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
  have hd : HasFDerivAt (paraboloid x₀ r κ) (fderiv ℝ (paraboloid x₀ r κ) z)
      (z + (0 : ℝ) • e) := by
    simpa using ((contDiff_paraboloid x₀ r κ).differentiable (by norm_num) z).hasFDerivAt
  have h1 := hd.comp_hasDerivAt 0 hpath
  have hcoord : ∀ j, HasDerivAt (fun s : ℝ => (z.1 j + s * e.1 j - x₀ j) ^ 2)
      (2 * (z.1 j - x₀ j) * e.1 j) 0 := fun j => by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (e.1 j)).const_add
      (z.1 j)).sub_const (x₀ j)).fun_pow 2
    refine h.congr_deriv ?_
    simp
  have hsum : HasDerivAt (fun s : ℝ => ∑ j, (z.1 j + s * e.1 j - x₀ j) ^ 2)
      (∑ j, 2 * (z.1 j - x₀ j) * e.1 j) 0 := HasDerivAt.fun_sum fun j _ => hcoord j
  have htime : HasDerivAt (fun s : ℝ => r + κ * (z.2 + s * e.2)) (κ * e.2) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const e.2).const_add z.2).const_mul
      κ).const_add r
    refine h.congr_deriv ?_
    simp
  exact h1.unique (htime.fun_sub hsum)

/-- The heat operator of the paraboloid. -/
theorem heatOp_paraboloid (x₀ : Rd d) (r κ : ℝ) (z : Rd d × ℝ) :
    heatOp (paraboloid x₀ r κ) z = κ + 2 * d := by
  have ht : dt (paraboloid x₀ r κ) z = κ := by
    unfold dt
    rw [fderiv_paraboloid]
    simp
  have hdir : ∀ i : Fin d, fderiv ℝ (fun y : Rd d × ℝ =>
      fderiv ℝ (paraboloid x₀ r κ) y ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ))) z
        ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)) = -2 := by
    intro i
    have hfun : (fun y : Rd d × ℝ =>
        fderiv ℝ (paraboloid x₀ r κ) y ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ)))
          = fun y => 2 * x₀ i - 2 * y.1 i := by
      funext y
      rw [fderiv_paraboloid, Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]
        ring
      · intro j _ hj
        simp [hj]
      · simp
    rw [hfun]
    let L : Rd d × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Rd d) ℝ)
    have hL : HasFDerivAt (fun y : Rd d × ℝ => 2 * x₀ i - 2 * y.1 i) (-((2 : ℝ) • L)) z :=
      (L.hasFDerivAt.const_mul 2).const_sub (2 * x₀ i)
    rw [hL.fderiv]
    simp [L]
  have hl : lap (paraboloid x₀ r κ) z = -(2 * d) := by
    unfold lap
    simp_rw [hdir]
    simp
    ring
  unfold heatOp
  rw [ht, hl]
  ring

/-- The squared spatial gradient of the paraboloid. -/
theorem gradInner_paraboloid (x₀ : Rd d) (r κ : ℝ) (z : Rd d × ℝ) :
    gradInner (paraboloid x₀ r κ) (paraboloid x₀ r κ) z = 4 * distSq x₀ z.1 := by
  unfold gradInner distSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : fderiv ℝ (paraboloid x₀ r κ) z (spaceDir i) = -(2 * (z.1 i - x₀ i)) := by
    rw [fderiv_paraboloid, Finset.sum_eq_single i]
    · simp [spaceDir]
    · intro j _ hj
      simp [spaceDir, hj]
    · simp
  rw [h]
  ring

/-- The expanding comparison function. -/
noncomputable def bump (x₀ : Rd d) (η l r κ : ℝ) (z : Rd d × ℝ) : ℝ :=
  η * Real.exp (-l * z.2) * max 0 (paraboloid x₀ r κ z) ^ 3

/-- The comparison function is `C²`. -/
theorem contDiff_bump (x₀ : Rd d) (η l r κ : ℝ) : ContDiff ℝ 2 (bump x₀ η l r κ) := by
  have h1 : ContDiff ℝ 2 fun z : Rd d × ℝ => η * Real.exp (-l * z.2) := by fun_prop
  exact h1.mul (contDiff_max_zero_cube.comp (contDiff_paraboloid x₀ r κ))

/-- The heat operator of the comparison function. -/
theorem heatOp_bump (x₀ : Rd d) (η l r κ : ℝ) (z : Rd d × ℝ) :
    heatOp (bump x₀ η l r κ) z = η * Real.exp (-l * z.2) *
      (3 * max 0 (paraboloid x₀ r κ z) ^ 2 * (κ + 2 * d)
        - 24 * max 0 (paraboloid x₀ r κ z) * distSq x₀ z.1
        - l * max 0 (paraboloid x₀ r κ z) ^ 3) := by
  let E : Rd d × ℝ → ℝ := fun y => η * Real.exp (-l * y.2)
  let B : Rd d × ℝ → ℝ := fun y => max 0 (paraboloid x₀ r κ y) ^ 3
  have hE : ContDiff ℝ 2 E := by fun_prop
  have hB : ContDiff ℝ 2 B := contDiff_max_zero_cube.comp (contDiff_paraboloid x₀ r κ)
  have hEd : ∀ y e : Rd d × ℝ, fderiv ℝ E y e = -l * E y * e.2 := by
    intro y e
    have hline : HasFDerivAt (fun y : Rd d × ℝ => -l * y.2)
        (-l • ContinuousLinearMap.snd ℝ (Rd d) ℝ) y :=
      (ContinuousLinearMap.snd ℝ (Rd d) ℝ).hasFDerivAt.const_mul (-l)
    have h : HasFDerivAt E _ y := hline.exp.const_mul η
    rw [h.fderiv]
    simp [E]
    ring
  have hEP : heatOp E z = -l * E z := by
    have ht : dt E z = -l * E z := by
      unfold dt
      rw [hEd]
      ring
    have hl : lap E z = 0 := by
      unfold lap
      refine Finset.sum_eq_zero fun i _ => ?_
      have hzero : (fun y : Rd d × ℝ =>
          fderiv ℝ E y ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ))) = fun _ => 0 := by
        funext y
        rw [hEd]
        ring
      rw [hzero]
      simp
    unfold heatOp
    rw [ht, hl, sub_zero]
  have hEB : gradInner E B z = 0 := by
    unfold gradInner
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hEd]
    simp [spaceDir]
  have hBP : heatOp B z
      = 3 * max 0 (paraboloid x₀ r κ z) ^ 2 * (κ + 2 * d)
        - 24 * max 0 (paraboloid x₀ r κ z) * distSq x₀ z.1 := by
    have h := heatOp_comp (G := fun y => max 0 y ^ 3)
      (G' := fun y => ((3 : ℕ) : ℝ) * max 0 y ^ 2)
      (contDiff_paraboloid x₀ r κ).contDiffAt (z := z)
      (Eventually.of_forall fun y => hasDerivAt_max_zero_pow (n := 3) (by norm_num) y)
      ((hasDerivAt_max_zero_pow (n := 2) le_rfl _).const_mul _)
    rw [heatOp_paraboloid, gradInner_paraboloid] at h
    refine h.trans ?_
    push_cast
    ring
  have h := heatOp_mul (z := z) hE.contDiffAt hB.contDiffAt
  rw [hEP, hEB, hBP] at h
  refine h.trans ?_
  simp only [E, B]
  ring

/-- Strict positivity at positive times. -/
theorem pos_of_supersolution {u : Rd d × ℝ → ℝ} {t₁ C : ℝ} {x₀ : Rd d}
    (hC2 : ContDiffOn ℝ 2 u {z | 0 < z.2}) (hcont : ContinuousOn u {z | 0 ≤ z.2})
    (hnonneg : ∀ z : Rd d × ℝ, 0 ≤ z.2 → 0 ≤ u z) (hx₀ : 0 < u (x₀, 0))
    (ht₁ : 0 < t₁) (hC : 0 ≤ C)
    (hsup : ∀ z : Rd d × ℝ, 0 < z.2 → z.2 ≤ t₁ → -(C * u z) ≤ heatOp u z)
    (x₁ : Rd d) : 0 < u (x₁, t₁) := by
  -- a ball on which the initial value is bounded below
  obtain ⟨r, hr, hball⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ x, distSq x₀ x < r → u (x₀, 0) / 2 < u (x, 0) := by
    have hc : Continuous fun x : Rd d => u (x, 0) :=
      hcont.comp_continuous (by fun_prop) fun x => le_refl (0 : ℝ)
    have hev : ∀ᶠ x in 𝓝 x₀, u (x₀, 0) / 2 < u (x, 0) :=
      hc.continuousAt.eventually (lt_mem_nhds (half_lt_self hx₀))
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ ^ 2, by positivity, fun x hx => hδu ?_⟩
    rw [dist_pi_lt_iff hδ]
    intro j
    have hj : (x j - x₀ j) ^ 2 < δ ^ 2 :=
      (Finset.single_le_sum (f := fun j => (x j - x₀ j) ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans_lt hx
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq hj hδ.le
  -- the parameters of the comparison function
  let κ : ℝ := distSq x₀ x₁ / t₁
  have hκ : 0 ≤ κ := div_nonneg (distSq_nonneg _ _) ht₁.le
  let b : ℝ := 3 * (κ + 2 * d) + 24
  let l : ℝ := C + b ^ 2 / r
  have hl : 0 ≤ l := add_nonneg hC (div_nonneg (sq_nonneg _) hr.le)
  let η : ℝ := u (x₀, 0) / 2 / r ^ 3
  have hη : 0 < η := by positivity
  let v : Rd d × ℝ → ℝ := bump x₀ η l r κ
  have hv2 : ContDiff ℝ 2 v := contDiff_bump x₀ η l r κ
  have hmain := nonneg_of_supersolution (w := fun z => u z + -1 * v z) (T := t₁) (K := -C)
    (M := η * (r + κ * t₁) ^ 3)
    (hC2.add (contDiff_const.mul hv2).contDiffOn)
    (hcont.add (continuous_const.mul hv2.continuous).continuousOn)
    (fun z h0 h1 => by
      have hpar : max 0 (paraboloid x₀ r κ z) ≤ r + κ * t₁ := by
        refine max_le (by positivity) ?_
        have h2 := distSq_nonneg x₀ z.1
        have h3 := mul_le_mul_of_nonneg_left h1 hκ
        unfold paraboloid
        linarith
      have hexp : Real.exp (-l * z.2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hv : v z ≤ η * (r + κ * t₁) ^ 3 := by
        have h2 : η * Real.exp (-l * z.2) ≤ η * 1 := mul_le_mul_of_nonneg_left hexp hη.le
        rw [mul_one] at h2
        exact mul_le_mul h2 (pow_le_pow_left₀ (le_max_left _ _) hpar 3)
          (pow_nonneg (le_max_left _ _) 3) hη.le
      have h4 := hnonneg z h0
      linarith)
    (fun x => by
      have hv : v (x, 0) = η * max 0 (r - distSq x₀ x) ^ 3 := by
        simp [v, bump, paraboloid]
      rcases lt_or_ge (distSq x₀ x) r with h | h
      · have h1 : max 0 (r - distSq x₀ x) ≤ r :=
          max_le hr.le (by linarith [distSq_nonneg x₀ x])
        have h2 : η * max 0 (r - distSq x₀ x) ^ 3 ≤ η * r ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left _ _) h1 3) hη.le
        have h3 : η * r ^ 3 = u (x₀, 0) / 2 := div_mul_cancel₀ _ (by positivity)
        have h4 := hball x h
        rw [hv]
        linarith
      · have h1 : max 0 (r - distSq x₀ x) = 0 := max_eq_left (by linarith)
        rw [hv, h1]
        simpa using hnonneg (x, 0) le_rfl)
    (fun z h0 h1 hneg => by
      have hopen : IsOpen {z : Rd d × ℝ | 0 < z.2} :=
        isOpen_lt continuous_const continuous_snd
      have huz : ContDiffAt ℝ 2 u z := hC2.contDiffAt (hopen.mem_nhds h0)
      -- the heat operator of the difference
      have hPv : heatOp (fun y => -1 * v y) z = -heatOp v z := by
        have hlin : ∀ y : ℝ, HasDerivAt (fun x : ℝ => -1 * x) (-1) y := fun y => by
          simpa using (hasDerivAt_id y).const_mul (-1 : ℝ)
        have h := heatOp_comp (G := fun x => -1 * x) (G' := fun _ => -1)
          hv2.contDiffAt (z := z) (Eventually.of_forall hlin) (hasDerivAt_const _ _)
        rw [h]
        ring
      have hP := heatOp_add (z := z) huz (contDiff_const.mul hv2).contDiffAt
        (v := fun y => -1 * v y)
      rw [hPv] at hP
      -- the paraboloid is positive where the difference is negative
      have huv : u z < v z := by linarith
      have hvpos : 0 < v z := (hnonneg z h0.le).trans_lt huv
      have hs : 0 < paraboloid x₀ r κ z := by
        by_contra h
        have hz : v z = 0 := by
          simp [v, bump, max_eq_left (not_lt.mp h)]
        exact hvpos.ne' hz
      have hE : 0 < η * Real.exp (-l * z.2) := mul_pos hη (Real.exp_pos _)
      have hsub : heatOp v z ≤ -(C * v z) := by
        have hbump := heatOp_bump x₀ η l r κ z
        have hvz : v z = η * Real.exp (-l * z.2) * paraboloid x₀ r κ z ^ 3 := by
          simp [v, bump, max_eq_right hs.le]
        rw [max_eq_right hs.le] at hbump
        rw [hbump, hvz]
        set s := paraboloid x₀ r κ z with hsdef
        have hdist : distSq x₀ z.1 = r + κ * z.2 - s := by
          rw [hsdef]
          unfold paraboloid
          ring
        have hquad : b * s ≤ 24 * r + b ^ 2 / r * s ^ 2 := by
          have h2 : 0 ≤ (b * s - r) ^ 2 / r := div_nonneg (sq_nonneg _) hr.le
          have h3 : (b * s - r) ^ 2 / r = b ^ 2 / r * s ^ 2 - 2 * (b * s) + r := by
            field_simp
            ring
          have h4 : 0 ≤ b ^ 2 / r * s ^ 2 := by positivity
          linarith
        have hkey : 3 * s ^ 2 * (κ + 2 * d) - 24 * s * distSq x₀ z.1 - l * s ^ 3
            + C * s ^ 3 ≤ 0 := by
          have h2 : 3 * s ^ 2 * (κ + 2 * d) - 24 * s * distSq x₀ z.1 - l * s ^ 3
              + C * s ^ 3
              = s * (b * s - 24 * r - b ^ 2 / r * s ^ 2) - 24 * s * (κ * z.2) := by
            rw [hdist]
            simp only [b, l]
            ring
          rw [h2]
          have h3 : s * (b * s - 24 * r - b ^ 2 / r * s ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hs.le (by linarith)
          have h4 : 0 ≤ 24 * s * (κ * z.2) := by positivity
          linarith
        have h5 := mul_nonpos_of_nonneg_of_nonpos hE.le hkey
        linarith
      have h6 := hsup z h0 h1
      have h7 : heatOp (fun y => u y + -1 * v y) z
          = dt (fun y => u y + -1 * v y) z - lap (fun y => u y + -1 * v y) z := rfl
      rw [h7] at hP
      linarith)
    (x₁, t₁) ht₁.le le_rfl
  -- the comparison function is positive at the given point
  have hpar : paraboloid x₀ r κ (x₁, t₁) = r := by
    simp only [paraboloid, κ]
    rw [div_mul_cancel₀ _ ht₁.ne']
    ring
  have hv₁ : 0 < v (x₁, t₁) := by
    simp only [v, bump]
    rw [hpar, max_eq_right hr.le]
    positivity
  linarith

end OpenProblems.QEDM094

/-!
# A global supersolution for `p > 1 + 1/d`

Let `τ = 1 + t` and `W = K √τ exp(β |x|² / τ)` with
`1/(4d) < β < (p-1)/4`.  Such a `β` exists exactly when `p > 1 + 1/d`.  If
`Δφ = a` and `K` is large, then `((p-1)(W + φ))^(-1/(p-1))` is a bounded
positive supersolution of `u_t - Δu = a u^p`.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

/-- The choice of the size `K` of the barrier. -/
theorem exists_barrier_size {k₁ k₂ β B C : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ 2 * B ≤ K ∧ ∀ w τ y : ℝ, 1 ≤ τ → K ≤ w → K ^ 2 * τ ≤ w ^ 2 →
      C * (8 * β * B * y + 2 * B ^ 2 / w + 8 * β ^ 2 * B * y ^ 2)
        ≤ w * (k₁ / τ + k₂ * y ^ 2) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = C * (8 * β * B) := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃0, hc₃⟩ : ∃ c : ℝ, 0 ≤ c ∧ c = C * (8 * β ^ 2 * B) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨c₄, hc₄0, hc₄⟩ : ∃ c : ℝ, 0 ≤ c ∧ c = C * (2 * B ^ 2) + c₁ ^ 2 / (2 * k₂) :=
    ⟨_, by positivity, rfl⟩
  have h3 : 0 ≤ 2 * c₃ / k₂ := by positivity
  have h4 : 0 ≤ c₄ / k₁ := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 2 * B + 2 * c₃ / k₂ + c₄ / k₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by linarith
  refine ⟨K, by linarith, by linarith, ?_⟩
  intro w τ y hτ hKw hw
  have hτ0 : 0 < τ := by linarith
  have hw0 : 0 < w := by linarith
  -- the quadratic term
  have hquad : c₃ * y ^ 2 ≤ k₂ / 2 * w * y ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg y)
    have h : 2 * c₃ / k₂ ≤ w := by linarith
    rw [div_le_iff₀ hk₂] at h
    linarith
  -- the linear term
  have hlin : c₁ * y ≤ k₂ / 2 * w * y ^ 2 + c₁ ^ 2 / (2 * k₂) / w := by
    have h1 : 0 ≤ (k₂ * w * y - c₁) ^ 2 / (2 * k₂ * w) := by positivity
    have h2 : (k₂ * w * y - c₁) ^ 2 / (2 * k₂ * w)
        = k₂ / 2 * w * y ^ 2 + c₁ ^ 2 / (2 * k₂) / w - c₁ * y := by
      field_simp
      ring
    linarith
  -- the term of order zero
  have hzero : c₄ / w ≤ w * (k₁ / τ) := by
    have h1 : c₄ ≤ k₁ * K ^ 2 := by
      have h : c₄ / k₁ ≤ K ^ 2 := by nlinarith
      rw [div_le_iff₀ hk₁] at h
      linarith
    have h2 : c₄ * τ ≤ k₁ * w ^ 2 :=
      calc c₄ * τ ≤ k₁ * K ^ 2 * τ := mul_le_mul_of_nonneg_right h1 hτ0.le
        _ = k₁ * (K ^ 2 * τ) := by ring
        _ ≤ k₁ * w ^ 2 := mul_le_mul_of_nonneg_left hw hk₁.le
    rw [div_le_iff₀ hw0]
    have h5 : w * (k₁ / τ) * w = k₁ * w ^ 2 / τ := by ring
    rw [h5, le_div_iff₀ hτ0]
    exact h2
  have hsplit : C * (8 * β * B * y + 2 * B ^ 2 / w + 8 * β ^ 2 * B * y ^ 2)
      = c₁ * y + (c₄ / w - c₁ ^ 2 / (2 * k₂) / w) + c₃ * y ^ 2 := by
    rw [hc₄, hc₁, hc₃]
    ring
  rw [hsplit]
  linarith

/-- The effect of the bounded perturbation `φ` on `|∇W|² / W`. -/
theorem quotient_perturbation {w φ β B y X G : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hw : 0 < w) (hBw : 2 * B ≤ w) (hy : 0 ≤ y) (hφ : |φ| ≤ B)
    (hX : X ≤ B * (2 * β * w * y)) (hG : G ≤ B ^ 2) :
    (4 * β ^ 2 * w ^ 2 * y ^ 2 + 2 * X + G) / (w + φ)
      ≤ 4 * β ^ 2 * w * y ^ 2
        + (8 * β * B * y + 2 * B ^ 2 / w + 8 * β ^ 2 * B * y ^ 2) := by
  have hφ' := abs_le.mp hφ
  have hZ : w / 2 ≤ w + φ := by linarith
  have hZ0 : 0 < w + φ := by linarith
  rw [div_le_iff₀ hZ0]
  have hE : 0 ≤ 8 * β * B * y + 2 * B ^ 2 / w + 8 * β ^ 2 * B * y ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hZ hE
  have h2 : (8 * β * B * y + 2 * B ^ 2 / w + 8 * β ^ 2 * B * y ^ 2) * (w / 2)
      = 4 * β * B * w * y + B ^ 2 + 4 * β ^ 2 * B * w * y ^ 2 := by
    field_simp
    ring
  have h3 : 0 ≤ 4 * β ^ 2 * w * y ^ 2 * (B + φ) :=
    mul_nonneg (by positivity) (by linarith)
  rw [h2] at h1
  linarith

variable {d : ℕ}

/-- The heat operator of a function of time. -/
theorem heatOp_time {g g' : ℝ → ℝ} {g'' : ℝ} {z : Rd d × ℝ}
    (hg : ∀ᶠ t in 𝓝 z.2, HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g'' z.2) :
    heatOp (fun y : Rd d × ℝ => g y.2) z = g' z.2 := by
  have hsnd : ∀ y e : Rd d × ℝ, fderiv ℝ (fun x : Rd d × ℝ => x.2) y e = e.2 :=
    fun y e => by
      have h : HasFDerivAt (fun x : Rd d × ℝ => x.2)
          (ContinuousLinearMap.snd ℝ (Rd d) ℝ) y := hasFDerivAt_snd
      rw [h.fderiv]
      rfl
  have h1 : heatOp (fun x : Rd d × ℝ => x.2) z = 1 := by
    unfold heatOp dt lap
    simp [hsnd]
  have h2 : gradInner (fun x : Rd d × ℝ => x.2) (fun x => x.2) z = 0 := by
    unfold gradInner
    simp [hsnd, spaceDir]
  have h := heatOp_comp (u := fun x : Rd d × ℝ => x.2) (z := z)
    contDiff_snd.contDiffAt hg hg'
  rw [h, h1, h2]
  ring

/-- A function of time has no spatial gradient. -/
theorem fderiv_time_spaceDir {g : ℝ → ℝ} {g' : ℝ} {z : Rd d × ℝ}
    (hg : HasDerivAt g g' z.2) (i : Fin d) :
    fderiv ℝ (fun y : Rd d × ℝ => g y.2) z (spaceDir i) = 0 := by
  have h : HasFDerivAt (fun y : Rd d × ℝ => g y.2)
      (g' • ContinuousLinearMap.snd ℝ (Rd d) ℝ) z :=
    hg.comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ (Rd d) ℝ).hasFDerivAt
  rw [h.fderiv]
  simp [spaceDir]

/-- The exponent `log(1+t)/2 + β |x|²/(1+t)`.  The second term is written with
the paraboloid `-|x|²`. -/
noncomputable def barrierExponent (β : ℝ) (z : Rd d × ℝ) : ℝ :=
  1 / 2 * Real.log (1 + z.2) + -β * (1 + z.2)⁻¹ * paraboloid 0 0 0 z

/-- The exponent is smooth for `t > -1`. -/
theorem contDiffAt_barrierExponent (β : ℝ) {z : Rd d × ℝ} (hz : 0 < 1 + z.2) :
    ContDiffAt ℝ 2 (barrierExponent β) z := by
  have hτ : ContDiffAt ℝ 2 (fun y : Rd d × ℝ => 1 + y.2) z :=
    contDiffAt_const.add contDiffAt_snd
  exact (contDiffAt_const.mul (hτ.log hz.ne')).add
    ((contDiffAt_const.mul (hτ.inv hz.ne')).mul (contDiff_paraboloid 0 0 0).contDiffAt)

/-- The heat operator and the squared gradient of the exponent. -/
theorem barrierExponent_derivs (β : ℝ) {z : Rd d × ℝ} (hz : 0 < 1 + z.2) :
    heatOp (barrierExponent β) z
        = (1 / 2 - 2 * β * d) / (1 + z.2) - β * (distSq 0 z.1 / (1 + z.2) ^ 2) ∧
      gradInner (barrierExponent β) (barrierExponent β) z
        = 4 * β ^ 2 * (distSq 0 z.1 / (1 + z.2) ^ 2) := by
  have hτ : ContDiffAt ℝ 2 (fun y : Rd d × ℝ => 1 + y.2) z :=
    contDiffAt_const.add contDiffAt_snd
  have hpos : ∀ᶠ t in 𝓝 z.2, 0 < 1 + t :=
    (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hz)
  have hlin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + t) 1 t := fun t =>
    (hasDerivAt_id t).const_add 1
  have hinv : ∀ t : ℝ, 0 < 1 + t →
      HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-((1 + t) ^ 2)⁻¹) t := fun t ht => by
    refine ((hlin t).fun_inv ht.ne').congr_deriv ?_
    rw [neg_div, one_div]
  have hlog : ∀ t : ℝ, 0 < 1 + t →
      HasDerivAt (fun t : ℝ => 1 / 2 * Real.log (1 + t)) (1 / 2 * (1 + t)⁻¹) t :=
    fun t ht => by
      refine (((hlin t).log ht.ne').const_mul (1 / 2)).congr_deriv ?_
      rw [one_div (1 + t)]
  have hlog' := (hinv z.2 hz).const_mul (1 / 2)
  have hcoef : ∀ t : ℝ, 0 < 1 + t →
      HasDerivAt (fun t : ℝ => -β * (1 + t)⁻¹) (-β * -((1 + t) ^ 2)⁻¹) t :=
    fun t ht => (hinv t ht).const_mul (-β)
  have hcoef' : HasDerivAt (fun t : ℝ => -β * -((1 + t) ^ 2)⁻¹)
      (-β * -(-(2 * (1 + z.2)) / ((1 + z.2) ^ 2) ^ 2)) z.2 := by
    have h := (((hlin z.2).fun_pow 2).fun_inv (pow_ne_zero 2 hz.ne')).fun_neg.const_mul (-β)
    refine h.congr_deriv ?_
    simp
  have hP1 : heatOp (fun y : Rd d × ℝ => 1 / 2 * Real.log (1 + y.2)) z
      = 1 / 2 * (1 + z.2)⁻¹ := heatOp_time (hpos.mono hlog) hlog'
  have hP2 : heatOp (fun y : Rd d × ℝ => -β * (1 + y.2)⁻¹) z
      = -β * -((1 + z.2) ^ 2)⁻¹ := heatOp_time (hpos.mono hcoef) hcoef'
  have hc1 : ContDiffAt ℝ 2 (fun y : Rd d × ℝ => 1 / 2 * Real.log (1 + y.2)) z :=
    contDiffAt_const.mul (hτ.log hz.ne')
  have hc2 : ContDiffAt ℝ 2 (fun y : Rd d × ℝ => -β * (1 + y.2)⁻¹) z :=
    contDiffAt_const.mul (hτ.inv hz.ne')
  have hc3 : ContDiffAt ℝ 2 (paraboloid (0 : Rd d) 0 0) z :=
    (contDiff_paraboloid 0 0 0).contDiffAt
  have hcross : gradInner (fun y : Rd d × ℝ => -β * (1 + y.2)⁻¹)
      (paraboloid (0 : Rd d) 0 0) z = 0 := by
    unfold gradInner
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [fderiv_time_spaceDir (hcoef z.2 hz) i, zero_mul]
  have hpar : paraboloid (0 : Rd d) 0 0 z = -distSq 0 z.1 := by
    unfold paraboloid
    ring
  constructor
  · have h1 := heatOp_add hc1 (hc2.mul hc3)
    have h2 := heatOp_mul hc2 hc3
    rw [hP2, hcross, heatOp_paraboloid, hpar] at h2
    rw [hP1, h2] at h1
    refine h1.trans ?_
    field_simp
    ring
  · have hdir : ∀ i : Fin d, fderiv ℝ (barrierExponent β) z (spaceDir i)
        = -β * (1 + z.2)⁻¹ * fderiv ℝ (paraboloid (0 : Rd d) 0 0) z (spaceDir i) := by
      intro i
      have hd1 : DifferentiableAt ℝ _ z := hc1.differentiableAt (by norm_num)
      have hd2 : DifferentiableAt ℝ _ z := hc2.differentiableAt (by norm_num)
      have hd3 : DifferentiableAt ℝ _ z := hc3.differentiableAt (by norm_num)
      refine (dir_add hd1 (hd2.fun_mul hd3) (spaceDir i)).trans ?_
      rw [dir_mul hd2 hd3, fderiv_time_spaceDir (hlog z.2 hz) i,
        fderiv_time_spaceDir (hcoef z.2 hz) i]
      ring
    have h1 : gradInner (barrierExponent β) (barrierExponent β) z
        = (-β * (1 + z.2)⁻¹) ^ 2
          * gradInner (paraboloid (0 : Rd d) 0 0) (paraboloid (0 : Rd d) 0 0) z := by
      unfold gradInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdir]
      ring
    rw [h1, gradInner_paraboloid]
    field_simp

/-- The barrier `W = K √τ exp(β |x|²/τ)`, written as `K exp` of the exponent. -/
noncomputable def barrier (K β : ℝ) (z : Rd d × ℝ) : ℝ :=
  K * Real.exp (barrierExponent β z)

/-- For `t ≥ 0` the barrier is at least `K`, and its square is at least
`K² (1 + t)`. -/
theorem le_barrier {K β : ℝ} (hK : 0 < K) (hβ : 0 ≤ β) {z : Rd d × ℝ} (hz : 0 ≤ z.2) :
    K ≤ barrier K β z ∧ K ^ 2 * (1 + z.2) ≤ barrier K β z ^ 2 := by
  have hτ : 0 < 1 + z.2 := by linarith
  have hlog : 1 / 2 * Real.log (1 + z.2) ≤ barrierExponent β z := by
    have hpar : paraboloid (0 : Rd d) 0 0 z = -distSq 0 z.1 := by
      unfold paraboloid
      ring
    have h : 0 ≤ β * (1 + z.2)⁻¹ * distSq 0 z.1 :=
      mul_nonneg (mul_nonneg hβ (inv_nonneg.mpr hτ.le)) (distSq_nonneg _ _)
    unfold barrierExponent
    rw [hpar]
    linarith
  have hlog0 : 0 ≤ Real.log (1 + z.2) := Real.log_nonneg (by linarith)
  constructor
  · exact le_mul_of_one_le_right hK.le (Real.one_le_exp (by linarith))
  · unfold barrier
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    rw [← Real.exp_nat_mul]
    calc 1 + z.2 = Real.exp (Real.log (1 + z.2)) := (Real.exp_log hτ).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)

/-- Existence of a bounded positive supersolution when `p > 1 + 1/d`. -/
theorem exists_supersolution (hd : 1 ≤ d) {p B : ℝ} (hp : 1 + 1 / (d : ℝ) < p)
    (hB : 0 ≤ B) {a : Rd d → ℝ} {φ : Rd d × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφB : ∀ z, |φ z| ≤ B) (hgφ : ∀ z, gradInner φ φ z ≤ B ^ 2)
    (hPφ : ∀ z, heatOp φ z = -a z.1) :
    ∃ (ubar : Rd d × ℝ → ℝ) (M : ℝ), ∀ z : Rd d × ℝ, 0 ≤ z.2 →
      ContDiffAt ℝ 2 ubar z ∧ 0 < ubar z ∧ ubar z ≤ M ∧
        a z.1 * ubar z ^ p ≤ heatOp ubar z := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : 0 < 1 / (d : ℝ) := one_div_pos.mpr hd0
  have hp1 : 0 < p - 1 := by linarith
  have hp' : 1 < p := by linarith
  -- the exponent of the barrier
  obtain ⟨β, hβl, hβu⟩ : ∃ β : ℝ, 1 / (d : ℝ) / 4 < β ∧ β < (p - 1) / 4 :=
    exists_between (by linarith)
  have hβ : 0 < β := by linarith
  have hk₁ : 0 < 2 * β * d - 1 / 2 := by
    have h : 1 / (d : ℝ) / 4 * d < β * d := mul_lt_mul_of_pos_right hβl hd0
    have h' : 1 / (d : ℝ) / 4 * d = 1 / 4 := by
      field_simp
    linarith
  have hk₂ : 0 < β - 4 * β ^ 2 / (p - 1) := by
    have h : 4 * β ^ 2 / (p - 1) < β := by
      rw [div_lt_iff₀ hp1]
      nlinarith
    linarith
  obtain ⟨K, hK, hBK, hsize⟩ := exists_barrier_size (β := β) (C := p / (p - 1)) hk₁ hk₂ hB
    (div_nonneg (by linarith) hp1.le)
  refine ⟨fun y => boundedVar p (barrier K β y + φ y), boundedVar p (K / 2), ?_⟩
  intro z hz
  have hτ : 0 < 1 + z.2 := by linarith
  obtain ⟨hKW, hKW2⟩ := le_barrier hK hβ.le hz
  set w : ℝ := barrier K β z with hw
  have hw0 : 0 < w := hK.trans_le hKW
  have hφz := abs_le.mp (hφB z)
  have hZK : K / 2 ≤ w + φ z := by linarith
  have hZ0 : 0 < w + φ z := by linarith
  -- regularity
  have hL := contDiffAt_barrierExponent β hτ
  have hW : ContDiffAt ℝ 2 (barrier K β) z := contDiffAt_const.mul hL.exp
  have hZ : ContDiffAt ℝ 2 (fun y => barrier K β y + φ y) z := hW.add hφ.contDiffAt
  have hreg : ContDiffAt ℝ 2 (fun y => boundedVar p (barrier K β y + φ y)) z :=
    (contDiffAt_const.mul hZ).rpow_const_of_ne (mul_pos hp1 hZ0).ne'
  refine ⟨hreg, boundedVar_pos hp' hZ0, boundedVar_le hp' (half_pos hK) hZK, ?_⟩
  -- the derivatives of the barrier
  set y : ℝ := √(distSq 0 z.1 / (1 + z.2) ^ 2) with hy
  have hysq : y ^ 2 = distSq 0 z.1 / (1 + z.2) ^ 2 :=
    Real.sq_sqrt (div_nonneg (distSq_nonneg _ _) (sq_nonneg _))
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  obtain ⟨hPL, hgL⟩ := barrierExponent_derivs β hτ
  rw [← hysq] at hPL hgL
  have hexp : ∀ x : ℝ, HasDerivAt (fun x => K * Real.exp x) (K * Real.exp x) x :=
    fun x => (Real.hasDerivAt_exp x).const_mul K
  have hPW : heatOp (barrier K β) z
      = w * ((1 / 2 - 2 * β * d) / (1 + z.2) - β * y ^ 2 - 4 * β ^ 2 * y ^ 2) := by
    have h := heatOp_comp hL (Eventually.of_forall hexp) (hexp _)
    rw [hPL, hgL] at h
    refine h.trans ?_
    rw [hw, barrier]
    ring
  have hdW : ∀ e, fderiv ℝ (barrier K β) z e = w * fderiv ℝ (barrierExponent β) z e :=
    fun e => dir_comp (hL.differentiableAt (by norm_num)) (hexp _) e
  have hgW : gradInner (barrier K β) (barrier K β) z = 4 * β ^ 2 * w ^ 2 * y ^ 2 := by
    have h : gradInner (barrier K β) (barrier K β) z
        = w ^ 2 * gradInner (barrierExponent β) (barrierExponent β) z := by
      unfold gradInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdW]
      ring
    rw [h, hgL]
    ring
  have hX : gradInner φ (barrier K β) z ≤ B * (2 * β * w * y) := by
    have h := (le_abs_self _).trans (abs_gradInner_le (v := barrier K β) hB (hgφ z))
    have hsqrt : √(gradInner (barrier K β) (barrier K β) z) = 2 * β * w * y := by
      rw [hgW, show 4 * β ^ 2 * w ^ 2 * y ^ 2 = (2 * β * w * y) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rwa [hsqrt] at h
  have hgZ : gradInner (fun y => barrier K β y + φ y) (fun y => barrier K β y + φ y) z
      = 4 * β ^ 2 * w ^ 2 * y ^ 2 + 2 * gradInner φ (barrier K β) z + gradInner φ φ z := by
    rw [← hgW]
    unfold gradInner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dir_add (hW.differentiableAt (by norm_num))
      (hφ.contDiffAt.differentiableAt (by norm_num))]
    ring
  have hPZ : heatOp (fun y => barrier K β y + φ y) z = heatOp (barrier K β) z - a z.1 := by
    rw [heatOp_add hW hφ.contDiffAt, hPφ]
    ring
  -- the main inequality
  have hquot := quotient_perturbation hβ.le hB hw0 (hBK.trans hKW) hy0 (hφB z) hX (hgφ z)
  rw [← hgZ] at hquot
  have hbar := hsize w (1 + z.2) y (by linarith) hKW hKW2
  have hmain : p / (p - 1) *
      (gradInner (fun y => barrier K β y + φ y) (fun y => barrier K β y + φ y) z
        / (w + φ z)) ≤ -heatOp (barrier K β) z := by
    have h1 := mul_le_mul_of_nonneg_left hquot (div_nonneg (by linarith) hp1.le :
      0 ≤ p / (p - 1))
    have h2 : -heatOp (barrier K β) z = p / (p - 1) * (4 * β ^ 2 * w * y ^ 2)
        + w * ((2 * β * d - 1 / 2) / (1 + z.2)
          + (β - 4 * β ^ 2 / (p - 1)) * y ^ 2) := by
      rw [hPW]
      field_simp
      ring
    rw [h2]
    linarith
  -- the heat operator of the supersolution
  have hV : 0 < boundedVar p (w + φ z) := boundedVar_pos hp' hZ0
  have hPV : heatOp (fun y => boundedVar p (barrier K β y + φ y)) z
      = -(boundedVar p (w + φ z) ^ p)
          * heatOp (fun y => barrier K β y + φ y) z
        - p * boundedVar p (w + φ z) ^ (2 * p - 1)
          * gradInner (fun y => barrier K β y + φ y) (fun y => barrier K β y + φ y) z := by
    have hev : ∀ᶠ x in 𝓝 (w + φ z), HasDerivAt (boundedVar p) (-(boundedVar p x ^ p)) x :=
      (lt_mem_nhds hZ0).mono fun x hx => hasDerivAt_boundedVar hp' hx
    exact heatOp_comp hZ hev (hasDerivAt_boundedVar_deriv hp' hZ0)
  have hVq : boundedVar p (w + φ z) ^ (2 * p - 1)
      = boundedVar p (w + φ z) ^ p * ((p - 1) * (w + φ z))⁻¹ := by
    rw [← boundedVar_rpow_sub_one hp' hZ0, ← Real.rpow_add hV]
    congr 1
    ring
  rw [hPV, hPZ, hVq]
  have hfinal := mul_le_mul_of_nonneg_left hmain (Real.rpow_pos_of_pos hV p).le
  have hrewrite : p * (boundedVar p (w + φ z) ^ p * ((p - 1) * (w + φ z))⁻¹)
        * gradInner (fun y => barrier K β y + φ y) (fun y => barrier K β y + φ y) z
      = boundedVar p (w + φ z) ^ p * (p / (p - 1) *
        (gradInner (fun y => barrier K β y + φ y) (fun y => barrier K β y + φ y) z
          / (w + φ z))) := by
    rw [mul_inv]
    ring
  rw [hrewrite]
  linarith

end OpenProblems.QEDM094

/-!
# Comparison for a truncated power

The power `s^p` is replaced by a globally Lipschitz `C¹` function that agrees
with it on `[0,M]`.  A bounded classical solution of the truncated equation that
starts between zero and a supersolution bounded by `M` stays between them, so it
solves the original equation.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- The heat operator of a difference. -/
theorem heatOp_sub {u v : Rd d × ℝ → ℝ} {z : Rd d × ℝ} (hu : ContDiffAt ℝ 2 u z)
    (hv : ContDiffAt ℝ 2 v z) :
    heatOp (fun y => v y - u y) z = heatOp v z - heatOp u z := by
  have hlin : ∀ y : ℝ, HasDerivAt (fun x : ℝ => -x) (-1) y := fun y => hasDerivAt_neg y
  have hneg : heatOp (fun y => -u y) z = -1 * heatOp u z - 0 * gradInner u u z :=
    heatOp_comp (G := fun x => -x) (G' := fun _ => -1) hu
      (Eventually.of_forall hlin) (hasDerivAt_const _ _)
  have hN : ContDiffAt ℝ 2 (fun y => -u y) z := hu.neg
  have hsum : heatOp (fun y => v y - u y) z = heatOp v z + heatOp (fun y => -u y) z := by
    simp only [sub_eq_add_neg]
    exact heatOp_add hv hN
  rw [hsum, hneg]
  ring

/-- Comparison of a subsolution and a supersolution of an equation whose
reaction term is Lipschitz in the unknown. -/
theorem le_of_subsolution_supersolution {u v : Rd d × ℝ → ℝ} {f : Rd d → ℝ → ℝ}
    {T L M : ℝ} (hu : ContDiffOn ℝ 2 u {z | 0 < z.2})
    (hv : ContDiffOn ℝ 2 v {z | 0 < z.2})
    (huc : ContinuousOn u {z | 0 ≤ z.2}) (hvc : ContinuousOn v {z | 0 ≤ z.2})
    (hbound : ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → -M ≤ v z - u z)
    (hinit : ∀ x, u (x, 0) ≤ v (x, 0))
    (hf : ∀ x s s', |f x s - f x s'| ≤ L * |s - s'|)
    (hsub : ∀ z : Rd d × ℝ, 0 < z.2 → z.2 ≤ T → heatOp u z ≤ f z.1 (u z))
    (hsup : ∀ z : Rd d × ℝ, 0 < z.2 → z.2 ≤ T → f z.1 (v z) ≤ heatOp v z)
    {z : Rd d × ℝ} (h0 : 0 ≤ z.2) (hT : z.2 ≤ T) : u z ≤ v z := by
  have h := nonneg_of_supersolution (w := fun y => v y - u y) (K := L) (hv.sub hu)
    (hvc.sub huc) hbound (fun x => sub_nonneg.mpr (hinit x))
    (fun y hy0 hyT hneg => by
      have hopen : IsOpen {z : Rd d × ℝ | 0 < z.2} :=
        isOpen_lt continuous_const continuous_snd
      have hP := heatOp_sub (hu.contDiffAt (hopen.mem_nhds hy0))
        (hv.contDiffAt (hopen.mem_nhds hy0))
      have h1 := (abs_le.mp (hf y.1 (v y) (u y))).1
      rw [abs_of_neg hneg] at h1
      have h2 := hsub y hy0 hyT
      have h3 := hsup y hy0 hyT
      have h4 : heatOp (fun y => v y - u y) y
          = dt (fun y => v y - u y) y - lap (fun y => v y - u y) y := rfl
      rw [h4] at hP
      linarith) z h0 hT
  exact sub_nonneg.mp h

/-- The slope of the truncated power. -/
noncomputable def truncatedSlope (p M s : ℝ) : ℝ := p * min (max 0 s) M ^ (p - 1)

/-- The power `s^p`, extended by `0` for `s < 0` and by its tangent line at `M`
for `s > M`.  It is defined as the integral of its slope. -/
noncomputable def truncatedPower (p M s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, truncatedSlope p M r

/-- The slope is continuous. -/
theorem continuous_truncatedSlope {p : ℝ} (hp : 1 < p) (M : ℝ) :
    Continuous (truncatedSlope p M) :=
  continuous_const.mul (((continuous_const.max continuous_id).min
    continuous_const).rpow_const fun _ => Or.inr (sub_pos.mpr hp).le)

/-- The truncated power is differentiable, with the given slope. -/
theorem hasDerivAt_truncatedPower {p : ℝ} (hp : 1 < p) (M s : ℝ) :
    HasDerivAt (truncatedPower p M) (truncatedSlope p M s) s :=
  ((continuous_truncatedSlope hp M).integral_hasStrictDerivAt 0 s).hasDerivAt

/-- The truncated power agrees with `s^p` on `[0,M]`. -/
theorem truncatedPower_eq {p M s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hsM : s ≤ M) :
    truncatedPower p M s = s ^ p := by
  have h1 : truncatedPower p M s = ∫ r in (0 : ℝ)..s, p * r ^ (p - 1) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    simp only [truncatedSlope]
    rw [max_eq_right hr.1, min_eq_left (hr.2.trans hsM)]
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [h1, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hp0, sub_zero, mul_div_cancel₀ _ hp0]

/-- The power `s^p` is Lipschitz on `[0,M]`. -/
theorem abs_rpow_sub_rpow_le {p M s s' : ℝ} (hp : 1 < p) (hs : s ∈ Icc 0 M)
    (hs' : s' ∈ Icc 0 M) : |s ^ p - s' ^ p| ≤ p * M ^ (p - 1) * |s - s'| := by
  have h := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => x ^ p) (f' := fun x => p * x ^ (p - 1)) (C := p * M ^ (p - 1))
    (fun x _ => (Real.hasDerivAt_rpow_const (Or.inr hp.le)).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (zero_le_one.trans hp.le) (Real.rpow_nonneg hx.1 _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hp.le)) (zero_le_one.trans hp.le))
    hs' hs
  simpa only [Real.norm_eq_abs] using h

/-- The truncated argument lies in `[0,M]`. -/
theorem clamp_mem {M : ℝ} (hM : 0 ≤ M) (s : ℝ) : min (max 0 s) M ∈ Icc 0 M :=
  ⟨le_min (le_max_left _ _) hM, min_le_right _ _⟩

/-- Truncation of the argument is Lipschitz. -/
theorem abs_clamp_sub_le (M s s' : ℝ) :
    |min (max 0 s) M - min (max 0 s') M| ≤ |s - s'| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- The truncated power is globally Lipschitz. -/
theorem abs_truncatedPower_sub_le {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) (s s' : ℝ) :
    |truncatedPower p M s - truncatedPower p M s'| ≤ p * M ^ (p - 1) * |s - s'| := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := truncatedPower p M) (C := p * M ^ (p - 1))
    (fun r _ => (hasDerivAt_truncatedPower hp M r).hasDerivWithinAt)
    (fun r _ => by
      obtain ⟨h1, h2⟩ := clamp_mem hM r
      rw [truncatedSlope, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg h1 _))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h1 h2 (sub_pos.mpr hp).le) hp0) (mem_univ s') (mem_univ s)
  simpa only [Real.norm_eq_abs] using h

/-- Powers with exponent at most one are Hölder continuous. -/
theorem abs_rpow_sub_rpow_le_rpow {r x y : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : |x ^ r - y ^ r| ≤ |x - y| ^ r := by
  have key : ∀ {x y : ℝ}, 0 ≤ y → y ≤ x → |x ^ r - y ^ r| ≤ |x - y| ^ r := by
    intro x y hy hyx
    have h1 := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hyx) hy hr hr1
    rw [sub_add_cancel] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx hr)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith
  rcases le_total y x with h | h
  · exact key hy h
  · rw [abs_sub_comm (x ^ r), abs_sub_comm x]
    exact key hx h

/-- The slope of the truncated power is Hölder continuous. -/
theorem exists_holder_truncatedSlope {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) :
    ∃ θ L : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 ≤ L ∧ ∀ s s' : ℝ,
      |truncatedSlope p M s' - truncatedSlope p M s| ≤ L * |s' - s| ^ θ := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hsplit : ∀ s s' : ℝ, |truncatedSlope p M s' - truncatedSlope p M s|
      = p * |min (max 0 s') M ^ (p - 1) - min (max 0 s) M ^ (p - 1)| := by
    intro s s'
    unfold truncatedSlope
    rw [← mul_sub, abs_mul, abs_of_nonneg hp0]
  rcases le_or_gt (p - 1) 1 with h | h
  · refine ⟨p - 1, p, hp1, h, hp0, fun s s' => ?_⟩
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    exact (abs_rpow_sub_rpow_le_rpow hp1.le h (clamp_mem hM s').1
      (clamp_mem hM s).1).trans
        (Real.rpow_le_rpow (abs_nonneg _) (abs_clamp_sub_le M s' s) hp1.le)
  · have hc : 0 ≤ (p - 1) * M ^ (p - 1 - 1) :=
      mul_nonneg hp1.le (Real.rpow_nonneg hM _)
    refine ⟨1, p * ((p - 1) * M ^ (p - 1 - 1)), one_pos, le_rfl, mul_nonneg hp0 hc,
      fun s s' => ?_⟩
    rw [hsplit, Real.rpow_one, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    exact (abs_rpow_sub_rpow_le h (clamp_mem hM s') (clamp_mem hM s)).trans
      (mul_le_mul_of_nonneg_left (abs_clamp_sub_le M s' s) hc)

/-- A bounded solution of the truncated equation that starts between zero and a
supersolution bounded by `M` stays between zero and that supersolution. -/
theorem truncated_solution_bounds {u ubar : Rd d × ℝ → ℝ} {a : Rd d → ℝ}
    {p M A T R : ℝ} (hp : 1 < p) (hM : 0 ≤ M) (ha : ∀ x, |a x| ≤ A)
    (hu : ContDiffOn ℝ 2 u {z | 0 < z.2}) (huc : ContinuousOn u {z | 0 ≤ z.2})
    (hub : ∀ z : Rd d × ℝ, 0 ≤ z.2 → z.2 ≤ T → |u z| ≤ R)
    (hbar : ∀ z : Rd d × ℝ, 0 ≤ z.2 → ContDiffAt ℝ 2 ubar z ∧ 0 < ubar z ∧ ubar z ≤ M ∧
      a z.1 * ubar z ^ p ≤ heatOp ubar z)
    (hinit0 : ∀ x, 0 ≤ u (x, 0)) (hinit : ∀ x, u (x, 0) ≤ ubar (x, 0))
    (heq : ∀ z : Rd d × ℝ, 0 < z.2 → heatOp u z = a z.1 * truncatedPower p M (u z))
    {z : Rd d × ℝ} (h0 : 0 ≤ z.2) (hT : z.2 ≤ T) : 0 ≤ u z ∧ u z ≤ ubar z := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  have hlip : ∀ (x : Rd d) (s s' : ℝ),
      |a x * truncatedPower p M s - a x * truncatedPower p M s'|
        ≤ A * (p * M ^ (p - 1)) * |s - s'| := by
    intro x s s'
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul (ha x) (abs_truncatedPower_sub_le hp hM s s') (abs_nonneg _) hA
  constructor
  · -- comparison with the zero solution
    have hzero : ∀ y : Rd d × ℝ, heatOp (fun _ : Rd d × ℝ => (0 : ℝ)) y = 0 := by
      intro y
      unfold heatOp dt lap
      simp
    refine le_of_subsolution_supersolution (u := fun _ => 0) (v := u) (M := R)
      (f := fun x s => a x * truncatedPower p M s) contDiffOn_const hu
      continuousOn_const huc (fun y hy0 hyT => ?_) hinit0 hlip
      (fun y _ _ => ?_) (fun y hy0 _ => (heq y hy0).ge) h0 hT
    · rw [sub_zero]
      exact (abs_le.mp (hub y hy0 hyT)).1
    · rw [hzero, truncatedPower_eq hp le_rfl hM,
        Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero]
  · refine le_of_subsolution_supersolution (u := u) (v := ubar) (M := R)
      (f := fun x s => a x * truncatedPower p M s) hu
      (fun y hy => (hbar y (le_of_lt hy)).1.contDiffWithinAt) huc
      (fun y hy => (hbar y hy).1.continuousAt.continuousWithinAt)
      (fun y hy0 hyT => ?_) hinit hlip (fun y hy0 _ => (heq y hy0).le)
      (fun y hy0 _ => ?_) h0 hT
    · have h1 := (abs_le.mp (hub y hy0 hyT)).2
      have h2 := (hbar y hy0).2.1
      linarith
    · obtain ⟨-, hpos, hle, hsup⟩ := hbar y hy0.le
      rw [truncatedPower_eq hp hpos.le hle]
      exact hsup

end OpenProblems.QEDM094

/-!
# Integrals of derivatives of periodic functions

The integral over the unit cube of a partial derivative of a `C¹` function that
is periodic with respect to the integer lattice is zero.
-/

open MeasureTheory Set

namespace OpenProblems.QEDM094

/-- A `C¹` function on `ℝ^(n+1)` with period one in the direction `i` has a
partial derivative in that direction with integral zero over the unit cube. -/
theorem integral_partial_eq_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin (n + 1) → ℝ) → E} (hf : ContDiff ℝ 1 f)
    (i : Fin (n + 1)) (hper : ∀ x, f (x + Pi.single i (1 : ℝ)) = f x) :
    ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, fderiv ℝ f x (Pi.single i (1 : ℝ)) = 0 := by
  classical
  -- the vector field with the single nonzero component `f` in direction `i`
  let F : (Fin (n + 1) → ℝ) → Fin (n + 1) → E := fun x => Pi.single i (f x)
  let L : E →L[ℝ] (Fin (n + 1) → E) := ContinuousLinearMap.single ℝ (fun _ => E) i
  have hdiv : ∀ x, ∑ j, (L.comp (fderiv ℝ f x)) (Pi.single j (1 : ℝ)) j
      = fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
    intro x
    rw [Finset.sum_eq_single i]
    · simp [L]
    · intro j _ hj
      simp [L, hj]
    · simp
  have hcont : Continuous fun x => fderiv ℝ f x (Pi.single i (1 : ℝ)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_divergence_of_hasFDerivAt_off_countable
    (a := (0 : Fin (n + 1) → ℝ)) (b := 1) zero_le_one F
    (fun x => L.comp (fderiv ℝ f x)) ∅ countable_empty
    ((L.continuous.comp hf.continuous).continuousOn)
    (fun x _ => L.hasFDerivAt.comp x (hf.differentiable one_ne_zero x).hasFDerivAt)
    (by
      simp_rw [hdiv]
      exact hcont.continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [hdiv] at h
  rw [h]
  -- opposite faces cancel
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [sub_eq_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hshift : (Fin.insertNth j (1 : ℝ) y : Fin (n + 1) → ℝ)
        = Fin.insertNth j (0 : ℝ) y + Pi.single j (1 : ℝ) := by
      ext k
      refine Fin.succAboveCases j ?_ (fun k => ?_) k
      · simp
      · simp [Fin.succAbove_ne]
    simp only [F, Pi.single_eq_same, Pi.one_apply, Pi.zero_apply]
    rw [hshift, hper]
  · simp [F, hj]

end OpenProblems.QEDM094

/-!
# Decay of the Fourier coefficients of smooth periodic functions

For a smooth function on `ℝ^(n+1)` with period one in each coordinate,
integration by parts shows that its Fourier coefficients decay faster than any
power of `|k|²`.
-/

open MeasureTheory Set Complex

namespace OpenProblems.QEDM094

variable {n : ℕ}

/-- The character `exp(2πi k·x)`. -/
noncomputable def character (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ∑ j, (k j : ℂ) * (x j : ℂ))

/-- Characters have absolute value one. -/
theorem norm_character (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    ‖character k x‖ = 1 := by
  have h : 2 * Real.pi * I * ∑ j, (k j : ℂ) * (x j : ℂ)
      = ((2 * Real.pi * ∑ j, (k j : ℝ) * x j : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [character, h, Complex.norm_exp_ofReal_mul_I]

/-- Characters have period one in each coordinate. -/
theorem character_periodic (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : character k (x + Pi.single i (1 : ℝ)) = character k x := by
  have h : ∑ j, (k j : ℂ) * ((x + (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) j : ℂ)
      = ∑ j, (k j : ℂ) * (x j : ℂ) + (k i : ℂ) := by
    have hj : ∀ j, (k j : ℂ) * ((x + (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) j : ℂ)
        = (k j : ℂ) * (x j : ℂ) + if j = i then (k j : ℂ) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [mul_add]
      · simp [hji]
    simp_rw [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold character
  rw [h, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * I * (k i : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I (k i)
  rw [h1, mul_one]

/-- Characters are smooth. -/
theorem contDiff_character (k : Fin (n + 1) → ℤ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (character k) := by
  have h : ∀ j, ContDiff ℝ m fun x : Fin (n + 1) → ℝ => (x j : ℂ) := fun j =>
    Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ j)
  unfold character
  exact (contDiff_const.mul
    (ContDiff.sum fun j _ => contDiff_const.mul (h j))).cexp

/-- The partial derivative of a character. -/
theorem fderiv_character (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    fderiv ℝ (character k) x (Pi.single i (1 : ℝ))
      = 2 * Real.pi * I * (k i : ℂ) * character k x := by
  have hpath : HasDerivAt (fun s : ℝ => x + s • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))
      (Pi.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)).const_add x
  have hd : HasFDerivAt (character k) (fderiv ℝ (character k) x)
      (x + (0 : ℝ) • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) := by
    simpa using ((contDiff_character k (m := 1)).differentiable one_ne_zero x).hasFDerivAt
  have h1 := hd.comp_hasDerivAt 0 hpath
  have hline : ∀ s : ℝ, character k (x + s • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ))
      = character k x * Complex.exp ((s : ℂ) * (2 * Real.pi * I * (k i : ℂ))) := by
    intro s
    have hj : ∀ j, (k j : ℂ)
        * ((x + s • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) j : ℂ)
        = (k j : ℂ) * (x j : ℂ) + if j = i then (k j : ℂ) * (s : ℂ) else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp [mul_add]
      · simp [hji]
    unfold character
    rw [← Complex.exp_add]
    congr 1
    simp_rw [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have h2 : HasDerivAt (fun s : ℝ =>
      character k x * Complex.exp ((s : ℂ) * (2 * Real.pi * I * (k i : ℂ))))
      (character k x * (2 * Real.pi * I * (k i : ℂ))) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      (2 * Real.pi * I * (k i : ℂ))).cexp).const_mul (character k x)
    refine h.congr_deriv ?_
    simp
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hline))
  rw [h3]
  ring

/-- The Fourier coefficient over the unit cube. -/
noncomputable def coeff (f : (Fin (n + 1) → ℝ) → ℂ) (k : Fin (n + 1) → ℤ) : ℂ :=
  ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, f x * character (-k) x

/-- Integration by parts: the coefficients of a partial derivative. -/
theorem coeff_partial {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (k : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    coeff (fun x => fderiv ℝ f x (Pi.single i (1 : ℝ))) k
      = 2 * Real.pi * I * (k i : ℂ) * coeff f k := by
  have hc : ContDiff ℝ 1 (character (-k)) := contDiff_character _
  have hzero := integral_partial_eq_zero (hf.mul hc) i fun x => by
    rw [hper, character_periodic]
  have hprod : ∀ x, fderiv ℝ (fun x => f x * character (-k) x) x (Pi.single i (1 : ℝ))
      = fderiv ℝ f x (Pi.single i (1 : ℝ)) * character (-k) x
        - 2 * Real.pi * I * (k i : ℂ) * (f x * character (-k) x) := by
    intro x
    rw [fderiv_fun_mul (hf.differentiable one_ne_zero x)
      (hc.differentiable one_ne_zero x)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      fderiv_character, Pi.neg_apply, Int.cast_neg]
    ring
  have hint1 : IntegrableOn (fun x => fderiv ℝ f x (Pi.single i (1 : ℝ))
      * character (-k) x) (Icc (0 : Fin (n + 1) → ℝ) 1) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hc.continuous).continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun x => 2 * Real.pi * I * (k i : ℂ)
      * (f x * character (-k) x)) (Icc (0 : Fin (n + 1) → ℝ) 1) :=
    (continuous_const.mul
      (hf.continuous.mul hc.continuous)).continuousOn.integrableOn_compact isCompact_Icc
  simp_rw [hprod] at hzero
  rw [integral_sub hint1 hint2, sub_eq_zero, integral_const_mul] at hzero
  exact hzero

/-- The spatial Laplacian of a complex-valued function. -/
noncomputable def laplace (f : (Fin (n + 1) → ℝ) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x (Pi.single i (1 : ℝ))

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_partial {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (e : Fin (n + 1) → ℝ) (m : ℕ) : ContDiff ℝ m fun x => fderiv ℝ f x e :=
  ((hf (m + 1)).fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- A partial derivative of a periodic function is periodic. -/
theorem partial_periodic {f : (Fin (n + 1) → ℝ) → ℂ}
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (e x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    fderiv ℝ f (x + Pi.single i (1 : ℝ)) e = fderiv ℝ f x e := by
  have h : (fun y => f (y + Pi.single i (1 : ℝ))) = f := funext fun y => hper y i
  rw [← fderiv_comp_add_right, h]

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_laplace {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (m : ℕ) : ContDiff ℝ m (laplace f) :=
  ContDiff.sum fun _ _ => contDiff_partial (contDiff_partial hf _) _ m

/-- The Laplacian of a periodic function is periodic. -/
theorem laplace_periodic {f : (Fin (n + 1) → ℝ) → ℂ}
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    laplace f (x + Pi.single i (1 : ℝ)) = laplace f x :=
  Finset.sum_congr rfl fun _ _ => partial_periodic (partial_periodic hper _) _ _ _

/-- The number `4π² |k|²`. -/
noncomputable def freqSq (k : Fin (n + 1) → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * ∑ j, (k j : ℝ) ^ 2

/-- The coefficients of the Laplacian. -/
theorem coeff_laplace {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (k : Fin (n + 1) → ℤ) : coeff (laplace f) k = -(freqSq k : ℂ) * coeff f k := by
  have hone : ∀ g : (Fin (n + 1) → ℝ) → ℂ, (∀ m : ℕ, ContDiff ℝ m g) → ContDiff ℝ 1 g :=
    fun g hg => by exact_mod_cast hg 1
  have hterm : ∀ i : Fin (n + 1),
      coeff (fun x => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x
        (Pi.single i (1 : ℝ))) k = (2 * Real.pi * I * (k i : ℂ)) ^ 2 * coeff f k := by
    intro i
    rw [coeff_partial (hone _ (contDiff_partial hf _)) (partial_periodic hper _),
      coeff_partial (hone _ hf) hper]
    ring
  have hsum : coeff (laplace f) k = ∑ i : Fin (n + 1),
      coeff (fun x => fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i (1 : ℝ))) x
        (Pi.single i (1 : ℝ))) k := by
    unfold coeff laplace
    simp_rw [Finset.sum_mul]
    refine integral_finsetSum _ fun i _ => ?_
    exact ((contDiff_partial (contDiff_partial hf _) _ 0).continuous.mul
      (contDiff_character (-k) (m := 0)).continuous).continuousOn.integrableOn_compact
        isCompact_Icc
  rw [hsum]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  congr 1
  have hsq : ∀ i : Fin (n + 1), (2 * Real.pi * I * (k i : ℂ)) ^ 2
      = -(4 * (Real.pi : ℂ) ^ 2) * (k i : ℂ) ^ 2 := by
    intro i
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k i : ℂ) ^ 2) * Complex.I_sq
  simp_rw [hsq]
  rw [← Finset.mul_sum, freqSq]
  push_cast
  ring

/-- The Fourier coefficients are bounded by the integral of `‖f‖`. -/
theorem exists_norm_coeff_le (f : (Fin (n + 1) → ℝ) → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖coeff f k‖ ≤ C := by
  refine ⟨∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, ‖f x‖,
    integral_nonneg fun x => norm_nonneg _, fun k => ?_⟩
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [norm_mul, norm_character, mul_one]

/-- The Fourier coefficients of a smooth periodic function decay faster than any
power of the frequency. -/
theorem exists_freqSq_pow_mul_coeff_le (N : ℕ) : ∀ {f : (Fin (n + 1) → ℝ) → ℂ},
    (∀ m : ℕ, ContDiff ℝ m f) →
    (∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, freqSq k ^ N * ‖coeff f k‖ ≤ C := by
  induction N with
  | zero =>
    intro f _ _
    obtain ⟨C, hC, h⟩ := exists_norm_coeff_le f
    exact ⟨C, hC, fun k => by simpa using h k⟩
  | succ N ih =>
    intro f hf hper
    obtain ⟨C, hC, h⟩ := ih (contDiff_laplace hf) (laplace_periodic hper)
    refine ⟨C, hC, fun k => ?_⟩
    have hk : 0 ≤ freqSq k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have h1 := h k
    rw [coeff_laplace hf hper, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hk] at h1
    rw [pow_succ, mul_assoc]
    exact h1

end OpenProblems.QEDM094

/-!
# Fourier series with rapidly decreasing coefficients

A Fourier series whose coefficients decrease faster than any power of the
frequency is smooth and periodic, and it can be differentiated term by term.
-/

open Set Filter Topology Complex

namespace OpenProblems.QEDM094

variable {n : ℕ}

/-- The weight `1 + ∑ kⱼ²`. -/
noncomputable def weight (k : Fin (n + 1) → ℤ) : ℝ := 1 + ∑ j, (k j : ℝ) ^ 2

/-- The weight is at least one. -/
theorem one_le_weight (k : Fin (n + 1) → ℤ) : 1 ≤ weight k :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Each coordinate is bounded by the weight. -/
theorem abs_coord_le_weight (k : Fin (n + 1) → ℤ) (i : Fin (n + 1)) :
    |(k i : ℝ)| ≤ weight k := by
  have h1 : (k i : ℝ) ^ 2 ≤ ∑ j, (k j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : |(k i : ℝ)| ≤ 1 + (k i : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|(k i : ℝ)| - 1), abs_nonneg (k i : ℝ)]
  unfold weight
  linarith

/-- Coefficients that decrease faster than any power of the weight. -/
def RapidDecay (c : (Fin (n + 1) → ℤ) → ℂ) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k, weight k ^ N * ‖c k‖ ≤ C

/-- Products of summable nonnegative sequences are summable over `ℤ^m`. -/
theorem summable_pi_prod {g : ℤ → ℝ} (hg0 : ∀ a, 0 ≤ g a) (hg : Summable g) (m : ℕ) :
    Summable fun k : Fin m → ℤ => ∏ j, g (k j) := by
  induction m with
  | zero => exact Summable.of_finite
  | succ m ih =>
    have h := hg.mul_of_nonneg ih hg0 fun k => Finset.prod_nonneg fun j _ => hg0 (k j)
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ℤ).summable_iff]
    refine h.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- The sequence `1 / (1 + a²)` is summable over the integers. -/
theorem summable_inv_one_add_sq : Summable fun a : ℤ => (1 + (a : ℝ) ^ 2)⁻¹ := by
  have h : Summable fun a : ℤ => 1 / (a : ℝ) ^ 2 :=
    Real.summable_one_div_int_pow.mpr one_lt_two
  refine Summable.of_norm_bounded_eventually h ?_
  have hfin : ({0} : Set ℤ).Finite := finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with a ha
  have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hpos : 0 < (a : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
  exact inv_anti₀ hpos (by linarith)

/-- The sequence `weight k ^ (-(n+1))` is summable. -/
theorem summable_inv_weight_pow :
    Summable fun k : Fin (n + 1) → ℤ => (weight k ^ (n + 1))⁻¹ := by
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    (summable_pi_prod (fun a : ℤ => by positivity) summable_inv_one_add_sq (n + 1))
  · exact inv_nonneg.mpr (pow_nonneg (zero_le_one.trans (one_le_weight k)) _)
  · rw [Finset.prod_inv_distrib]
    refine inv_anti₀ (Finset.prod_pos fun j _ => by positivity) ?_
    calc ∏ j, (1 + (k j : ℝ) ^ 2) ≤ ∏ _j : Fin (n + 1), weight k := by
          refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
          exact add_le_add_right (Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) 1
      _ = weight k ^ (n + 1) := by simp

/-- Rapidly decreasing coefficients are summable. -/
theorem RapidDecay.summable_norm {c : (Fin (n + 1) → ℤ) → ℂ} (hc : RapidDecay c) :
    Summable fun k => ‖c k‖ := by
  obtain ⟨C, -, h⟩ := hc (n + 1)
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_inv_weight_pow.mul_left C)
  have hw : 0 < weight k ^ (n + 1) :=
    pow_pos (zero_lt_one.trans_le (one_le_weight k)) _
  rw [← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]
  exact h k

/-- Multiplying by a factor of polynomial growth keeps rapid decay. -/
theorem RapidDecay.mul_of_le {c : (Fin (n + 1) → ℤ) → ℂ} (hc : RapidDecay c)
    {b : (Fin (n + 1) → ℤ) → ℂ} {K : ℝ} (hK : 0 ≤ K) (hb : ∀ k, ‖b k‖ ≤ K * weight k) :
    RapidDecay fun k => b k * c k := by
  intro N
  obtain ⟨C, hC, h⟩ := hc (N + 1)
  refine ⟨K * C, mul_nonneg hK hC, fun k => ?_⟩
  have hw : 0 ≤ weight k := zero_le_one.trans (one_le_weight k)
  rw [norm_mul]
  calc weight k ^ N * (‖b k‖ * ‖c k‖)
      ≤ weight k ^ N * (K * weight k * ‖c k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)) (pow_nonneg hw _)
    _ = K * (weight k ^ (N + 1) * ‖c k‖) := by ring
    _ ≤ K * C := mul_le_mul_of_nonneg_left (h k) hK

/-- The coefficients of the `i`-th partial derivative. -/
noncomputable def partialCoeff (i : Fin (n + 1)) (c : (Fin (n + 1) → ℤ) → ℂ)
    (k : Fin (n + 1) → ℤ) : ℂ := 2 * Real.pi * I * (k i : ℂ) * c k

/-- Rapid decay is kept by `partialCoeff`. -/
theorem RapidDecay.partialDeriv {c : (Fin (n + 1) → ℤ) → ℂ} (hc : RapidDecay c)
    (i : Fin (n + 1)) : RapidDecay (partialCoeff i c) := by
  refine hc.mul_of_le (K := 2 * Real.pi) (by positivity) fun k => ?_
  have h : ‖2 * (Real.pi : ℂ) * I * (k i : ℂ)‖ = 2 * Real.pi * |(k i : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_intCast, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one]
  rw [h]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_weight k i) (by positivity)

/-- The Fourier series with coefficients `c`. -/
noncomputable def series (c : (Fin (n + 1) → ℤ) → ℂ) (x : Fin (n + 1) → ℝ) : ℂ :=
  ∑' k, c k * character k x

/-- The terms of the series are summable. -/
theorem RapidDecay.summable {c : (Fin (n + 1) → ℤ) → ℂ} (hc : RapidDecay c)
    (x : Fin (n + 1) → ℝ) : Summable fun k => c k * character k x := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_character, mul_one] using hc.summable_norm

/-- A Fourier series is periodic. -/
theorem series_periodic (c : (Fin (n + 1) → ℤ) → ℂ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : series c (x + Pi.single i (1 : ℝ)) = series c x := by
  unfold series
  simp_rw [character_periodic]

/-- A linear map on `ℝ^(n+1)` is determined by its values on the basis. -/
theorem linear_eq_sum (L : (Fin (n + 1) → ℝ) →L[ℝ] ℂ) :
    L = ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
      i).smulRight (L (Pi.single i (1 : ℝ))) := by
  ext x
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) :=
    pi_eq_sum_univ' x |>.trans (Finset.sum_congr rfl fun i _ => by
      congr 1)
  conv_lhs => rw [hx, map_sum]
  simp

/-- The norm of a linear map is at most the sum of the norms of its values on
the basis. -/
theorem norm_linear_le (L : (Fin (n + 1) → ℝ) →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ i, ‖L (Pi.single i (1 : ℝ))‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  conv_lhs => rw [linear_eq_sum L]
  rw [sum_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (norm_nonneg _)

/-- The series is differentiable, and its partial derivatives are the series
with coefficients `partialCoeff`. -/
theorem RapidDecay.hasFDerivAt {c : (Fin (n + 1) → ℤ) → ℂ} (hc : RapidDecay c)
    (x : Fin (n + 1) → ℝ) : DifferentiableAt ℝ (series c) x ∧
      ∀ i, fderiv ℝ (series c) x (Pi.single i (1 : ℝ)) = series (partialCoeff i c) x := by
  have hchar : ∀ (k : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℝ),
      HasFDerivAt (character k) (fderiv ℝ (character k) y) y := fun k y =>
    ((contDiff_character k (m := 1)).differentiable one_ne_zero y).hasFDerivAt
  have hterm : ∀ (k : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℝ),
      HasFDerivAt (fun y => c k * character k y) (c k • fderiv ℝ (character k) y) y :=
    fun k y => (hchar k y).const_mul (c k)
  have hvalue : ∀ (k : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)),
      (c k • fderiv ℝ (character k) y) (Pi.single i (1 : ℝ))
        = partialCoeff i c k * character k y := by
    intro k y i
    rw [smul_apply, fderiv_character, smul_eq_mul, partialCoeff]
    ring
  have hsum : Summable fun k => ∑ i, ‖partialCoeff i c k‖ :=
    summable_sum fun i _ => (hc.partialDeriv i).summable_norm
  have hbound : ∀ (k : Fin (n + 1) → ℤ) (y : Fin (n + 1) → ℝ),
      ‖c k • fderiv ℝ (character k) y‖ ≤ ∑ i, ‖partialCoeff i c k‖ := by
    intro k y
    refine (norm_linear_le _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [hvalue, norm_mul, norm_character, mul_one]
  have hd : HasFDerivAt (series c) (∑' k, c k • fderiv ℝ (character k) x) x :=
    hasFDerivAt_tsum hsum hterm hbound (hc.summable x) x
  refine ⟨hd.differentiableAt, fun i => ?_⟩
  have hs : Summable fun k => c k • fderiv ℝ (character k) x :=
    Summable.of_norm_bounded hsum fun k => hbound k x
  rw [hd.fderiv]
  have happly := (ContinuousLinearMap.apply ℝ ℂ
    (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at happly
  rw [happly]
  exact tsum_congr fun k => hvalue k x i

/-- A series with rapidly decreasing coefficients is smooth. -/
theorem contDiff_series (m : ℕ) : ∀ {c : (Fin (n + 1) → ℤ) → ℂ}, RapidDecay c →
    ContDiff ℝ m (series c) := by
  induction m with
  | zero =>
    intro c hc
    exact contDiff_zero.mpr
      (continuous_iff_continuousAt.mpr fun x => (hc.hasFDerivAt x).1.continuousAt)
  | succ m ih =>
    intro c hc
    have hfd : fderiv ℝ (series c) = fun x =>
        ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
          i).smulRight (series (partialCoeff i c) x) := by
      funext x
      rw [linear_eq_sum (fderiv ℝ (series c) x)]
      exact Finset.sum_congr rfl fun i _ => by rw [(hc.hasFDerivAt x).2 i]
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hc.hasFDerivAt x).1, fun h => by simp at h, ?_⟩
    rw [hfd]
    exact ContDiff.sum fun i _ =>
      contDiff_const.smulRight (ih (hc.partialDeriv i))

/-- The Laplacian acts on the coefficients by `-4π²|k|²`. -/
theorem laplace_series {c : (Fin (n + 1) → ℤ) → ℂ} (hc : RapidDecay c)
    (x : Fin (n + 1) → ℝ) :
    laplace (series c) x = series (fun k => -(freqSq k : ℂ) * c k) x := by
  have hterm : ∀ i : Fin (n + 1),
      fderiv ℝ (fun y => fderiv ℝ (series c) y (Pi.single i (1 : ℝ))) x
        (Pi.single i (1 : ℝ)) = series (partialCoeff i (partialCoeff i c)) x := by
    intro i
    rw [funext fun y => (hc.hasFDerivAt y).2 i]
    exact ((hc.partialDeriv i).hasFDerivAt x).2 i
  unfold laplace
  simp_rw [hterm]
  unfold series
  rw [← Summable.tsum_finsetSum fun i _ =>
    ((hc.partialDeriv i).partialDeriv i).summable x]
  refine tsum_congr fun k => ?_
  rw [← Finset.sum_mul]
  congr 1
  have hsq : ∀ i : Fin (n + 1), partialCoeff i (partialCoeff i c) k
      = -(4 * (Real.pi : ℂ) ^ 2) * (k i : ℂ) ^ 2 * c k := by
    intro i
    unfold partialCoeff
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * (k i : ℂ) ^ 2 * c k) * Complex.I_sq
  simp_rw [hsq]
  rw [← Finset.sum_mul, ← Finset.mul_sum, freqSq]
  push_cast
  ring

/-- The coefficients of a smooth periodic function decrease rapidly. -/
theorem rapidDecay_coeff {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x) :
    RapidDecay (coeff f) := by
  intro N
  obtain ⟨C₀, hC₀, h₀⟩ := exists_freqSq_pow_mul_coeff_le 0 hf hper
  obtain ⟨C, hC, h⟩ := exists_freqSq_pow_mul_coeff_le N hf hper
  refine ⟨2 ^ N * (C₀ + C), by positivity, fun k => ?_⟩
  have hs : 0 ≤ ∑ j, (k j : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfreq : ∑ j, (k j : ℝ) ^ 2 ≤ freqSq k := by
    have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    exact le_mul_of_one_le_left hs hpi
  have hfreq0 : 0 ≤ freqSq k := hs.trans hfreq
  have hpow : weight k ^ N ≤ 2 ^ N * (1 + freqSq k ^ N) := by
    have h1 : weight k ≤ 2 * max 1 (freqSq k) := by
      have h2 := le_max_left 1 (freqSq k)
      have h3 := le_max_right 1 (freqSq k)
      unfold weight
      linarith
    have h4 : max 1 (freqSq k) ^ N ≤ 1 + freqSq k ^ N := by
      rcases max_cases 1 (freqSq k) with ⟨h5, -⟩ | ⟨h5, -⟩
      · rw [h5, one_pow]
        exact le_add_of_nonneg_right (pow_nonneg hfreq0 N)
      · rw [h5]
        exact le_add_of_nonneg_left zero_le_one
    calc weight k ^ N ≤ (2 * max 1 (freqSq k)) ^ N :=
          pow_le_pow_left₀ (zero_le_one.trans (one_le_weight k)) h1 N
      _ = 2 ^ N * max 1 (freqSq k) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (1 + freqSq k ^ N) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h₀k := h₀ k
  rw [pow_zero, one_mul] at h₀k
  calc weight k ^ N * ‖coeff f k‖
      ≤ 2 ^ N * (1 + freqSq k ^ N) * ‖coeff f k‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 2 ^ N * (‖coeff f k‖ + freqSq k ^ N * ‖coeff f k‖) := by ring
    _ ≤ 2 ^ N * (C₀ + C) :=
        mul_le_mul_of_nonneg_left (add_le_add h₀k (h k)) (by positivity)

end OpenProblems.QEDM094

/-!
# The Poisson equation for periodic functions

A smooth function on `ℝ^(n+1)` that has period one in each coordinate is the sum
of its Fourier series.  If its mean is zero, it is the Laplacian of a smooth
periodic function.
-/

open MeasureTheory Set Filter Topology Complex

namespace OpenProblems.QEDM094

variable {n : ℕ}

/-- The quotient map from `ℝ^(n+1)` to the torus. -/
def toTorus (x : Fin (n + 1) → ℝ) : UnitAddTorus (Fin (n + 1)) :=
  fun i => (x i : UnitAddCircle)

/-- The map to the torus is an open quotient map. -/
theorem isOpenQuotientMap_toTorus :
    IsOpenQuotientMap (toTorus : (Fin (n + 1) → ℝ) → UnitAddTorus (Fin (n + 1))) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

/-- A periodic function takes equal values at points with the same image in the
torus. -/
theorem eq_of_toTorus_eq {E : Type*} {f : (Fin (n + 1) → ℝ) → E}
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    {x y : Fin (n + 1) → ℝ} (h : toTorus x = toTorus y) : f x = f y := by
  classical
  -- the difference has integer coordinates
  have hint : ∀ i, ∃ m : ℤ, (m : ℝ) = x i - y i := by
    intro i
    have h1 : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, sub_eq_zero]
      exact congrFun h i
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h1
    exact ⟨m, by simpa using hm⟩
  choose m hm using hint
  -- integer translations do not change the value
  have hshift : ∀ s : Finset (Fin (n + 1)),
      f (y + ∑ i ∈ s, m i • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)) = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hp : Function.Periodic f (Pi.single i (1 : ℝ)) := fun z => hper z i
      rw [Finset.sum_insert hi, add_comm (m i • _), ← add_assoc, hp.zsmul (m i), ih]
  have hx : x = y + ∑ i, m i • (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) := by
    ext j
    rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [hm]
    · intro i _ hi
      simp [hi.symm]
    · simp
  rw [hx, hshift]

/-- The continuous function on the torus defined by a periodic function. -/
theorem exists_torus_function {f : (Fin (n + 1) → ℝ) → ℂ} (hf : Continuous f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x) :
    ∃ F : C(UnitAddTorus (Fin (n + 1)), ℂ), ∀ x, F (toTorus x) = f x := by
  have hq := isOpenQuotientMap_toTorus (n := n)
  have hF : ∀ x, f (Function.surjInv hq.surjective (toTorus x)) = f x := fun x =>
    eq_of_toTorus_eq hper (Function.surjInv_eq hq.surjective (toTorus x))
  refine ⟨⟨fun t => f (Function.surjInv hq.surjective t), ?_⟩, hF⟩
  rw [hq.isQuotientMap.continuous_iff]
  exact hf.congr fun x => (hF x).symm

/-- The monomials on the torus are the characters. -/
theorem mFourier_toTorus (k : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℝ) :
    UnitAddTorus.mFourier k (toTorus x) = character k x := by
  have h : ∀ i, fourier (k i) (toTorus x i)
      = Complex.exp (2 * Real.pi * I * ((k i : ℂ) * (x i : ℂ))) := by
    intro i
    refine (fourier_coe_apply (T := 1) (n := k i) (x := x i)).trans ?_
    congr 1
    push_cast
    ring
  have hprod : UnitAddTorus.mFourier k (toTorus x)
      = ∏ i, fourier (k i) (toTorus x i) := rfl
  rw [hprod]
  simp_rw [h]
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  rfl

/-- A smooth periodic function is the sum of its Fourier series. -/
theorem series_coeff {f : (Fin (n + 1) → ℝ) → ℂ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (x : Fin (n + 1) → ℝ) : series (coeff f) x = f x := by
  obtain ⟨F, hF⟩ := exists_torus_function (hf 0).continuous hper
  have hcoeff : ∀ k, UnitAddTorus.mFourierCoeff F k = coeff f k := by
    intro k
    rw [UnitAddTorus.mFourierCoeff_eq_integral F k 0]
    have hset : {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin (n + 1) → ℝ) i)
        ((0 : Fin (n + 1) → ℝ) i + 1)}
          =ᵐ[volume] Icc (0 : Fin (n + 1) → ℝ) 1 := by
      have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin (n + 1) => volume)
        (f := (0 : Fin (n + 1) → ℝ)) (g := 1)
      rw [← volume_pi] at h
      have heq : {x : Fin (n + 1) → ℝ | ∀ i, x i ∈ Ioc ((0 : Fin (n + 1) → ℝ) i)
          ((0 : Fin (n + 1) → ℝ) i + 1)}
            = univ.pi fun i => Ioc ((0 : Fin (n + 1) → ℝ) i) ((1 : Fin (n + 1) → ℝ) i) := by
        ext y
        simp only [mem_ofPred_eq, mem_univ_pi, Pi.zero_apply, Pi.one_apply, zero_add]
      rw [heq]
      exact h
    rw [setIntegral_congr_set hset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have h1 : UnitAddTorus.mFourier (-k) (fun i => (y i : UnitAddCircle))
        = character (-k) y := mFourier_toTorus (-k) y
    have h2 : F (fun i => (y i : UnitAddCircle)) = f y := hF y
    simp only [h1, h2, smul_eq_mul]
    ring
  have hsum : Summable (UnitAddTorus.mFourierCoeff F) := by
    rw [funext hcoeff]
    exact (rapidDecay_coeff hf hper).summable_norm.of_norm
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum (toTorus x)
  simp_rw [hcoeff, mFourier_toTorus, hF, smul_eq_mul] at h
  exact h.tsum_eq

/-- The frequency `4π²|k|²` vanishes only at zero, and is at least one elsewhere. -/
theorem one_le_freqSq {k : Fin (n + 1) → ℤ} (hk : k ≠ 0) : 1 ≤ freqSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    have hi' : k i ≠ 0 := hi
    have h : 1 ≤ k i ^ 2 := Order.one_le_iff_pos.mpr (by positivity)
    exact_mod_cast h
  have h2 : (k i : ℝ) ^ 2 ≤ ∑ j, (k j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hpi : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  exact one_le_mul_of_one_le_of_one_le hpi (h1.trans h2)

/-- The directional derivative of a real part. -/
theorem fderiv_re {g : (Fin (n + 1) → ℝ) → ℂ} {x : Fin (n + 1) → ℝ}
    (hg : DifferentiableAt ℝ g x) (e : Fin (n + 1) → ℝ) :
    fderiv ℝ (fun y => (g y).re) x e = (fderiv ℝ g x e).re := by
  have h : HasFDerivAt (fun y => (g y).re) (Complex.reCLM.comp (fderiv ℝ g x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- A smooth periodic function with mean zero is the Laplacian of a smooth
periodic function. -/
theorem exists_periodic_potential {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (hmean : ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, f x = 0) :
    ∃ φ : (Fin (n + 1) → ℝ) → ℝ, (∀ m : ℕ, ContDiff ℝ m φ) ∧
      (∀ x (i : Fin (n + 1)), φ (x + Pi.single i (1 : ℝ)) = φ x) ∧
      ∀ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i (1 : ℝ))) x
        (Pi.single i (1 : ℝ)) = f x := by
  let F : (Fin (n + 1) → ℝ) → ℂ := fun x => (f x : ℂ)
  have hF : ∀ m : ℕ, ContDiff ℝ m F := fun m => Complex.ofRealCLM.contDiff.comp (hf m)
  have hFper : ∀ x (i : Fin (n + 1)), F (x + Pi.single i (1 : ℝ)) = F x := fun x i =>
    congrArg (fun r : ℝ => (r : ℂ)) (hper x i)
  -- the coefficients of the potential
  let b : (Fin (n + 1) → ℤ) → ℂ := fun k => -((freqSq k)⁻¹ : ℝ) * coeff F k
  have hb : RapidDecay b := by
    refine (rapidDecay_coeff hF hFper).mul_of_le (K := 1) zero_le_one fun k => ?_
    rw [one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (one_le_weight k)
    by_cases hk : k = 0
    · simp [hk, freqSq]
    · have h := one_le_freqSq hk
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
      exact inv_le_one_of_one_le₀ h
  have hzero : coeff F 0 = 0 := by
    have h1 : ∀ x : Fin (n + 1) → ℝ, F x * character (-0) x = (f x : ℂ) := by
      intro x
      simp [F, character]
    unfold coeff
    simp_rw [h1]
    rw [integral_complex_ofReal, hmean, Complex.ofReal_zero]
  have hcoef : ∀ k, -(freqSq k : ℂ) * b k = coeff F k := by
    intro k
    by_cases hk : k = 0
    · simp [hk, b, hzero]
    · have h : (freqSq k : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (one_le_freqSq hk)).ne'
      simp only [b]
      push_cast
      field_simp
  have hlap : ∀ x, laplace (series b) x = F x := by
    intro x
    rw [laplace_series hb, funext hcoef, series_coeff hF hFper]
  refine ⟨fun x => (series b x).re,
    fun m => Complex.reCLM.contDiff.comp (contDiff_series m hb),
    fun x i => congrArg Complex.re (series_periodic b x i), fun x => ?_⟩
  have hterm : ∀ i : Fin (n + 1),
      fderiv ℝ (fun y => fderiv ℝ (fun x => (series b x).re) y (Pi.single i (1 : ℝ))) x
        (Pi.single i (1 : ℝ))
      = (fderiv ℝ (fun y => fderiv ℝ (series b) y (Pi.single i (1 : ℝ))) x
        (Pi.single i (1 : ℝ))).re := by
    intro i
    rw [funext fun y => fderiv_re (hb.hasFDerivAt y).1 (Pi.single i (1 : ℝ))]
    refine fderiv_re ?_ _
    exact (contDiff_partial (fun m => contDiff_series m hb) _ 1).differentiable
      (by norm_num) x
  simp_rw [hterm]
  rw [← Complex.re_sum]
  have h := congrArg Complex.re (hlap x)
  simpa [laplace, F] using h

end OpenProblems.QEDM094

/-!
# The periodic correctors

For a smooth periodic weight `a` with mean zero that is not identically zero,
there are functions `φ` and `ψ` of the space variable with `Δφ = a` and
`Δψ = p (|∇φ|² - c)`, where `c > 0` is the mean of `|∇φ|²`.  Both functions and
their gradients are bounded.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

section Periodic

variable {n : ℕ}

/-- A periodic function takes all its values on the unit cube. -/
theorem exists_mem_cube_eq {E : Type*} {f : (Fin (n + 1) → ℝ) → E}
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (x : Fin (n + 1) → ℝ) : ∃ y ∈ Icc (0 : Fin (n + 1) → ℝ) 1, f y = f x := by
  refine ⟨fun i => Int.fract (x i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩,
    eq_of_toTorus_eq hper (funext fun i => ?_)⟩
  have h : ((Int.fract (x i) - x i : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨-⌊x i⌋, by
      rw [← Int.self_sub_floor]
      simp⟩
  rw [AddCircle.coe_sub, sub_eq_zero] at h
  exact h

/-- A continuous periodic function is bounded. -/
theorem exists_bound_of_periodic {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : Fin (n + 1) → ℝ))
    (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩), fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := exists_mem_cube_eq hper x
  rw [← hyx]
  exact hC y hy

/-- A continuous nonnegative periodic function that is positive somewhere has a
positive integral over the unit cube. -/
theorem integral_cube_pos {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f)
    (hper : ∀ x (i : Fin (n + 1)), f (x + Pi.single i (1 : ℝ)) = f x)
    (hnonneg : ∀ x, 0 ≤ f x) {x₀ : Fin (n + 1) → ℝ} (hx₀ : f x₀ ≠ 0) :
    0 < ∫ x in Icc (0 : Fin (n + 1) → ℝ) 1, f x := by
  refine lt_of_le_of_ne (integral_nonneg hnonneg) fun hzero => ?_
  have hint : IntegrableOn f (Icc (0 : Fin (n + 1) → ℝ) 1) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hae : f =ᵐ[volume.restrict (Icc (0 : Fin (n + 1) → ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg hnonneg hint).mp hzero.symm
  have hclosure : Icc (0 : Fin (n + 1) → ℝ) 1
      ⊆ closure (interior (Icc (0 : Fin (n + 1) → ℝ) 1)) := by
    rw [← pi_univ_Icc, interior_pi_set finite_univ, closure_pi_set]
    refine pi_mono fun i _ => ?_
    simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]
    rw [closure_Ioo zero_ne_one]
  have heq := Measure.eqOn_of_ae_eq hae hf.continuousOn continuousOn_const hclosure
  obtain ⟨y, hy, hyx⟩ := exists_mem_cube_eq hper x₀
  exact hx₀ (hyx ▸ heq hy)

/-- The unit cube has volume one. -/
theorem integral_cube_const (c : ℝ) :
    ∫ _x in Icc (0 : Fin (n + 1) → ℝ) 1, c = c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc_pi]
  simp

end Periodic

section Lift

variable {d : ℕ} {g h : Rd d → ℝ}

/-- The directional derivative of a function of the space variable. -/
theorem fderiv_lift (hg : Differentiable ℝ g) (z e : Rd d × ℝ) :
    fderiv ℝ (fun y : Rd d × ℝ => g y.1) z e = fderiv ℝ g z.1 e.1 := by
  have h : HasFDerivAt (fun y : Rd d × ℝ => g y.1)
      ((fderiv ℝ g z.1).comp (ContinuousLinearMap.fst ℝ (Rd d) ℝ)) z :=
    (hg z.1).hasFDerivAt.comp z hasFDerivAt_fst
  rw [h.fderiv]
  rfl

/-- The Laplacian and the heat operator of a function of the space variable. -/
theorem heatOp_lift (hg : ContDiff ℝ 2 g) (z : Rd d × ℝ) :
    lap (fun y : Rd d × ℝ => g y.1) z
      = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i (1 : ℝ))) z.1
        (Pi.single i (1 : ℝ)) ∧
    heatOp (fun y : Rd d × ℝ => g y.1) z
      = -∑ i, fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i (1 : ℝ))) z.1
        (Pi.single i (1 : ℝ)) := by
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hpart : ∀ e : Rd d, Differentiable ℝ fun y => fderiv ℝ g y e := fun e =>
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
      (by norm_num)
  have ht : dt (fun y : Rd d × ℝ => g y.1) z = 0 := by
    unfold dt
    rw [fderiv_lift hg1]
    simp
  have hl : lap (fun y : Rd d × ℝ => g y.1) z
      = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i (1 : ℝ))) z.1
        (Pi.single i (1 : ℝ)) := by
    unfold lap
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [funext fun y : Rd d × ℝ =>
      fderiv_lift hg1 y ((Pi.single i (1 : ℝ) : Rd d), (0 : ℝ))]
    exact fderiv_lift (hpart _) z _
  refine ⟨hl, ?_⟩
  unfold heatOp
  rw [ht, hl, zero_sub]

/-- The product of the gradients of two functions of the space variable. -/
theorem gradInner_lift (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (z : Rd d × ℝ) :
    gradInner (fun y : Rd d × ℝ => g y.1) (fun y => h y.1) z
      = ∑ i, fderiv ℝ g z.1 (Pi.single i (1 : ℝ)) * fderiv ℝ h z.1 (Pi.single i (1 : ℝ)) :=
  Finset.sum_congr rfl fun i _ => by
    rw [fderiv_lift hg, fderiv_lift hh]
    rfl

end Lift

section Existence

variable {n : ℕ}

/-- A partial derivative of a smooth real function is smooth. -/
theorem contDiff_partial_real {g : Rd (n + 1) → ℝ} (hg : ∀ m : ℕ, ContDiff ℝ m g)
    (e : Rd (n + 1)) (m : ℕ) : ContDiff ℝ m fun x => fderiv ℝ g x e :=
  ((hg (m + 1)).fderiv_right (by norm_cast)).clm_apply contDiff_const

/-- A partial derivative of a periodic real function is periodic. -/
theorem partial_periodic_real {g : Rd (n + 1) → ℝ}
    (hper : ∀ x (i : Fin (n + 1)), g (x + Pi.single i (1 : ℝ)) = g x)
    (e x : Rd (n + 1)) (i : Fin (n + 1)) :
    fderiv ℝ g (x + Pi.single i (1 : ℝ)) e = fderiv ℝ g x e := by
  have h : (fun y => g (y + Pi.single i (1 : ℝ))) = g := funext fun y => hper y i
  rw [← fderiv_comp_add_right, h]

/-- The squared gradient of a function of the space variable. -/
noncomputable def gradSq (g : Rd (n + 1) → ℝ) (x : Rd (n + 1)) : ℝ :=
  ∑ i, fderiv ℝ g x (Pi.single i (1 : ℝ)) * fderiv ℝ g x (Pi.single i (1 : ℝ))

/-- The squared gradient is nonnegative. -/
theorem gradSq_nonneg (g : Rd (n + 1) → ℝ) (x : Rd (n + 1)) : 0 ≤ gradSq g x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The squared gradient of a smooth function is smooth. -/
theorem contDiff_gradSq {g : Rd (n + 1) → ℝ} (hg : ∀ m : ℕ, ContDiff ℝ m g) (m : ℕ) :
    ContDiff ℝ m (gradSq g) :=
  ContDiff.sum fun _ _ =>
    (contDiff_partial_real hg _ m).mul (contDiff_partial_real hg _ m)

/-- The squared gradient of a periodic function is periodic. -/
theorem gradSq_periodic {g : Rd (n + 1) → ℝ}
    (hper : ∀ x (i : Fin (n + 1)), g (x + Pi.single i (1 : ℝ)) = g x)
    (x : Rd (n + 1)) (i : Fin (n + 1)) :
    gradSq g (x + Pi.single i (1 : ℝ)) = gradSq g x := by
  unfold gradSq
  simp_rw [partial_periodic_real hper]

/-- Existence of the periodic correctors. -/
theorem exists_correctors (p : ℝ) {a : Rd (n + 1) → ℝ}
    (ha : ∀ m : ℕ, ContDiff ℝ m a)
    (hper : ∀ x (i : Fin (n + 1)), a (x + Pi.single i (1 : ℝ)) = a x)
    (hmean : ∫ x in Icc (0 : Rd (n + 1)) 1, a x = 0) (hne : ∃ x, a x ≠ 0) :
    ∃ (φ ψ : Rd (n + 1) × ℝ → ℝ) (c B : ℝ), 0 < c ∧ 0 ≤ B ∧
      ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 ψ ∧ (∀ z, |φ z| ≤ B) ∧ (∀ z, |ψ z| ≤ B) ∧
      (∀ z, gradInner φ φ z ≤ B ^ 2) ∧ (∀ z, gradInner ψ ψ z ≤ B ^ 2) ∧
      (∀ z, lap φ z = a z.1) ∧ (∀ z, heatOp φ z = -a z.1) ∧
      ∀ z, heatOp ψ z = -(p * (gradInner φ φ z - c)) := by
  obtain ⟨φ, hφ, hφper, hφa⟩ := exists_periodic_potential ha hper hmean
  -- the mean of the squared gradient is positive
  have hG := contDiff_gradSq hφ
  have hGper := gradSq_periodic hφper
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ∫ x in Icc (0 : Rd (n + 1)) 1, gradSq φ x := ⟨_, rfl⟩
  have hc : 0 < c := by
    have hpos : ∃ x, gradSq φ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hgrad : ∀ x (i : Fin (n + 1)), fderiv ℝ φ x (Pi.single i (1 : ℝ)) = 0 := by
        intro x i
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          fun j _ => mul_self_nonneg (fderiv ℝ φ x (Pi.single j (1 : ℝ)))).mp
            (hcon x) i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp h
      obtain ⟨x, hx⟩ := hne
      refine hx ?_
      rw [← hφa x]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [funext fun y => hgrad y i]
      simp
    obtain ⟨x, hx⟩ := hpos
    rw [hcdef]
    exact integral_cube_pos (hG 0).continuous hGper (gradSq_nonneg φ) hx
  -- the second corrector
  have hsrc : ∀ m : ℕ, ContDiff ℝ m fun x => p * (gradSq φ x - c) := fun m =>
    contDiff_const.mul ((hG m).sub contDiff_const)
  have hsrcmean : ∫ x in Icc (0 : Rd (n + 1)) 1, p * (gradSq φ x - c) = 0 := by
    have hint : IntegrableOn (gradSq φ) (Icc (0 : Rd (n + 1)) 1) :=
      (hG 0).continuous.continuousOn.integrableOn_compact isCompact_Icc
    have hintc : IntegrableOn (fun _ => c) (Icc (0 : Rd (n + 1)) 1) :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    rw [integral_const_mul, integral_sub hint hintc, integral_cube_const, ← hcdef,
      sub_self, mul_zero]
  obtain ⟨ψ, hψ, hψper, hψa⟩ := exists_periodic_potential hsrc
    (fun x i => by rw [hGper]) hsrcmean
  -- bounds
  obtain ⟨B₁, hB₁, h₁⟩ := exists_bound_of_periodic (hφ 0).continuous hφper
  obtain ⟨B₂, hB₂, h₂⟩ := exists_bound_of_periodic (hψ 0).continuous hψper
  obtain ⟨B₃, hB₃, h₃⟩ := exists_bound_of_periodic (hG 0).continuous hGper
  obtain ⟨B₄, hB₄, h₄⟩ := exists_bound_of_periodic
    (contDiff_gradSq hψ 0).continuous (gradSq_periodic hψper)
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast hφ 2
  have hψ2 : ContDiff ℝ 2 ψ := by exact_mod_cast hψ 2
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by norm_num)
  have hψd : Differentiable ℝ ψ := hψ2.differentiable (by norm_num)
  have hgφ : ∀ z : Rd (n + 1) × ℝ,
      gradInner (fun y : Rd (n + 1) × ℝ => φ y.1) (fun y => φ y.1) z = gradSq φ z.1 :=
    fun z => gradInner_lift hφd hφd z
  have hgψ : ∀ z : Rd (n + 1) × ℝ,
      gradInner (fun y : Rd (n + 1) × ℝ => ψ y.1) (fun y => ψ y.1) z = gradSq ψ z.1 :=
    fun z => gradInner_lift hψd hψd z
  have hsq : ∀ t : ℝ, t ≤ 1 + B₁ + B₂ + B₃ + B₄ →
      t ≤ (1 + B₁ + B₂ + B₃ + B₄) ^ 2 := fun t ht => by nlinarith
  refine ⟨fun z => φ z.1, fun z => ψ z.1, c, 1 + B₁ + B₂ + B₃ + B₄, hc, by positivity,
    hφ2.comp contDiff_fst, hψ2.comp contDiff_fst, fun z => ?_, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have h := h₁ z.1
    linarith
  · have h := h₂ z.1
    linarith
  · rw [hgφ]
    have h := (le_abs_self _).trans (h₃ z.1)
    exact hsq _ (by linarith)
  · rw [hgψ]
    have h := (le_abs_self _).trans (h₄ z.1)
    exact hsq _ (by linarith)
  · rw [(heatOp_lift hφ2 z).1, hφa]
  · rw [(heatOp_lift hφ2 z).2, hφa]
  · rw [(heatOp_lift hψ2 z).2, hψa, hgφ]

end Existence

end OpenProblems.QEDM094

/-!
# Integration by parts against test functions

Green's identities on `ℝ^d × (0,∞)` for the heat operator and for a divergence
`div(F ∇φ)`, tested against a compactly supported `C²` function whose support
lies in positive times.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

omit [NormedSpace ℝ E] in
/-- The product of a function with support in an open set and a function that is
continuous there is continuous. -/
theorem continuous_mul_of_tsupport {f g : E → ℝ} (hU : IsOpen U) (hf : Continuous f)
    (hfU : tsupport f ⊆ U) (hg : ContinuousOn g U) : Continuous fun x => f x * g x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.continuousAt.mul (hg.continuousAt (hU.mem_nhds hx))
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hfU h)
    have h1 : (fun y => f y * g y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h0] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    exact (continuousAt_const : ContinuousAt (fun _ : E => (0 : ℝ)) x).congr h1.symm

/-- The same statement for continuously differentiable functions. -/
theorem contDiff_mul_of_tsupport {f g : E → ℝ} {m : WithTop ℕ∞} (hU : IsOpen U)
    (hf : ContDiff ℝ m f) (hfU : tsupport f ⊆ U) (hg : ContDiffOn ℝ m g U) :
    ContDiff ℝ m fun x => f x * g x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hf.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds hx))
  · have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hfU h)
    have h1 : (fun y => f y * g y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h0] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h1

/-- A directional derivative has its support in the support of the function. -/
theorem tsupport_dir_subset (f : E → ℝ) (e : E) :
    tsupport (fun x => fderiv ℝ f x e) ⊆ tsupport f := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra h
  have h0 : f =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  refine hx ?_
  simp only
  rw [h0.fderiv_eq]
  simp

/-- The integral of a directional derivative of a compactly supported `C¹`
function is zero. -/
theorem integral_dir_eq_zero [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (e : E) : ∫ x, fderiv ℝ g x e ∂μ = 0 := by
  have hcont : Continuous fun x => fderiv ℝ g x e :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp : HasCompactSupport fun x => fderiv ℝ g x e :=
    hgc.of_isClosed_subset isClosed_closure (tsupport_dir_subset g e)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (𝕜 := ℝ)
    (f := fun _ : E => (1 : ℝ)) (g := g) (v := e)
    (by simp) (by simpa using hcont.integrable_of_hasCompactSupport hsupp)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hgc)
    (fun x _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using h

end General

variable {d : ℕ}

/-- Lebesgue measure on space-time is a Haar measure. -/
instance isAddHaarMeasure_spaceTime :
    (volume : Measure (Rd d × ℝ)).IsAddHaarMeasure :=
  inferInstanceAs ((volume : Measure (Rd d)).prod (volume : Measure ℝ)).IsAddHaarMeasure

/-- The set of positive times. -/
def positiveTimes (d : ℕ) : Set (Rd d × ℝ) := {z | 0 < z.2}

/-- The set of positive times is open. -/
theorem isOpen_positiveTimes : IsOpen (positiveTimes d) :=
  isOpen_lt continuous_const continuous_snd

/-- A directional derivative of a `C²` function on positive times is `C¹`. -/
theorem contDiffOn_dir {Y : Rd d × ℝ → ℝ} (hY : ContDiffOn ℝ 2 Y (positiveTimes d))
    (e : Rd d × ℝ) : ContDiffOn ℝ 1 (fun z => fderiv ℝ Y z e) (positiveTimes d) :=
  (hY.fderiv_of_isOpen isOpen_positiveTimes (by norm_num)).clm_apply contDiffOn_const

/-- The heat operator of a `C²` function is continuous on positive times. -/
theorem continuousOn_heatOp {Y : Rd d × ℝ → ℝ}
    (hY : ContDiffOn ℝ 2 Y (positiveTimes d)) :
    ContinuousOn (heatOp Y) (positiveTimes d) := by
  have h1 : ContinuousOn (dt Y) (positiveTimes d) := (contDiffOn_dir hY _).continuousOn
  have h2 : ContinuousOn (lap Y) (positiveTimes d) := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((contDiffOn_dir hY _).continuousOn_fderiv_of_isOpen isOpen_positiveTimes
      le_rfl).clm_apply continuousOn_const
  exact h1.sub h2

/-- Green's identity for the heat operator. -/
theorem integral_mul_heatOp {Y ζ : Rd d × ℝ → ℝ}
    (hY : ContDiffOn ℝ 2 Y (positiveTimes d)) (hζ : ContDiff ℝ 2 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ positiveTimes d) :
    ∫ z, ζ z * heatOp Y z = ∫ z, (-dt ζ z - lap ζ z) * Y z := by
  have hU := isOpen_positiveTimes (d := d)
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by norm_num)
  have hY1 : ContDiffOn ℝ 1 Y (positiveTimes d) := hY.of_le (by norm_num)
  have hdζ : ∀ e : Rd d × ℝ, ContDiff ℝ 1 fun z => fderiv ℝ ζ z e := fun e =>
    (hζ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdζU : ∀ e : Rd d × ℝ, tsupport (fun z => fderiv ℝ ζ z e) ⊆ positiveTimes d :=
    fun e => (tsupport_dir_subset ζ e).trans hζU
  have hdζc : ∀ e : Rd d × ℝ, HasCompactSupport fun z => fderiv ℝ ζ z e := fun e =>
    hζc.of_isClosed_subset isClosed_closure (tsupport_dir_subset ζ e)
  -- the time flux and the spatial fluxes
  let g₀ : Rd d × ℝ → ℝ := fun z => ζ z * Y z
  let g : Fin d → Rd d × ℝ → ℝ := fun i z =>
    ζ z * fderiv ℝ Y z (spaceDir i) - fderiv ℝ ζ z (spaceDir i) * Y z
  have hg₀ : ContDiff ℝ 1 g₀ := contDiff_mul_of_tsupport hU hζ1 hζU hY1
  have hg₀c : HasCompactSupport g₀ := hζc.mul_right
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    (contDiff_mul_of_tsupport hU hζ1 hζU (contDiffOn_dir hY _)).sub
      (contDiff_mul_of_tsupport hU (hdζ _) (hdζU _) hY1)
  have hgc : ∀ i, HasCompactSupport (g i) := fun i =>
    (hζc.mul_right (f' := fun z => fderiv ℝ Y z (spaceDir i))).sub
      ((hdζc (spaceDir i)).mul_right (f' := Y))
  -- the pointwise identity
  have hpoint : ∀ z, ζ z * heatOp Y z - (-dt ζ z - lap ζ z) * Y z
      = fderiv ℝ g₀ z (0, 1) - ∑ i, fderiv ℝ (g i) z (spaceDir i) := by
    intro z
    by_cases hz : z ∈ positiveTimes d
    · have hYz : ContDiffAt ℝ 2 Y z := hY.contDiffAt (hU.mem_nhds hz)
      have hYd : DifferentiableAt ℝ Y z := hYz.differentiableAt (by norm_num)
      have hζd : DifferentiableAt ℝ ζ z := hζ.differentiable (by norm_num) z
      have h0 : fderiv ℝ g₀ z (0, 1) = ζ z * dt Y z + Y z * dt ζ z := dir_mul hζd hYd _
      have hi : ∀ i, fderiv ℝ (g i) z (spaceDir i)
          = ζ z * fderiv ℝ (fun y => fderiv ℝ Y y (spaceDir i)) z (spaceDir i)
            - Y z * fderiv ℝ (fun y => fderiv ℝ ζ y (spaceDir i)) z (spaceDir i) := by
        intro i
        have hY2 := differentiableAt_dir hYz (spaceDir i)
        have hζ2 := differentiableAt_dir hζ.contDiffAt (z := z) (spaceDir i)
        have hsub : fderiv ℝ (g i) z
            = fderiv ℝ (fun y => ζ y * fderiv ℝ Y y (spaceDir i)) z
              - fderiv ℝ (fun y => fderiv ℝ ζ y (spaceDir i) * Y y) z :=
          fderiv_fun_sub (hζd.fun_mul hY2) (hζ2.fun_mul hYd)
        rw [hsub, sub_apply, dir_mul hζd hY2, dir_mul hζ2 hYd]
        ring
      have hlapY : lap Y z
          = ∑ i, fderiv ℝ (fun y => fderiv ℝ Y y (spaceDir i)) z (spaceDir i) := rfl
      have hlapζ : lap ζ z
          = ∑ i, fderiv ℝ (fun y => fderiv ℝ ζ y (spaceDir i)) z (spaceDir i) := rfl
      simp_rw [h0, hi]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hlapY, ← hlapζ]
      unfold heatOp
      ring
    · -- outside the support everything vanishes
      have h0 : ζ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hζU h)
      have hdz : ∀ e : Rd d × ℝ, (fun y => fderiv ℝ ζ y e) =ᶠ[𝓝 z] fun _ => 0 := fun e =>
        notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hdζU e h)
      have hg₀z : g₀ =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h0] with y hy
        simp only [g₀, hy, Pi.zero_apply, zero_mul]
      have hgz : ∀ i, g i =ᶠ[𝓝 z] fun _ => 0 := by
        intro i
        filter_upwards [h0, hdz (spaceDir i)] with y hy hy'
        simp only [g, hy, hy', Pi.zero_apply, zero_mul, sub_zero]
      have hdt : dt ζ z = 0 := (hdz (0, 1)).self_of_nhds
      have hlap : lap ζ z = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 := (hdz (spaceDir i)).fderiv_eq (𝕜 := ℝ)
        simp only [spaceDir] at h1
        rw [h1]
        simp
      have hgz' : ∀ i, fderiv ℝ (g i) z (spaceDir i) = 0 := fun i => by
        rw [(hgz i).fderiv_eq]
        simp
      simp_rw [hgz']
      rw [hg₀z.fderiv_eq, hdt, hlap, h0.self_of_nhds]
      simp
  -- integrate the identity
  have hint1 : Integrable fun z => ζ z * heatOp Y z :=
    (continuous_mul_of_tsupport hU hζ.continuous hζU
      (continuousOn_heatOp hY)).integrable_of_hasCompactSupport hζc.mul_right
  have hcdir : ∀ {f : Rd d × ℝ → ℝ}, ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ e, Integrable fun z => fderiv ℝ f z e := fun {f} hf hfc e =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        (hfc.of_isClosed_subset isClosed_closure (tsupport_dir_subset f e))
  have hintd : Integrable fun z =>
      fderiv ℝ g₀ z (0, 1) - ∑ i, fderiv ℝ (g i) z (spaceDir i) :=
    (hcdir hg₀ hg₀c _).sub (integrable_finsetSum _ fun i _ => hcdir (hg i) (hgc i) _)
  have hint2 : Integrable fun z => (-dt ζ z - lap ζ z) * Y z := by
    refine (hint1.sub hintd).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [← hpoint]
    ring
  rw [← sub_eq_zero, ← integral_sub hint1 hint2]
  simp_rw [hpoint]
  rw [integral_sub (hcdir hg₀ hg₀c _)
    (integrable_finsetSum _ fun i _ => hcdir (hg i) (hgc i) _),
    integral_finsetSum _ fun i _ => hcdir (hg i) (hgc i) _,
    integral_dir_eq_zero hg₀ hg₀c]
  have hgi : ∀ i, ∫ z, fderiv ℝ (g i) z (spaceDir i) = 0 := fun i =>
    integral_dir_eq_zero (hg i) (hgc i) (spaceDir i)
  simp_rw [hgi]
  simp

/-- Green's identity for the divergence of `F ∇φ`. -/
theorem integral_mul_divergence {F φ ζ : Rd d × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (positiveTimes d)) (hφ : ContDiff ℝ 2 φ)
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζU : tsupport ζ ⊆ positiveTimes d) :
    ∫ z, ζ z * (gradInner F φ z + lap φ z * F z) = -∫ z, gradInner ζ φ z * F z := by
  have hU := isOpen_positiveTimes (d := d)
  have hdφ : ∀ e : Rd d × ℝ, ContDiff ℝ 1 fun z => fderiv ℝ φ z e := fun e =>
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  let g : Fin d → Rd d × ℝ → ℝ := fun i z => ζ z * (F z * fderiv ℝ φ z (spaceDir i))
  have hg : ∀ i, ContDiff ℝ 1 (g i) := fun i =>
    contDiff_mul_of_tsupport hU hζ hζU (hF.mul (hdφ _).contDiffOn)
  have hgc : ∀ i, HasCompactSupport (g i) := fun i => hζc.mul_right
  have hpoint : ∀ z, ζ z * (gradInner F φ z + lap φ z * F z) + gradInner ζ φ z * F z
      = ∑ i, fderiv ℝ (g i) z (spaceDir i) := by
    intro z
    by_cases hz : z ∈ positiveTimes d
    · have hFd : DifferentiableAt ℝ F z :=
        (hF.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
      have hζd : DifferentiableAt ℝ ζ z := hζ.differentiable one_ne_zero z
      have hi : ∀ i, fderiv ℝ (g i) z (spaceDir i)
          = ζ z * (fderiv ℝ F z (spaceDir i) * fderiv ℝ φ z (spaceDir i))
            + ζ z * (fderiv ℝ (fun y => fderiv ℝ φ y (spaceDir i)) z (spaceDir i) * F z)
            + fderiv ℝ ζ z (spaceDir i) * fderiv ℝ φ z (spaceDir i) * F z := by
        intro i
        have hφ2 : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (spaceDir i)) z :=
          (hdφ _).differentiable one_ne_zero z
        have h1 : fderiv ℝ (g i) z (spaceDir i) = _ := dir_mul hζd (hFd.fun_mul hφ2) _
        rw [h1, dir_mul hFd hφ2]
        ring
      have hlapφ : lap φ z
          = ∑ i, fderiv ℝ (fun y => fderiv ℝ φ y (spaceDir i)) z (spaceDir i) := rfl
      simp_rw [hi]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hlapφ]
      unfold gradInner
      rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    · have h0 : ζ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hζU h)
      have hgz : ∀ i, g i =ᶠ[𝓝 z] fun _ => 0 := by
        intro i
        filter_upwards [h0] with y hy
        simp only [g, hy, Pi.zero_apply, zero_mul]
      have hgrad : gradInner ζ φ z = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [h0.fderiv_eq]
        simp
      have hgz' : ∀ i, fderiv ℝ (g i) z (spaceDir i) = 0 := fun i => by
        rw [(hgz i).fderiv_eq]
        simp
      simp_rw [hgz']
      rw [hgrad, h0.self_of_nhds]
      simp
  have hcdir : ∀ i, Integrable fun z => fderiv ℝ (g i) z (spaceDir i) := fun i =>
    (((hg i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
        ((hgc i).of_isClosed_subset isClosed_closure (tsupport_dir_subset _ _))
  -- integrability of the two terms
  have hgradc : Continuous (gradInner ζ φ) := continuous_finsetSum _ fun i _ =>
    ((hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hdφ _).continuous
  have hgradU : tsupport (gradInner ζ φ) ⊆ tsupport ζ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    by_contra h
    have h0 : ζ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
    refine hz (Finset.sum_eq_zero fun i _ => ?_)
    rw [h0.fderiv_eq]
    simp
  have hint2 : Integrable fun z => gradInner ζ φ z * F z :=
    (continuous_mul_of_tsupport hU hgradc (hgradU.trans hζU)
      hF.continuousOn).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_right
          (hζc.of_isClosed_subset isClosed_closure hgradU))
  have hsum : Integrable fun z => ∑ i, fderiv ℝ (g i) z (spaceDir i) :=
    integrable_finsetSum _ fun i _ => hcdir i
  have hint1 : Integrable fun z => ζ z * (gradInner F φ z + lap φ z * F z) := by
    refine (hsum.sub hint2).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [← hpoint]
    ring
  rw [eq_neg_iff_add_eq_zero, ← integral_add hint1 hint2]
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun i _ => hcdir i]
  exact Finset.sum_eq_zero fun i _ => integral_dir_eq_zero (hg i) (hgc i) _

end OpenProblems.QEDM094

/-!
# Parabolic cutoffs

The test functions are `η(t) χ((|x|² + t)/R²)^(m+2)`, where `η` is a fixed
nondecreasing step and `χ` drops from `1` to `0` between `1` and `2`.  Their
derivatives are bounded by powers of `χ/R` on the annulus
`R² ≤ |x|² + t ≤ 2R²`.  The error terms are controlled by homogeneity in place
of Hölder's inequality.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

/-- The smooth transition and its first two derivatives. -/
theorem exists_transition_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ,
    |deriv Real.smoothTransition y| ≤ M ∧
    |deriv (deriv Real.smoothTransition) y| ≤ M ∧
    (y ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition y = 0 ∧
      deriv (deriv Real.smoothTransition) y = 0) := by
  have hsm : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ 1 (deriv Real.smoothTransition) := by
    have h := (contDiff_succ_iff_deriv (n := 1) (f := Real.smoothTransition)).mp
      (by norm_num; exact hsm)
    exact h.2.2
  have h2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    (contDiff_one_iff_deriv.mp h1).2
  have hout : ∀ y : ℝ, y ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition y = 0 ∧
      deriv (deriv Real.smoothTransition) y = 0 := by
    intro y hy
    obtain ⟨c, hc⟩ : ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 y] fun _ => c := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hy | hy
      · refine ⟨0, ?_⟩
        filter_upwards [Iio_mem_nhds hy] with x hx
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
      · refine ⟨1, ?_⟩
        filter_upwards [Ioi_mem_nhds hy] with x hx
        exact Real.smoothTransition.one_of_one_le (le_of_lt hx)
    have hd : deriv Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 :=
      hc.deriv.trans (Eventually.of_forall fun x => deriv_const x c)
    exact ⟨hd.self_of_nhds, hd.deriv_eq.trans (deriv_const y 0)⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h1.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h2.continuousOn (s := Icc (0 : ℝ) 1))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 h0)
  refine ⟨M₁ + M₂, add_nonneg hM₁0 hM₂0, fun y => ?_⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact ⟨(hM₁ y hy).trans (le_add_of_nonneg_right hM₂0),
      (hM₂ y hy).trans (le_add_of_nonneg_left hM₁0), fun h => absurd hy h⟩
  · obtain ⟨h3, h4⟩ := hout y hy
    rw [h3, h4, abs_zero]
    exact ⟨add_nonneg hM₁0 hM₂0, add_nonneg hM₁0 hM₂0, fun _ => ⟨rfl, rfl⟩⟩

/-- The smooth transition has the derivative `deriv smoothTransition`, which is
differentiable in turn. -/
theorem hasDerivAt_transition (y : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y ∧
    HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) y) y := by
  have hsm : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have h := (contDiff_succ_iff_deriv (n := 1) (f := Real.smoothTransition)).mp
    (by norm_num; exact hsm)
  exact ⟨(h.1 y).hasDerivAt, ((h.2.2.differentiable one_ne_zero) y).hasDerivAt⟩

/-- The value `χ` of the radial cutoff at `y = -(|x|² + t)`. -/
noncomputable def chi (R y : ℝ) : ℝ := Real.smoothTransition (2 + y / R ^ 2)

/-- The first derivative of `χ^(m+2)`. -/
noncomputable def chiPow' (m : ℕ) (R y : ℝ) : ℝ :=
  (m + 2) * chi R y ^ (m + 1) * (deriv Real.smoothTransition (2 + y / R ^ 2) / R ^ 2)

/-- The second derivative of `χ^(m+2)`. -/
noncomputable def chiPow'' (m : ℕ) (R y : ℝ) : ℝ :=
  (m + 2) * ((m + 1) * chi R y ^ m * (deriv Real.smoothTransition (2 + y / R ^ 2)) ^ 2
    + chi R y ^ (m + 1) * deriv (deriv Real.smoothTransition) (2 + y / R ^ 2)) / R ^ 4

/-- `χ` takes values in `[0,1]`. -/
theorem chi_mem (R y : ℝ) : 0 ≤ chi R y ∧ chi R y ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The derivatives of `χ^(m+2)`. -/
theorem hasDerivAt_chiPow (m : ℕ) (R y : ℝ) :
    HasDerivAt (fun y => chi R y ^ (m + 2)) (chiPow' m R y) y ∧
    HasDerivAt (chiPow' m R) (chiPow'' m R y) y := by
  have hin : HasDerivAt (fun y : ℝ => 2 + y / R ^ 2) (1 / R ^ 2) y :=
    ((hasDerivAt_id y).div_const _).const_add 2
  obtain ⟨h1, h2⟩ := hasDerivAt_transition (2 + y / R ^ 2)
  have hchi : HasDerivAt (chi R)
      (deriv Real.smoothTransition (2 + y / R ^ 2) * (1 / R ^ 2)) y := h1.comp y hin
  have hder : HasDerivAt (fun y => deriv Real.smoothTransition (2 + y / R ^ 2))
      (deriv (deriv Real.smoothTransition) (2 + y / R ^ 2) * (1 / R ^ 2)) y := by
    have h := h2.comp y hin
    exact h
  constructor
  · refine (hchi.fun_pow (m + 2)).congr_deriv ?_
    unfold chiPow'
    push_cast
    ring
  · refine (((hchi.fun_pow (m + 1)).const_mul ((m : ℝ) + 2)).fun_mul
      (hder.div_const (R ^ 2))).congr_deriv ?_
    unfold chiPow''
    push_cast
    ring

/-- Bounds for the derivatives of `χ^(m+2)`. -/
theorem exists_chiPow_bound (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R y : ℝ,
    |chiPow' m R y| ≤ K * chi R y ^ (m + 1) / R ^ 2 ∧
    |chiPow'' m R y| ≤ K * chi R y ^ m / R ^ 4 ∧
    (2 + y / R ^ 2 ∉ Icc (0 : ℝ) 1 → chiPow' m R y = 0 ∧ chiPow'' m R y = 0) := by
  obtain ⟨M, hM, hb⟩ := exists_transition_bound
  refine ⟨(m + 2) * M + (m + 2) * ((m + 1) * M ^ 2 + M), by positivity, fun R y => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb (2 + y / R ^ 2)
  obtain ⟨hc0, hc1⟩ := chi_mem R y
  have hcm : 0 ≤ chi R y ^ m := pow_nonneg hc0 _
  have hcm1 : 0 ≤ chi R y ^ (m + 1) := pow_nonneg hc0 _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, fun h => ?_⟩
  · have h4 : |chiPow' m R y| = (m + 2) * chi R y ^ (m + 1)
        * |deriv Real.smoothTransition (2 + y / R ^ 2)| / R ^ 2 := by
      unfold chiPow'
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ ((m : ℝ) + 2)
        * chi R y ^ (m + 1)), abs_of_nonneg (sq_nonneg R)]
      ring
    rw [h4]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg R)
    have h5 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ ((m : ℝ) + 2) * chi R y ^ (m + 1))
    have h6 : 0 ≤ ((m : ℝ) + 2) * ((m + 1) * M ^ 2 + M) * chi R y ^ (m + 1) := by
      positivity
    linarith
  · have hR4 : 0 ≤ R ^ 4 := by positivity
    unfold chiPow''
    rw [abs_div, abs_of_nonneg hR4]
    refine div_le_div_of_nonneg_right ?_ hR4
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) + 2)]
    have hsq : (deriv Real.smoothTransition (2 + y / R ^ 2)) ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    have h4 : |(m + 1) * chi R y ^ m * (deriv Real.smoothTransition (2 + y / R ^ 2)) ^ 2|
        ≤ (m + 1) * chi R y ^ m * M ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have h5 : |chi R y ^ (m + 1)
        * deriv (deriv Real.smoothTransition) (2 + y / R ^ 2)| ≤ chi R y ^ m * M := by
      rw [abs_mul, abs_of_nonneg hcm1]
      exact mul_le_mul (pow_le_pow_of_le_one hc0 hc1 (Nat.le_succ m)) h2
        (abs_nonneg _) hcm
    have h6 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h4 h5))
      (by positivity : 0 ≤ (m : ℝ) + 2)
    have h7 : 0 ≤ ((m : ℝ) + 2) * M * chi R y ^ m := by positivity
    linarith
  · obtain ⟨h4, h5⟩ := h3 h
    unfold chiPow' chiPow''
    rw [h4, h5]
    constructor <;> simp

/-- The fixed step in time: `0` for `t ≤ 1/2` and `1` for `t ≥ 1`. -/
noncomputable def timeStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

/-- The step takes values in `[0,1]`. -/
theorem timeStep_mem (t : ℝ) : 0 ≤ timeStep t ∧ timeStep t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The derivative of the step exists, is differentiable and is nonnegative. -/
theorem timeStep_derivs (t : ℝ) :
    HasDerivAt timeStep (deriv Real.smoothTransition (2 * t - 1) * 2) t ∧
    HasDerivAt (fun t => deriv Real.smoothTransition (2 * t - 1) * 2)
      (deriv (deriv Real.smoothTransition) (2 * t - 1) * 2 * 2) t ∧
    0 ≤ deriv Real.smoothTransition (2 * t - 1) * 2 := by
  have hin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  obtain ⟨h1, h2⟩ := hasDerivAt_transition (2 * t - 1)
  have h3 := h2.comp t hin
  refine ⟨h1.comp t hin, h3.mul_const 2, ?_⟩
  exact mul_nonneg (Real.smoothTransition.monotone.deriv_nonneg) zero_le_two

variable {d : ℕ}

/-- The test function. -/
noncomputable def testFn (m : ℕ) (R : ℝ) (z : Rd d × ℝ) : ℝ :=
  timeStep z.2 * chi R (paraboloid 0 0 (-1) z) ^ (m + 2)

/-- The annulus `R² ≤ |x|² + t ≤ 2R²` in positive times. -/
def annulus (d : ℕ) (R : ℝ) : Set (Rd d × ℝ) :=
  {z | 0 < z.2 ∧ R ^ 2 ≤ distSq 0 z.1 + z.2 ∧ distSq 0 z.1 + z.2 ≤ 2 * R ^ 2}

/-- The paraboloid used for the cutoff is `-(|x|² + t)`. -/
theorem paraboloid_cutoff (z : Rd d × ℝ) :
    paraboloid 0 0 (-1) z = -(distSq 0 z.1 + z.2) := by
  unfold paraboloid
  ring

/-- The step in time is smooth in space-time. -/
theorem contDiff_timeStep : ContDiff ℝ 2 fun z : Rd d × ℝ => timeStep z.2 := by
  have h : ContDiff ℝ 2 fun z : Rd d × ℝ => 2 * z.2 - 1 := by fun_prop
  exact Real.smoothTransition.contDiff.comp h

/-- The radial part of the test function is smooth. -/
theorem contDiff_radial (m : ℕ) (R : ℝ) :
    ContDiff ℝ 2 fun z : Rd d × ℝ => chi R (paraboloid 0 0 (-1) z) ^ (m + 2) := by
  have h : ContDiff ℝ 2 fun z : Rd d × ℝ => 2 + paraboloid 0 0 (-1) z / R ^ 2 :=
    contDiff_const.add ((contDiff_paraboloid 0 0 (-1)).div_const _)
  exact (Real.smoothTransition.contDiff.comp h).pow _

/-- The test function is smooth. -/
theorem contDiff_testFn (m : ℕ) (R : ℝ) : ContDiff ℝ 2 (testFn (d := d) m R) :=
  contDiff_timeStep.mul (contDiff_radial m R)

/-- The test function vanishes outside `t ≥ 1/2`, `|x|² + t ≤ 2R²`. -/
theorem support_testFn (m : ℕ) {R : ℝ} (hR : 0 < R) {z : Rd d × ℝ}
    (hz : testFn m R z ≠ 0) : 1 / 2 ≤ z.2 ∧ distSq 0 z.1 + z.2 ≤ 2 * R ^ 2 := by
  have hR2 : 0 < R ^ 2 := by positivity
  constructor
  · by_contra h
    refine hz ?_
    have h1 : timeStep z.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [testFn, h1, zero_mul]
  · by_contra h
    refine hz ?_
    have h1 : chi R (paraboloid 0 0 (-1) z) = 0 := by
      refine Real.smoothTransition.zero_of_nonpos ?_
      rw [paraboloid_cutoff, neg_div, ← sub_eq_add_neg, sub_nonpos, le_div_iff₀ hR2]
      linarith
    rw [testFn, h1, zero_pow (by omega), mul_zero]

/-- The closed set that contains the support of the test function. -/
theorem tsupport_testFn_subset (m : ℕ) {R : ℝ} (hR : 0 < R) :
    tsupport (testFn (d := d) m R)
      ⊆ {z | 1 / 2 ≤ z.2 ∧ distSq 0 z.1 + z.2 ≤ 2 * R ^ 2} := by
  refine closure_minimal (fun z hz => support_testFn m hR hz) ?_
  have hc : Continuous fun z : Rd d × ℝ => distSq 0 z.1 + z.2 := by
    unfold distSq
    fun_prop
  exact (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le hc continuous_const)

/-- The test function is supported in positive times. -/
theorem tsupport_testFn_positive (m : ℕ) {R : ℝ} (hR : 0 < R) :
    tsupport (testFn (d := d) m R) ⊆ positiveTimes d := fun _ hz =>
  lt_of_lt_of_le one_half_pos (tsupport_testFn_subset m hR hz).1

/-- The region `0 ≤ t`, `|x|² + t ≤ 2R²` lies in a box. -/
theorem mem_box_of_le {R : ℝ} (hR : 0 < R) {z : Rd d × ℝ} (h0 : 0 ≤ z.2)
    (hz : distSq 0 z.1 + z.2 ≤ 2 * R ^ 2) :
    z ∈ Icc (fun _ : Fin d => -(2 * R)) (fun _ => 2 * R) ×ˢ Icc (0 : ℝ) (2 * R ^ 2) := by
  have hj : ∀ j, |z.1 j| ≤ 2 * R := by
    intro j
    have h1 : (z.1 j - (0 : Rd d) j) ^ 2 ≤ distSq 0 z.1 :=
      Finset.single_le_sum (f := fun j => (z.1 j - (0 : Rd d) j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [Pi.zero_apply, sub_zero] at h1
    exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg R]) (by linarith)
  exact ⟨⟨fun j => (abs_le.mp (hj j)).1, fun j => (abs_le.mp (hj j)).2⟩, h0,
    by linarith [distSq_nonneg 0 z.1]⟩

/-- The test function has compact support. -/
theorem hasCompactSupport_testFn (m : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (testFn (d := d) m R) := by
  have hK : IsCompact (Icc (fun _ : Fin d => -(2 * R)) (fun _ => 2 * R)
      ×ˢ Icc (0 : ℝ) (2 * R ^ 2)) := isCompact_Icc.prod isCompact_Icc
  refine hK.of_isClosed_subset isClosed_closure fun z hz => ?_
  obtain ⟨h1, h2⟩ := tsupport_testFn_subset m hR hz
  exact mem_box_of_le hR (by linarith) h2

/-- Bounds for the derivatives of the test functions. -/
theorem exists_testFn_bound (d m : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (R : ℝ) (φ : Rd d × ℝ → ℝ) (z : Rd d × ℝ), 1 ≤ R → 0 < z.2 →
      gradInner φ φ z ≤ B ^ 2 →
      (z ∈ annulus d R →
        -dt (testFn m R) z - lap (testFn m R) z
            ≤ K * (timeStep z.2 * (chi R (paraboloid 0 0 (-1) z) ^ m / R ^ 2)) ∧
        |gradInner (testFn m R) φ z|
            ≤ K * (timeStep z.2 * (chi R (paraboloid 0 0 (-1) z) ^ (m + 1) / R))) ∧
      (z ∉ annulus d R →
        -dt (testFn m R) z - lap (testFn m R) z ≤ 0 ∧ gradInner (testFn m R) φ z = 0) := by
  obtain ⟨K, hK, hb⟩ := exists_chiPow_bound m
  refine ⟨(2 * d + 9) * K + 4 * B * K, by positivity, ?_⟩
  intro R φ z hR hz hφ
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hR2 : 0 < R ^ 2 := by positivity
  set P := paraboloid (0 : Rd d) 0 (-1) with hP
  set y := P z with hy
  obtain ⟨hη0, hη1⟩ := timeStep_mem z.2
  obtain ⟨hc0, hc1⟩ := chi_mem R y
  have hPc : ContDiffAt ℝ 2 P z := (contDiff_paraboloid 0 0 (-1)).contDiffAt
  have hη2 : ContDiffAt ℝ 2 (fun z : Rd d × ℝ => timeStep z.2) z :=
    contDiff_timeStep.contDiffAt
  have hG2 : ContDiffAt ℝ 2 (fun z : Rd d × ℝ => chi R (P z) ^ (m + 2)) z :=
    (contDiff_radial m R).contDiffAt
  have hηd := hη2.differentiableAt (by norm_num)
  have hGd := hG2.differentiableAt (by norm_num)
  obtain ⟨ht1, ht2, ht3⟩ := timeStep_derivs z.2
  set η' := deriv Real.smoothTransition (2 * z.2 - 1) * 2 with hη'
  -- derivatives of the two factors
  have hPη : heatOp (fun z : Rd d × ℝ => timeStep z.2) z = η' :=
    heatOp_time (Eventually.of_forall fun t => (timeStep_derivs t).1) ht2
  have hdtη : dt (fun z : Rd d × ℝ => timeStep z.2) z = η' := by
    have h : HasFDerivAt (fun y : Rd d × ℝ => timeStep y.2)
        (η' • ContinuousLinearMap.snd ℝ (Rd d) ℝ) z :=
      ht1.comp_hasFDerivAt z hasFDerivAt_snd
    unfold dt
    rw [h.fderiv]
    simp
  have hηx : ∀ i, fderiv ℝ (fun z : Rd d × ℝ => timeStep z.2) z (spaceDir i) = 0 :=
    fun i => fderiv_time_spaceDir ht1 i
  have hPG : heatOp (fun z : Rd d × ℝ => chi R (P z) ^ (m + 2)) z
      = chiPow' m R y * (-1 + 2 * d) - chiPow'' m R y * (4 * distSq 0 z.1) := by
    have h := heatOp_comp hPc
      (Eventually.of_forall fun x => (hasDerivAt_chiPow m R x).1)
      (hasDerivAt_chiPow m R (P z)).2
    rw [hP, heatOp_paraboloid, gradInner_paraboloid] at h
    exact h
  have hGdir : ∀ e, fderiv ℝ (fun z : Rd d × ℝ => chi R (P z) ^ (m + 2)) z e
      = chiPow' m R y * fderiv ℝ P z e := fun e =>
    dir_comp (G := fun x => chi R x ^ (m + 2)) (hPc.differentiableAt (by norm_num))
      (hasDerivAt_chiPow m R (P z)).1 e
  have hdtG : dt (fun z : Rd d × ℝ => chi R (P z) ^ (m + 2)) z = -chiPow' m R y := by
    unfold dt
    rw [hGdir, hP, fderiv_paraboloid]
    simp
  -- the backward heat operator of the test function
  have hback : -dt (testFn m R) z - lap (testFn m R) z
      = timeStep z.2 * ((2 * d + 1) * chiPow' m R y
          - 4 * distSq 0 z.1 * chiPow'' m R y) - η' * chi R y ^ (m + 2) := by
    have h1 : heatOp (testFn m R) z = _ := heatOp_mul hη2 hG2
    have h2 : dt (testFn m R) z = _ := dir_mul hηd hGd (0, 1)
    have hcross : gradInner (fun z : Rd d × ℝ => timeStep z.2)
        (fun z => chi R (P z) ^ (m + 2)) z = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hηx, zero_mul]
    have h3 : fderiv ℝ (fun z : Rd d × ℝ => timeStep z.2) z (0, 1) = η' := hdtη
    have h4 : fderiv ℝ (fun z : Rd d × ℝ => chi R (P z) ^ (m + 2)) z (0, 1)
        = -chiPow' m R y := hdtG
    rw [hPη, hPG, hcross] at h1
    rw [h3, h4] at h2
    have h5 : -dt (testFn m R) z - lap (testFn m R) z
        = heatOp (testFn m R) z - 2 * dt (testFn m R) z := by
      unfold heatOp
      ring
    rw [h5, h1, h2]
    ring
  have hgrad : gradInner (testFn m R) φ z
      = timeStep z.2 * chiPow' m R y * gradInner φ P z := by
    unfold gradInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : fderiv ℝ (testFn m R) z (spaceDir i) = _ := dir_mul hηd hGd (spaceDir i)
    rw [h1, hηx, hGdir]
    ring
  have hstep : 0 ≤ η' * chi R y ^ (m + 2) := mul_nonneg ht3 (pow_nonneg hc0 _)
  have hyval : y = -(distSq 0 z.1 + z.2) := paraboloid_cutoff z
  obtain ⟨hb1, hb2, hb3⟩ := hb R y
  have hdist := distSq_nonneg 0 z.1
  constructor
  · rintro ⟨-, -, hzu⟩
    have hdistR : distSq 0 z.1 ≤ 2 * R ^ 2 := by linarith
    have hcm : 0 ≤ chi R y ^ m := pow_nonneg hc0 _
    have hcm1 : 0 ≤ chi R y ^ (m + 1) := pow_nonneg hc0 _
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    constructor
    · have h1 : (2 * d + 1) * chiPow' m R y
          ≤ (2 * d + 1) * K * (chi R y ^ m / R ^ 2) := by
        have h2 : chiPow' m R y ≤ K * (chi R y ^ m / R ^ 2) := by
          refine (le_abs_self _).trans (hb1.trans ?_)
          rw [mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hK
          exact div_le_div_of_nonneg_right
            (pow_le_pow_of_le_one hc0 hc1 (Nat.le_succ m)) hR2.le
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (d : ℝ) + 1)
        linarith
      have h4 : -(4 * distSq 0 z.1 * chiPow'' m R y)
          ≤ 8 * K * (chi R y ^ m / R ^ 2) := by
        have h5 : -(distSq 0 z.1 * chiPow'' m R y)
            ≤ 2 * R ^ 2 * (K * chi R y ^ m / R ^ 4) := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul, abs_of_nonneg hdist]
          exact mul_le_mul hdistR hb2 (abs_nonneg _) (by positivity)
        have h6 : 2 * R ^ 2 * (K * chi R y ^ m / R ^ 4)
            = 2 * K * (chi R y ^ m / R ^ 2) := by
          field_simp
        linarith
      have h7 : (2 * d + 1) * chiPow' m R y - 4 * distSq 0 z.1 * chiPow'' m R y
          ≤ ((2 * d + 9) * K + 4 * B * K) * (chi R y ^ m / R ^ 2) := by
        have h8 : 0 ≤ 4 * B * K * (chi R y ^ m / R ^ 2) := by positivity
        linarith
      have h9 := mul_le_mul_of_nonneg_left h7 hη0
      rw [hback]
      linarith
    · have h1 : |gradInner φ P z| ≤ 4 * B * R := by
        refine (abs_gradInner_le hB hφ).trans ?_
        have h2 : √(gradInner P P z) ≤ 4 * R := by
          rw [hP, gradInner_paraboloid]
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 hB
        linarith
      rw [hgrad, abs_mul, abs_mul, abs_of_nonneg hη0]
      have h4 : |chiPow' m R y| * |gradInner φ P z|
          ≤ K * chi R y ^ (m + 1) / R ^ 2 * (4 * B * R) :=
        mul_le_mul hb1 h1 (abs_nonneg _) (by positivity)
      have h5 : K * chi R y ^ (m + 1) / R ^ 2 * (4 * B * R)
          = 4 * B * K * (chi R y ^ (m + 1) / R) := by
        field_simp
      have h6 : 0 ≤ (2 * d + 9) * K * (chi R y ^ (m + 1) / R) := by positivity
      have h7 : |chiPow' m R y| * |gradInner φ P z|
          ≤ ((2 * d + 9) * K + 4 * B * K) * (chi R y ^ (m + 1) / R) := by linarith
      have h8 := mul_le_mul_of_nonneg_left h7 hη0
      linarith
  · intro hout
    have hzero : chiPow' m R y = 0 ∧ chiPow'' m R y = 0 := by
      refine hb3 fun hmem => hout ⟨hz, ?_, ?_⟩
      · have h := hmem.2
        rw [hyval, neg_div] at h
        have h1 : 1 ≤ (distSq 0 z.1 + z.2) / R ^ 2 := by linarith
        rwa [le_div_iff₀ hR2, one_mul] at h1
      · have h := hmem.1
        rw [hyval, neg_div] at h
        have h1 : (distSq 0 z.1 + z.2) / R ^ 2 ≤ 2 := by linarith
        rwa [div_le_iff₀ hR2] at h1
    rw [hback, hgrad, hzero.1, hzero.2]
    constructor
    · simp only [mul_zero, sub_zero, zero_sub]
      linarith
    · ring

/-- The homogeneity estimate that replaces Hölder's inequality. -/
theorem homogeneous_bound {V ω κ α β : ℝ} (hV : 0 < V) (hω : 0 < ω) (hκ : 0 < κ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    V ^ α * ω ^ β ≤ κ ^ β * V ^ (α + β) + κ ^ (-α) * ω ^ (α + β) := by
  have h1 : 0 ≤ κ ^ β * V ^ (α + β) :=
    mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hV.le _)
  have h2 : 0 ≤ κ ^ (-α) * ω ^ (α + β) :=
    mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hω.le _)
  rcases le_total ω (κ * V) with h | h
  · have h3 : ω ^ β ≤ κ ^ β * V ^ β := by
      rw [← Real.mul_rpow hκ.le hV.le]
      exact Real.rpow_le_rpow hω.le h hβ
    have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hV.le α)
    rw [Real.rpow_add hV] at h1 ⊢
    linarith
  · have h3 : V ^ α ≤ κ ^ (-α) * ω ^ α := by
      rw [Real.rpow_neg hκ.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hκ _),
        ← Real.mul_rpow hV.le hκ.le, mul_comm V κ]
      exact Real.rpow_le_rpow (mul_pos hκ hV).le h hα
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hω.le β)
    rw [Real.rpow_add hω] at h2 ⊢
    linarith

/-- The cutoff error terms.  Here `w` is the value of `χ`. -/
theorem cutoff_error {p V w R κ : ℝ} {m : ℕ} (hp : 1 < p) (hV : 0 < V) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hR : 1 ≤ R) (hκ : 0 < κ) (hm : (2 * p - 1) / (p - 1) ≤ m) :
    V * (w ^ m / R ^ 2) ≤ κ ^ (2 * p - 2) * (V ^ (2 * p - 1) * w ^ (m + 2))
        + κ ^ (-1 : ℝ) * R ^ (-((2 * p - 1) / (p - 1))) ∧
    V ^ p * (w ^ (m + 1) / R) ≤ κ ^ (p - 1) * (V ^ (2 * p - 1) * w ^ (m + 2))
        + κ ^ (-p) * R ^ (-((2 * p - 1) / (p - 1))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hr : 0 < (2 * p - 1) / (p - 1) := div_pos (by linarith) hp1
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hm
    linarith
  rcases hw0.eq_or_lt with rfl | hw
  · rw [zero_pow hm0, zero_pow (by omega : m + 1 ≠ 0), zero_pow (by omega : m + 2 ≠ 0)]
    simp only [zero_div, mul_zero, zero_add]
    constructor <;> positivity
  -- the homogeneous variable
  have hRw : 0 < R * w := mul_pos hR0 hw
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℝ, ω = (R * w) ^ (-(1 / (p - 1))) := ⟨_, rfl⟩
  have hω : 0 < ω := by rw [hωdef]; exact Real.rpow_pos_of_pos hRw _
  have hωpow : ∀ s : ℝ, ω ^ s = (R * w) ^ (-(s / (p - 1))) := by
    intro s
    rw [hωdef, ← Real.rpow_mul hRw.le]
    congr 1
    ring
  have hω1 : ω ^ (p - 1) = (R * w)⁻¹ := by
    rw [hωpow, div_self hp1.ne', Real.rpow_neg_one]
  have hω2 : ω ^ (2 * p - 2) = ((R * w) ^ 2)⁻¹ := by
    rw [hωpow, show (2 * p - 2) / (p - 1) = 2 by field_simp,
      Real.rpow_neg hRw.le, Real.rpow_two]
  have hωq : w ^ (m + 2) * ω ^ (2 * p - 1) ≤ R ^ (-((2 * p - 1) / (p - 1))) := by
    rw [hωpow, Real.mul_rpow hR0.le hw.le, ← Real.rpow_natCast w (m + 2),
      mul_left_comm, ← Real.rpow_add hw]
    refine mul_le_of_le_one_right (Real.rpow_nonneg hR0.le _)
      (Real.rpow_le_one hw.le hw1 ?_)
    push_cast
    linarith
  have hwm : 0 < w ^ (m + 2) := pow_pos hw _
  constructor
  · have h := homogeneous_bound (α := 1) (β := 2 * p - 2) hV hω hκ zero_le_one
      (by linarith)
    rw [Real.rpow_one, hω2, show 1 + (2 * p - 2) = 2 * p - 1 by ring] at h
    have h1 := mul_le_mul_of_nonneg_left h hwm.le
    have h2 := mul_le_mul_of_nonneg_left hωq (Real.rpow_nonneg hκ.le (-1))
    have h3 : V * (w ^ m / R ^ 2) = w ^ (m + 2) * (V * ((R * w) ^ 2)⁻¹) := by
      rw [pow_add]
      field_simp
    rw [h3]
    linarith
  · have h := homogeneous_bound (α := p) (β := p - 1) hV hω hκ (by linarith) hp1.le
    rw [hω1, show p + (p - 1) = 2 * p - 1 by ring] at h
    have h1 := mul_le_mul_of_nonneg_left h hwm.le
    have h2 := mul_le_mul_of_nonneg_left hωq (Real.rpow_nonneg hκ.le (-p))
    have h3 : V ^ p * (w ^ (m + 1) / R) = w ^ (m + 2) * (V ^ p * (R * w)⁻¹) := by
      rw [pow_succ w (m + 1)]
      field_simp
    rw [h3]
    linarith

end OpenProblems.QEDM094

/-!
# The integral argument

For `1 < p ≤ 1 + 1/d` no positive function `V` on `ℝ^d × (0,∞)` can satisfy
`2 div(V^p ∇φ) + c V^(2p-1) ≤ (∂ₜ - Δ) Y` with `0 ≤ Y ≤ 2V`.  The inequality is
tested against parabolic cutoffs.  A first choice of a free parameter bounds the
integral of `V^(2p-1)`, and a second choice shows that the integral is zero.
The second step includes the critical exponent `p = 1 + 1/d`.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- The derivatives of a function vanish outside its support. -/
theorem derivs_eq_zero {ζ : Rd d × ℝ → ℝ} {z : Rd d × ℝ} (hz : z ∉ tsupport ζ) :
    dt ζ z = 0 ∧ lap ζ z = 0 ∧ ∀ φ : Rd d × ℝ → ℝ, gradInner ζ φ z = 0 := by
  have hdz : ∀ e : Rd d × ℝ, (fun y => fderiv ℝ ζ y e) =ᶠ[𝓝 z] fun _ => 0 := fun e =>
    notMem_tsupport_iff_eventuallyEq.mp fun h => hz (tsupport_dir_subset ζ e h)
  refine ⟨(hdz (0, 1)).self_of_nhds, Finset.sum_eq_zero fun i _ => ?_,
    fun φ => Finset.sum_eq_zero fun i _ => ?_⟩
  · have h1 := (hdz (spaceDir i)).fderiv_eq (𝕜 := ℝ)
    simp only [spaceDir] at h1
    rw [h1]
    simp
  · have h1 : fderiv ℝ ζ z (spaceDir i) = 0 := (hdz (spaceDir i)).self_of_nhds
    rw [h1, zero_mul]

/-- A product is integrable if one factor is continuous with compact support in
positive times and the other is continuous there. -/
theorem integrable_mul_of_support {f g ζ : Rd d × ℝ → ℝ} (hf : Continuous f)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ positiveTimes d)
    (hfζ : ∀ z, z ∉ tsupport ζ → f z = 0) (hg : ContinuousOn g (positiveTimes d)) :
    Integrable fun z => f z * g z := by
  have hsub : tsupport f ⊆ tsupport ζ := by
    refine closure_minimal (fun z hz => ?_) isClosed_closure
    by_contra h
    exact hz (hfζ z h)
  have hfc : HasCompactSupport f := hζc.of_isClosed_subset isClosed_closure hsub
  exact (continuous_mul_of_tsupport isOpen_positiveTimes hf (hsub.trans hζU)
    hg).integrable_of_hasCompactSupport hfc.mul_right

/-- The tested inequality. -/
theorem tested_inequality {p c : ℝ} {φ V Y ζ : Rd d × ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hV : ContDiffOn ℝ 2 V (positiveTimes d)) (hVpos : ∀ z ∈ positiveTimes d, 0 < V z)
    (hY : ContDiffOn ℝ 2 Y (positiveTimes d))
    (hineq : ∀ z ∈ positiveTimes d,
      2 * (gradInner (fun y => V y ^ p) φ z + lap φ z * V z ^ p) + c * V z ^ (2 * p - 1)
        ≤ heatOp Y z)
    (hζ : ContDiff ℝ 2 ζ) (hζ0 : ∀ z, 0 ≤ ζ z) (hζc : HasCompactSupport ζ)
    (hζU : tsupport ζ ⊆ positiveTimes d) :
    Integrable (fun z => ζ z * V z ^ (2 * p - 1)) ∧
    Integrable (fun z => (-dt ζ z - lap ζ z) * Y z + 2 * (gradInner ζ φ z * V z ^ p)) ∧
    c * ∫ z, ζ z * V z ^ (2 * p - 1)
      ≤ ∫ z, ((-dt ζ z - lap ζ z) * Y z + 2 * (gradInner ζ φ z * V z ^ p)) := by
  have hpow : ∀ r : ℝ, ContDiffOn ℝ 1 (fun z => V z ^ r) (positiveTimes d) := fun r =>
    (hV.of_le (by norm_num)).rpow_const_of_ne fun z hz => (hVpos z hz).ne'
  have hdir : ∀ {f : Rd d × ℝ → ℝ}, ContDiff ℝ 2 f → ∀ e,
      ContDiff ℝ 1 fun z => fderiv ℝ f z e := fun hf e =>
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hlap : ∀ {f : Rd d × ℝ → ℝ}, ContDiff ℝ 2 f → Continuous (lap f) := fun hf =>
    continuous_finsetSum _ fun i _ =>
      ((hdir hf _).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgrad : Continuous (gradInner ζ φ) := continuous_finsetSum _ fun i _ =>
    (hdir hζ _).continuous.mul (hdir hφ _).continuous
  have hzero : ∀ z, z ∉ tsupport ζ → ζ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  -- integrability of every term
  have hI1 : Integrable fun z => ζ z * V z ^ (2 * p - 1) :=
    integrable_mul_of_support hζ.continuous hζc hζU hzero (hpow _).continuousOn
  have hI2 : Integrable fun z => ζ z * heatOp Y z :=
    integrable_mul_of_support hζ.continuous hζc hζU hzero (continuousOn_heatOp hY)
  have hdivc : ContinuousOn (fun z => gradInner (fun y => V y ^ p) φ z + lap φ z * V z ^ p)
      (positiveTimes d) := by
    refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ => ?_)
      ((hlap hφ).continuousOn.mul (hpow p).continuousOn)
    exact (((hpow p).continuousOn_fderiv_of_isOpen isOpen_positiveTimes
      le_rfl).clm_apply continuousOn_const).mul (hdir hφ _).continuous.continuousOn
  have hI3 : Integrable fun z =>
      ζ z * (gradInner (fun y => V y ^ p) φ z + lap φ z * V z ^ p) :=
    integrable_mul_of_support hζ.continuous hζc hζU hzero hdivc
  have hI4 : Integrable fun z => (-dt ζ z - lap ζ z) * Y z := by
    refine integrable_mul_of_support ((hdir hζ _).continuous.neg.sub (hlap hζ)) hζc hζU
      (fun z hz => ?_) hY.continuousOn
    obtain ⟨h1, h2, -⟩ := derivs_eq_zero hz
    rw [h1, h2]
    simp
  have hI5 : Integrable fun z => gradInner ζ φ z * V z ^ p :=
    integrable_mul_of_support hgrad hζc hζU (fun z hz => (derivs_eq_zero hz).2.2 φ)
      (hpow p).continuousOn
  refine ⟨hI1, hI4.add (hI5.const_mul 2), ?_⟩
  -- integrate the inequality and use Green's identities
  have hle : ∫ z, (2 * (ζ z * (gradInner (fun y => V y ^ p) φ z + lap φ z * V z ^ p))
      + c * (ζ z * V z ^ (2 * p - 1))) ≤ ∫ z, ζ z * heatOp Y z := by
    refine integral_mono ((hI3.const_mul 2).add (hI1.const_mul c)) hI2 fun z => ?_
    by_cases hz : z ∈ positiveTimes d
    · have h := mul_le_mul_of_nonneg_left (hineq z hz) (hζ0 z)
      simp only
      linarith
    · simp only [hzero z fun h => hz (hζU h)]
      simp
  rw [integral_add (hI3.const_mul 2) (hI1.const_mul c), integral_const_mul,
    integral_const_mul, integral_mul_heatOp hY hζ hζc hζU,
    integral_mul_divergence (hpow p) hφ (hζ.of_le (by norm_num)) hζc hζU] at hle
  rw [integral_add hI4 (hI5.const_mul 2), integral_const_mul]
  linarith

/-- The pointwise bound for the error terms. -/
theorem exists_error_bound (d : ℕ) {p B : ℝ} (hp : 1 < p) (hB : 0 ≤ B) :
    ∃ (m : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (φ V Y : Rd d × ℝ → ℝ) (R κ : ℝ), 1 ≤ R → 0 < κ →
      (∀ z, gradInner φ φ z ≤ B ^ 2) →
      (∀ z ∈ positiveTimes d, 0 < V z ∧ 0 ≤ Y z ∧ Y z ≤ 2 * V z) →
      ∀ z, (-dt (testFn m R) z - lap (testFn m R) z) * Y z
          + 2 * (gradInner (testFn m R) φ z * V z ^ p)
        ≤ (annulus d R).indicator (fun z =>
          K * (κ ^ (2 * p - 2) + κ ^ (p - 1)) * (testFn m R z * V z ^ (2 * p - 1))
            + K * (κ ^ (-1 : ℝ) + κ ^ (-p)) * R ^ (-((2 * p - 1) / (p - 1)))) z := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((2 * p - 1) / (p - 1))
  obtain ⟨K, hK, hbound⟩ := exists_testFn_bound d m hB
  refine ⟨m, 2 * K, by positivity, fun φ V Y R κ hR hκ hφ hVY z => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  by_cases hz : z ∈ positiveTimes d
  · obtain ⟨hV, hY0, hY⟩ := hVY z hz
    obtain ⟨hin, hout⟩ := hbound R φ z hR hz (hφ z)
    have hVp : 0 < V z ^ p := Real.rpow_pos_of_pos hV _
    by_cases hA : z ∈ annulus d R
    · rw [indicator_of_mem hA]
      obtain ⟨h1, h2⟩ := hin hA
      obtain ⟨hη0, hη1⟩ := timeStep_mem z.2
      obtain ⟨hc0, hc1⟩ := chi_mem R (paraboloid 0 0 (-1) z)
      obtain ⟨h3, h4⟩ := cutoff_error hp hV hc0 hc1 hR hκ hm
      unfold testFn
      unfold testFn at h1 h2
      set w := chi R (paraboloid 0 0 (-1) z)
      set η := timeStep z.2
      set E := R ^ (-((2 * p - 1) / (p - 1)))
      have hE : 0 ≤ E := Real.rpow_nonneg hR0.le _
      have hb : 0 ≤ κ ^ (-1 : ℝ) + κ ^ (-p) :=
        add_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hκ.le _)
      have h5 := mul_le_mul_of_nonneg_right h1 hY0
      have h6 : K * (η * (w ^ m / R ^ 2)) * Y z ≤ K * (η * (w ^ m / R ^ 2)) * (2 * V z) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
      have h7 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h2) hVp.le
      have h8 := mul_le_mul_of_nonneg_left (add_le_add h3 h4)
        (by positivity : 0 ≤ 2 * K * η)
      have h9 : 2 * K * η * ((κ ^ (-1 : ℝ) + κ ^ (-p)) * E)
          ≤ 2 * K * 1 * ((κ ^ (-1 : ℝ) + κ ^ (-p)) * E) := by
        gcongr
      linarith
    · rw [indicator_of_notMem hA]
      obtain ⟨h1, h2⟩ := hout hA
      rw [h2, zero_mul, mul_zero, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg h1 hY0
  · have hA : z ∉ annulus d R := fun h => hz h.1
    obtain ⟨h1, h2, h3⟩ := derivs_eq_zero fun h => hz (tsupport_testFn_positive m hR0 h)
    rw [indicator_of_notMem hA, h1, h2, h3]
    simp

/-- The annulus is measurable. -/
theorem measurableSet_annulus (R : ℝ) : MeasurableSet (annulus d R) := by
  have hc : Continuous fun z : Rd d × ℝ => distSq 0 z.1 + z.2 := by
    unfold distSq
    fun_prop
  exact isOpen_positiveTimes.measurableSet.inter
    ((isClosed_le continuous_const hc).measurableSet.inter
      (isClosed_le hc continuous_const).measurableSet)

/-- The volume of the annulus. -/
theorem volume_annulus_le {R : ℝ} (hR : 0 < R) :
    volume (annulus d R) ≠ ⊤ ∧
      (volume : Measure (Rd d × ℝ)).real (annulus d R) ≤ (4 * R) ^ d * (2 * R ^ 2) := by
  have hsub : annulus d R ⊆ Icc (fun _ : Fin d => -(2 * R)) (fun _ => 2 * R)
      ×ˢ Icc (0 : ℝ) (2 * R ^ 2) := fun z hz => mem_box_of_le hR hz.1.le hz.2.2
  have hK : IsCompact (Icc (fun _ : Fin d => -(2 * R)) (fun _ => 2 * R)
      ×ˢ Icc (0 : ℝ) (2 * R ^ 2)) := isCompact_Icc.prod isCompact_Icc
  have hfin := hK.measure_ne_top (μ := (volume : Measure (Rd d × ℝ)))
  refine ⟨measure_ne_top_of_subset hsub hfin, ?_⟩
  refine (measureReal_mono hsub hfin).trans (le_of_eq ?_)
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Icc_pi_toReal (fun _ => by linarith), Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith [sq_nonneg R])]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The volume factor is bounded exactly when `p ≤ 1 + 1/d`. -/
theorem volume_factor_le (hd : 1 ≤ d) {p R : ℝ} (hp : 1 < p) (hpd : p ≤ 1 + 1 / (d : ℝ))
    (hR : 1 ≤ R) :
    (4 * R) ^ d * (2 * R ^ 2) * R ^ (-((2 * p - 1) / (p - 1))) ≤ 2 * 4 ^ d := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp : (d : ℝ) + 2 + -((2 * p - 1) / (p - 1)) ≤ 0 := by
    have h1 : (d : ℝ) * (p - 1) ≤ 1 := by
      have h2 : p - 1 ≤ 1 / (d : ℝ) := by linarith
      rw [le_div_iff₀ hd0] at h2
      linarith
    have h3 : (d : ℝ) + 2 ≤ (2 * p - 1) / (p - 1) := by
      rw [le_div_iff₀ hp1]
      linarith
    linarith
  have h1 : (4 * R) ^ d * (2 * R ^ 2) * R ^ (-((2 * p - 1) / (p - 1)))
      = 2 * 4 ^ d * R ^ ((d : ℝ) + 2 + -((2 * p - 1) / (p - 1))) := by
    rw [Real.rpow_add hR0, Real.rpow_add hR0, Real.rpow_natCast, Real.rpow_two, mul_pow]
    ring
  rw [h1]
  exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hR hexp)

/-- The density whose integral is shown to vanish. -/
noncomputable def density (p : ℝ) (V : Rd d × ℝ → ℝ) (z : Rd d × ℝ) : ℝ :=
  timeStep z.2 * V z ^ (2 * p - 1)

/-- The density is nonnegative. -/
theorem density_nonneg {p : ℝ} {V : Rd d × ℝ → ℝ} (hV : ∀ z ∈ positiveTimes d, 0 < V z)
    (z : Rd d × ℝ) : 0 ≤ density p V z := by
  by_cases hz : z ∈ positiveTimes d
  · exact mul_nonneg (timeStep_mem _).1 (Real.rpow_nonneg (hV z hz).le _)
  · have h1 : z.2 ≤ 0 := not_lt.mp hz
    have h2 : timeStep z.2 = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [density, h2, zero_mul]

/-- The density is continuous. -/
theorem continuous_density {p : ℝ} {V : Rd d × ℝ → ℝ}
    (hVc : ContinuousOn V (positiveTimes d)) (hV : ∀ z ∈ positiveTimes d, 0 < V z) :
    Continuous (density p V) := by
  refine continuous_mul_of_tsupport isOpen_positiveTimes
    (contDiff_timeStep (d := d)).continuous ?_
    (hVc.rpow_const fun z hz => Or.inl (hV z hz).ne')
  have hsub : tsupport (fun z : Rd d × ℝ => timeStep z.2) ⊆ {z | 1 / 2 ≤ z.2} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const continuous_snd)
    by_contra h
    have h1 : z.2 < 1 / 2 := not_le.mp h
    exact hz (Real.smoothTransition.zero_of_nonpos (by linarith))
  exact hsub.trans fun z hz =>
    show (0 : ℝ) < z.2 from lt_of_lt_of_le one_half_pos hz

/-- There is no positive solution of the corrected inequality if
`1 < p ≤ 1 + 1/d`. -/
theorem no_positive_solution (hd : 1 ≤ d) {p B c : ℝ} (hp : 1 < p)
    (hpd : p ≤ 1 + 1 / (d : ℝ)) (hB : 0 ≤ B) (hc : 0 < c) {φ V Y : Rd d × ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hgφ : ∀ z, gradInner φ φ z ≤ B ^ 2)
    (hV : ContDiffOn ℝ 2 V (positiveTimes d)) (hY : ContDiffOn ℝ 2 Y (positiveTimes d))
    (hVY : ∀ z ∈ positiveTimes d, 0 < V z ∧ 0 ≤ Y z ∧ Y z ≤ 2 * V z)
    (hineq : ∀ z ∈ positiveTimes d,
      2 * (gradInner (fun y => V y ^ p) φ z + lap φ z * V z ^ p) + c * V z ^ (2 * p - 1)
        ≤ heatOp Y z) : False := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hVpos : ∀ z ∈ positiveTimes d, 0 < V z := fun z hz => (hVY z hz).1
  obtain ⟨m, K, hK, herr⟩ := exists_error_bound d hp hB
  set f := density p V with hf
  have hf0 : ∀ z, 0 ≤ f z := density_nonneg hVpos
  have hfc : Continuous f := continuous_density hV.continuousOn hVpos
  -- the tested densities
  set g : ℝ → Rd d × ℝ → ℝ := fun R z => testFn m R z * V z ^ (2 * p - 1) with hg
  have hgf : ∀ R z, g R z = f z * chi R (paraboloid 0 0 (-1) z) ^ (m + 2) := by
    intro R z
    simp only [hg, hf, testFn, density]
    ring
  have hg0 : ∀ R z, 0 ≤ g R z := fun R z => by
    rw [hgf]
    exact mul_nonneg (hf0 z) (pow_nonneg (chi_mem R _).1 _)
  have hgle : ∀ R z, g R z ≤ f z := fun R z => by
    rw [hgf]
    exact mul_le_of_le_one_right (hf0 z) (pow_le_one₀ (chi_mem R _).1 (chi_mem R _).2)
  -- the tested inequality with the error bound
  have hmain : ∀ R κ : ℝ, 1 ≤ R → 0 < κ → Integrable (g R) ∧
      c * ∫ z, g R z ≤ K * (κ ^ (2 * p - 2) + κ ^ (p - 1)) * (∫ z in annulus d R, g R z)
        + K * (κ ^ (-1 : ℝ) + κ ^ (-p)) * (2 * 4 ^ d) := by
    intro R κ hR hκ
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    obtain ⟨hI1, hI2, hle⟩ := tested_inequality hφ hV hVpos hY hineq
      (contDiff_testFn m R)
      (fun z => mul_nonneg (timeStep_mem _).1 (pow_nonneg (chi_mem R _).1 _))
      (hasCompactSupport_testFn m hR0) (tsupport_testFn_positive m hR0)
    obtain ⟨hvol, hvolle⟩ := volume_annulus_le (d := d) hR0
    have hconst : IntegrableOn (fun _ : Rd d × ℝ =>
        K * (κ ^ (-1 : ℝ) + κ ^ (-p)) * R ^ (-((2 * p - 1) / (p - 1)))) (annulus d R) :=
      integrableOn_const hvol
    have hIg : IntegrableOn (fun z =>
        K * (κ ^ (2 * p - 2) + κ ^ (p - 1)) * g R z) (annulus d R) :=
      (hI1.const_mul _).integrableOn
    refine ⟨hI1, hle.trans ?_⟩
    have hmono := integral_mono hI2
      ((integrable_indicator_iff (measurableSet_annulus R)).mpr (hIg.add hconst))
      (herr φ V Y R κ hR hκ hgφ hVY)
    refine hmono.trans ?_
    rw [integral_indicator (measurableSet_annulus R)]
    simp only [Pi.add_apply]
    rw [integral_add hIg hconst, integral_const_mul, setIntegral_const, smul_eq_mul]
    refine add_le_add le_rfl ?_
    have hb : 0 ≤ K * (κ ^ (-1 : ℝ) + κ ^ (-p)) := mul_nonneg hK
      (add_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hκ.le _))
    have hE : 0 ≤ R ^ (-((2 * p - 1) / (p - 1))) := Real.rpow_nonneg hR0.le _
    have h1 := (mul_le_mul_of_nonneg_right hvolle hE).trans (volume_factor_le hd hp hpd hR)
    have h2 := mul_le_mul_of_nonneg_left h1 hb
    linarith
  -- first choice of the parameter: the integrals are bounded
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∫ z, g R z ≤ C := by
    obtain ⟨t, ht0, ht1, htc⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ K * (t ^ 2 + t) ≤ c / 2 := by
      refine ⟨min 1 (c / (4 * (K + 1))), by positivity, min_le_left _ _, ?_⟩
      set t := min 1 (c / (4 * (K + 1)))
      have ht0 : 0 < t := by positivity
      have ht1 : t ≤ 1 := min_le_left _ _
      have h1 : t ≤ c / (4 * (K + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : t ^ 2 ≤ t := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hK
      linarith
    set κ := t ^ (1 / (p - 1)) with hκdef
    have hκ : 0 < κ := Real.rpow_pos_of_pos ht0 _
    have hκ1 : κ ^ (p - 1) = t := by
      rw [hκdef, ← Real.rpow_mul ht0.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
    have hκ2 : κ ^ (2 * p - 2) = t ^ 2 := by
      rw [show 2 * p - 2 = (p - 1) * 2 by ring, Real.rpow_mul hκ.le, hκ1, Real.rpow_two]
    refine ⟨K * (κ ^ (-1 : ℝ) + κ ^ (-p)) * (2 * 4 ^ d) / (c / 2), fun R hR => ?_⟩
    obtain ⟨hI, hle⟩ := hmain R κ hR hκ
    rw [hκ1, hκ2] at hle
    have h1 : ∫ z in annulus d R, g R z ≤ ∫ z, g R z :=
      setIntegral_le_integral hI (Eventually.of_forall (hg0 R))
    have h2 : 0 ≤ ∫ z in annulus d R, g R z := integral_nonneg (hg0 R)
    have h3 := mul_le_mul htc h1 h2 (by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the density is integrable
  have hcover : AECover volume atTop
      fun n : ℕ => {z : Rd d × ℝ | distSq 0 z.1 + z.2 ≤ ((n : ℝ) + 1) ^ 2} := by
    have hcont : Continuous fun z : Rd d × ℝ => distSq 0 z.1 + z.2 := by
      unfold distSq
      fun_prop
    refine ⟨Eventually.of_forall fun z => ?_,
      fun n => (isClosed_le hcont continuous_const).measurableSet⟩
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (distSq 0 z.1 + z.2)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    change distSq 0 z.1 + z.2 ≤ ((n : ℝ) + 1) ^ 2
    nlinarith
  have hRn : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hgI : ∀ n : ℕ, Integrable (g ((n : ℝ) + 1)) := fun n =>
    (hmain _ 1 (hRn n) one_pos).1
  have hgeq : ∀ n : ℕ, ∀ z ∈ {z : Rd d × ℝ | distSq 0 z.1 + z.2 ≤ ((n : ℝ) + 1) ^ 2},
      g ((n : ℝ) + 1) z = f z := by
    intro n z hz
    have hR2 : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
    have h1 : chi ((n : ℝ) + 1) (paraboloid 0 0 (-1) z) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      have h2 : (distSq 0 z.1 + z.2) / ((n : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one hR2).mpr hz
      rw [paraboloid_cutoff, neg_div]
      linarith
    rw [hgf, h1, one_pow, mul_one]
  have hfI : Integrable f := by
    refine hcover.integrable_of_integral_bounded_of_nonneg_ae C (fun n => ?_)
      (Eventually.of_forall hf0) (Eventually.of_forall fun n => ?_)
    · exact ((hgI n).integrableOn).congr_fun (hgeq n) (hcover.measurableSet n)
    · rw [← setIntegral_congr_fun (hcover.measurableSet n) (hgeq n)]
      exact (setIntegral_le_integral (hgI n) (Eventually.of_forall (hg0 _))).trans
        (hC _ (hRn n))
  -- the integral over the annulus tends to zero
  have htail : Tendsto (fun n : ℕ => ∫ z in annulus d ((n : ℝ) + 1), f z) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ∫ z, (annulus d ((n : ℝ) + 1)).indicator f z) atTop
        (𝓝 (∫ _z : Rd d × ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence f
        (fun n => (hfc.aestronglyMeasurable).indicator (measurableSet_annulus _)) hfI
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · refine (norm_indicator_le_norm_self f z).trans (le_of_eq ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge (distSq 0 z.1 + z.2)
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
        have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [indicator_of_notMem]
        intro hz
        have h3 := hz.2.1
        nlinarith
    simp only [integral_zero] at h
    exact h.congr fun n => integral_indicator (measurableSet_annulus _)
  have hfull : Tendsto (fun n : ℕ =>
      ∫ z in {z : Rd d × ℝ | distSq 0 z.1 + z.2 ≤ ((n : ℝ) + 1) ^ 2}, f z) atTop
      (𝓝 (∫ z, f z)) := hcover.integral_tendsto_of_countably_generated hfI
  -- second choice of the parameter: the integral is zero
  have hbig : ∀ κ : ℝ, 0 < κ →
      c * ∫ z, f z ≤ K * (κ ^ (-1 : ℝ) + κ ^ (-p)) * (2 * 4 ^ d) := by
    intro κ hκ
    have ha : 0 ≤ K * (κ ^ (2 * p - 2) + κ ^ (p - 1)) := mul_nonneg hK
      (add_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hκ.le _))
    have hlim := (htail.const_mul (K * (κ ^ (2 * p - 2) + κ ^ (p - 1)))).add_const
      (K * (κ ^ (-1 : ℝ) + κ ^ (-p)) * (2 * 4 ^ d))
    rw [mul_zero, zero_add] at hlim
    refine le_of_tendsto_of_tendsto' (hfull.const_mul c) hlim fun n => ?_
    obtain ⟨hI, hle⟩ := hmain _ κ (hRn n) hκ
    have h1 : ∫ z in {z : Rd d × ℝ | distSq 0 z.1 + z.2 ≤ ((n : ℝ) + 1) ^ 2}, f z
        ≤ ∫ z, g ((n : ℝ) + 1) z := by
      rw [← setIntegral_congr_fun (hcover.measurableSet n) (hgeq n)]
      exact setIntegral_le_integral hI (Eventually.of_forall (hg0 _))
    have h2 : ∫ z in annulus d ((n : ℝ) + 1), g ((n : ℝ) + 1) z
        ≤ ∫ z in annulus d ((n : ℝ) + 1), f z :=
      integral_mono hI.integrableOn hfI.integrableOn (hgle _)
    have h3 := mul_le_mul_of_nonneg_left h1 hc.le
    have h4 := mul_le_mul_of_nonneg_left h2 ha
    linarith
  have hfpos : 0 < ∫ z, f z := by
    rw [integral_pos_iff_support_of_nonneg hf0 hfI]
    have hopen : IsOpen {z : Rd d × ℝ | 1 < z.2} := isOpen_lt continuous_const continuous_snd
    refine (hopen.measure_pos volume ⟨(0, 2), by norm_num⟩).trans_le
      (measure_mono fun z hz => ?_)
    have hz1 : 1 < z.2 := hz
    have h1 : timeStep z.2 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : 0 < V z := hVpos z (show 0 < z.2 by linarith)
    have h3 : f z = V z ^ (2 * p - 1) := by rw [hf, density, h1, one_mul]
    exact (h3 ▸ Real.rpow_pos_of_pos h2 _).ne'
  set L := ∫ z, f z
  set D := K * 2 * (2 * 4 ^ d) with hD
  have hD0 : 0 ≤ D := by positivity
  have hcL : 0 < c * L := mul_pos hc hfpos
  set κ := 1 + D / (c * L) with hκdef
  have hκ1 : 1 ≤ κ := le_add_of_nonneg_right (by positivity)
  have hκ0 : 0 < κ := zero_lt_one.trans_le hκ1
  have h1 : κ ^ (-p) ≤ κ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hκ1 (by linarith)
  have h2 : c * L ≤ D * κ⁻¹ := by
    refine (hbig κ hκ0).trans ?_
    rw [Real.rpow_neg_one] at h1 ⊢
    have h3 : K * (2 * 4 ^ d) * (κ⁻¹ + κ ^ (-p)) ≤ K * (2 * 4 ^ d) * (κ⁻¹ + κ⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) (by positivity)
    rw [hD]
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ hκ0, hκdef, mul_add, mul_one,
    mul_div_cancel₀ _ hcL.ne'] at h2
  linarith

end OpenProblems.QEDM094

/-!
# No global solutions for `1 < p ≤ 1 + 1/d`

A global solution is positive for positive times.  The bounded variable and its
correction then contradict the integral argument.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- A small value of `V` controls the corrected function. -/
theorem exists_corrector_bounds {p B : ℝ} (hp : 1 < p) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (φ ψ V : Rd d × ℝ → ℝ) (z : Rd d × ℝ), 0 < V z → V z ≤ δ →
      |φ z| ≤ B → |ψ z| ≤ B →
      0 ≤ corrected p φ ψ V z ∧ corrected p φ ψ V z ≤ 2 * V z := by
  have hs : 0 < (p - 1) / 2 := by linarith
  obtain ⟨x₀, hx₀def⟩ : ∃ x₀ : ℝ, x₀ = (3 * B + 1)⁻¹ := ⟨_, rfl⟩
  have hx₀ : 0 < x₀ := by rw [hx₀def]; positivity
  have hx₀1 : x₀ ≤ 1 := by
    rw [hx₀def]
    exact inv_le_one_of_one_le₀ (by linarith)
  refine ⟨x₀ ^ (1 / ((p - 1) / 2)), Real.rpow_pos_of_pos hx₀ _, ?_⟩
  intro φ ψ V z hpos hδ hφ hψ
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = V z ^ ((p - 1) / 2) := ⟨_, rfl⟩
  have hx : 0 < x := by rw [hxdef]; exact Real.rpow_pos_of_pos hpos _
  have hxx₀ : x ≤ x₀ := by
    have h := Real.rpow_le_rpow hpos.le hδ hs.le
    rwa [← Real.rpow_mul hx₀.le, one_div_mul_cancel hs.ne', Real.rpow_one, ← hxdef] at h
  have hxpow : ∀ n : ℕ, V z * x ^ n = V z ^ (1 + (p - 1) / 2 * n) := fun n => by
    rw [hxdef, Real.rpow_add hpos, Real.rpow_one, Real.rpow_mul hpos.le,
      Real.rpow_natCast]
  have e1 : V z ^ p = V z * x ^ 2 := by
    rw [hxpow]; congr 1; push_cast; ring
  have e2 : V z ^ (1 + (p - 1) / 2) = V z * x ^ 1 := by
    rw [hxpow]; congr 1; push_cast; ring
  have e3 : V z ^ (2 * p - 1) = V z * x ^ 4 := by
    rw [hxpow]; congr 1; push_cast; ring
  have hpoly := abs_poly_le (K := 2) (L := 1) (R := 1) hB zero_le_two zero_le_one
    zero_le_one hx (hxx₀.trans hx₀1) hφ hψ
  have hsmall : (2 * B + 1 + 1 * B) * x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hxx₀ (by positivity : 0 ≤ 2 * B + 1 + 1 * B)
    refine h.trans (le_of_eq ?_)
    rw [hx₀def, show 2 * B + 1 + 1 * B = 3 * B + 1 by ring]
    exact mul_inv_cancel₀ (by positivity)
  obtain ⟨hlow, hupp⟩ := abs_le.mp (hpoly.trans hsmall)
  have hform : corrected p φ ψ V z
      = V z * (1 + (-(2 * φ z * x ^ 2) - 1 * x + 1 * ψ z * x ^ 4)) := by
    unfold corrected
    rw [e1, e2, e3]
    ring
  rw [hform]
  refine ⟨mul_nonneg hpos.le (by linarith), ?_⟩
  have h := mul_le_mul_of_nonneg_left hupp hpos.le
  linarith

/-- A value of the shift for which the bounded variable is small. -/
theorem exists_boundedVar_le {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 < k ∧ boundedVar p k = δ := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  refine ⟨δ ^ (-(p - 1)) / (p - 1), div_pos (Real.rpow_pos_of_pos hδ _) hp1, ?_⟩
  unfold boundedVar
  rw [mul_div_cancel₀ _ hp1.ne', ← Real.rpow_mul hδ.le,
    show -(p - 1) * -(1 / (p - 1)) = 1 by field_simp, Real.rpow_one]

/-- A global solution is positive for positive times. -/
theorem IsGlobalSolution.pos {a : Rd d → ℝ} {p : ℝ} {u₀ : Rd d → ℝ}
    {u : Rd d × ℝ → ℝ} (hu : IsGlobalSolution d a p u₀ u) (hp : 1 < p)
    {A : ℝ} (hA : ∀ x, |a x| ≤ A) {x₀ : Rd d} (hx₀ : 0 < u₀ x₀) :
    ∀ z ∈ positiveTimes d, 0 < u z := by
  obtain ⟨hC2, hcont, hinit, hnonneg, hbdd, heq⟩ := hu
  rintro ⟨x₁, t₁⟩ ht₁
  obtain ⟨M, hM⟩ := hbdd t₁
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have ht₁0 : 0 < t₁ := ht₁
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (x₁, t₁) ht₁0.le le_rfl)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x₁)
  refine pos_of_supersolution (C := A * M ^ (p - 1)) hC2 hcont hnonneg
    (by rw [hinit]; exact hx₀) ht₁0 (mul_nonneg hA0 (Real.rpow_nonneg hM0 _))
    (fun z hz hzt => ?_) x₁
  have hu0 := hnonneg z hz.le
  have huM : u z ≤ M := (le_abs_self _).trans (hM z hz.le hzt)
  have hheat : heatOp u z = a z.1 * u z ^ p := by
    unfold heatOp
    rw [heq z hz]
    ring
  rw [hheat]
  have hpow : u z ^ p ≤ M ^ (p - 1) * u z := by
    have h1 : u z ^ p = u z ^ (p - 1) * u z := by
      rcases hu0.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith : p ≠ 0), mul_zero]
      · rw [Real.rpow_sub_one h.ne', div_mul_cancel₀ _ h.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0 huM hp1.le) hu0
  have hup : 0 ≤ u z ^ p := Real.rpow_nonneg hu0 _
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp (hA z.1)).1 hup
  have h2 := mul_le_mul_of_nonneg_left hpow hA0
  linarith

/-- For `1 < p ≤ 1 + 1/d` there is no global solution. -/
theorem not_isGlobalSolution (hd : 1 ≤ d) {a : Rd d → ℝ} (ha : AdmissibleWeight d a)
    {p : ℝ} (hp : 1 < p) (hpd : p ≤ 1 + 1 / (d : ℝ)) {u₀ : Rd d → ℝ}
    (hu₀ : AdmissibleDatum d u₀) (u : Rd d × ℝ → ℝ) : ¬ IsGlobalSolution d a p u₀ u := by
  intro hu
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨hasm, haper, hamean, hane⟩ := ha
  obtain ⟨-, -, hu₀0, x₀, hx₀⟩ := hu₀
  obtain ⟨A, -, hA⟩ := exists_bound_of_periodic (hasm 0).continuous haper
  have hupos := hu.pos hp hA (lt_of_le_of_ne (hu₀0 x₀) hx₀.symm)
  obtain ⟨hC2, -, -, -, -, heq⟩ := hu
  have hU := isOpen_positiveTimes (d := n + 1)
  obtain ⟨φ, ψ, c, B, hc, hB, hφ, hψ, hφB, hψB, hgφ, hgψ, hlap, hPφ, hPψ⟩ :=
    exists_correctors p hasm haper hamean hane
  -- choose the shift
  obtain ⟨δ₁, hδ₁, hineq⟩ := exists_heatOp_corrector_ge hp hc hB
  obtain ⟨δ₂, hδ₂, hbounds⟩ := exists_corrector_bounds (d := n + 1) hp hB
  obtain ⟨k, hk, hkδ⟩ := exists_boundedVar_le hp (lt_min hδ₁ hδ₂)
  let W : Rd (n + 1) × ℝ → ℝ := fun y => powerVar p (u y) + (B + k - φ y)
  let V : Rd (n + 1) × ℝ → ℝ := fun y => boundedVar p (W y)
  have hkW : ∀ z ∈ positiveTimes (n + 1), k ≤ W z := by
    intro z hz
    have h1 := powerVar_pos hp (hupos z hz)
    have h2 := (abs_le.mp (hφB z)).2
    simp only [W]
    linarith
  have hVpos : ∀ z ∈ positiveTimes (n + 1), 0 < V z := fun z hz =>
    boundedVar_pos hp (hk.trans_le (hkW z hz))
  have hVδ : ∀ z ∈ positiveTimes (n + 1), V z ≤ min δ₁ δ₂ := fun z hz =>
    hkδ ▸ boundedVar_le hp hk (hkW z hz)
  -- regularity
  have hWc : ContDiffOn ℝ 2 W (positiveTimes (n + 1)) :=
    ((hC2.rpow_const_of_ne fun z hz => (hupos z hz).ne').div_const _).add
      (contDiffOn_const.sub hφ.contDiffOn)
  have hVc : ContDiffOn ℝ 2 V (positiveTimes (n + 1)) :=
    (contDiffOn_const.mul hWc).rpow_const_of_ne fun z hz =>
      (mul_pos (sub_pos.mpr hp) (hk.trans_le (hkW z hz))).ne'
  have hVr : ∀ r : ℝ, ContDiffOn ℝ 2 (fun z => V z ^ r) (positiveTimes (n + 1)) :=
    fun r => hVc.rpow_const_of_ne fun z hz => (hVpos z hz).ne'
  have hYc : ContDiffOn ℝ 2 (corrected p φ ψ V) (positiveTimes (n + 1)) :=
    ((hVc.add (hφ.contDiffOn.mul (contDiffOn_const.mul (hVr p)))).add (hVr _).neg).add
      (hψ.contDiffOn.mul (hVr _))
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine no_positive_solution hd hp hpd hB (by positivity : 0 < p * c / 2) hφ hgφ hVc hYc
    (fun z hz => ⟨hVpos z hz, hbounds φ ψ V z (hVpos z hz)
      ((hVδ z hz).trans (min_le_right _ _)) (hφB z) (hψB z)⟩) fun z hz => ?_
  have hnhds := hU.mem_nhds hz
  have hheat : heatOp u z = a z.1 * u z ^ p := by
    unfold heatOp
    rw [heq z hz]
    ring
  rw [hlap]
  refine hineq (n + 1) φ ψ V z (a z.1) hφ.contDiffAt hψ.contDiffAt (hVc.contDiffAt hnhds)
    (hVpos z hz) ((hVδ z hz).trans (min_le_left _ _)) (hφB z) (hψB z) (hgφ z) (hgψ z)
    (hPφ z) (hPψ z) ?_
  exact heatOp_boundedVar_ge hp (hC2.contDiffAt hnhds) (hupos z hz) hφ.contDiffAt
    ((abs_le.mp (hφB z)).2.trans (le_add_of_nonneg_right hk.le)) hheat (hPφ z)

end OpenProblems.QEDM094

/-!
# Partial derivatives and differentiability

A function whose partial derivatives along a basis exist and are continuous on an
open set is differentiable there.  This is applied to functions on `ℝ^d` and on
`ℝ^d × ℝ`.
-/

open Set Filter Topology

namespace OpenProblems.QEDM094

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A derivative along a line, moved to another point of the line. -/
theorem hasDerivAt_line {f : V → ℝ} {b x : V} {s f' : ℝ}
    (h : HasDerivAt (fun r : ℝ => f (x + s • b + r • b)) f' 0) :
    HasDerivAt (fun r : ℝ => f (x + r • b)) f' s := by
  have h1 : HasDerivAt (fun r : ℝ => f (x + s • b + r • b)) f' (s - s) := by
    rwa [sub_self]
  refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
  simp only
  rw [add_assoc, ← add_smul, add_sub_cancel]

/-- Continuous partial derivatives along a basis give differentiability. -/
theorem hasFDerivAt_of_partials {ι : Type*} [Fintype ι] {b : ι → V}
    {c : ι → V →L[ℝ] ℝ} (hspan : ∀ v, ∑ i, c i v • b i = v) {U : Set V}
    (hU : IsOpen U) {f : V → ℝ} {g : ι → V → ℝ}
    (hder : ∀ i, ∀ x ∈ U, HasDerivAt (fun s : ℝ => f (x + s • b i)) (g i x) 0)
    (hcont : ∀ i, ContinuousOn (g i) U) {x : V} (hx : x ∈ U) :
    HasFDerivAt f (∑ i, g i x • c i) x := by
  classical
  have hstep : ∀ s : Finset ι, (fun v : V => f (x + ∑ i ∈ s, c i v • b i) - f x
      - ∑ i ∈ s, g i x * c i v) =o[𝓝 0] fun v : V => v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hnew : (fun v : V => f (x + ∑ i ∈ s, c i v • b i + c j v • b j)
          - f (x + ∑ i ∈ s, c i v • b i) - g j x * c j v) =o[𝓝 0] fun v : V => v := by
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        have hε' : 0 < ε / (‖c j‖ + 1) := by positivity
        have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ dist (g j y) (g j x) < ε / (‖c j‖ + 1) :=
          (hU.eventually_mem hx).and
            (Metric.tendsto_nhds.mp ((hcont j).continuousAt (hU.mem_nhds hx)) _ hε')
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
        have hlim : Tendsto (fun v : V => ‖∑ i ∈ s, c i v • b i‖ + |c j v| * ‖b j‖)
            (𝓝 0) (𝓝 0) := by
          have hc : Continuous fun v : V => ‖∑ i ∈ s, c i v • b i‖ + |c j v| * ‖b j‖ := by
            fun_prop
          simpa using hc.tendsto 0
        filter_upwards [hlim.eventually_lt_const hδ] with v hv
        have hpt : ∀ σ ∈ uIcc 0 (c j v),
            dist (x + ∑ i ∈ s, c i v • b i + σ • b j) x < δ := by
          intro σ hσ
          have hσ' : |σ| ≤ |c j v| := by
            have h := abs_sub_left_of_mem_uIcc hσ
            simpa using h
          rw [dist_eq_norm, add_assoc, add_sub_cancel_left]
          refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hv)
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hσ' (norm_nonneg _))
        have hmv := (convex_uIcc (0 : ℝ) (c j v)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun σ : ℝ => f (x + ∑ i ∈ s, c i v • b i + σ • b j) - g j x * σ)
          (f' := fun σ => g j (x + ∑ i ∈ s, c i v • b i + σ • b j) - g j x)
          (C := ε / (‖c j‖ + 1))
          (fun σ hσ => by
            have h1 := hasDerivAt_line (hder j _ (hball (hpt σ hσ)).1)
            have h2 := (hasDerivAt_id σ).const_mul (g j x)
            rw [mul_one] at h2
            exact (h1.sub h2).hasDerivWithinAt)
          (fun σ hσ => (hball (hpt σ hσ)).2.le) left_mem_uIcc right_mem_uIcc
        simp only [zero_smul, add_zero, mul_zero, sub_zero] at hmv
        have hle : ε / (‖c j‖ + 1) * ‖c j v‖ ≤ ε * ‖v‖ := by
          have h1 : ‖c j v‖ ≤ (‖c j‖ + 1) * ‖v‖ :=
            ((c j).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (norm_nonneg _))
          have h2 := mul_le_mul_of_nonneg_left h1 hε'.le
          refine h2.trans (le_of_eq ?_)
          have h3 : ‖c j‖ + 1 ≠ 0 := by positivity
          field_simp
        refine le_trans (le_of_eq ?_) (hmv.trans hle)
        congr 1
        ring
      refine (ih.add hnew).congr_left fun v => ?_
      rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (c j v • b j), ← add_assoc]
      ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine (hstep Finset.univ).congr_left fun v => ?_
  rw [hspan]
  simp

end General

variable {d : ℕ}

/-- Differentiability on `ℝ^d` from continuous partial derivatives. -/
theorem hasFDerivAt_space {f : Rd d → ℝ} {g : Fin d → Rd d → ℝ}
    (hder : ∀ i x, HasDerivAt (fun s : ℝ => f (x + s • Pi.single i (1 : ℝ))) (g i x) 0)
    (hcont : ∀ i, Continuous (g i)) (x : Rd d) :
    HasFDerivAt f (∑ i, g i x •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
  refine hasFDerivAt_of_partials (U := univ) (b := fun i => Pi.single i (1 : ℝ))
    (fun v => ?_) isOpen_univ (fun i y _ => hder i y) (fun i => (hcont i).continuousOn)
    (mem_univ x)
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- The time direction. -/
def timeDir (d : ℕ) : Rd d × ℝ := (0, 1)

/-- The derivative in space-time from continuous partial derivatives. -/
noncomputable def totalDeriv (g : Fin d → Rd d × ℝ → ℝ) (w : Rd d × ℝ → ℝ)
    (z : Rd d × ℝ) : Rd d × ℝ →L[ℝ] ℝ :=
  w z • ContinuousLinearMap.snd ℝ (Rd d) ℝ + ∑ i, g i z •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (Rd d) ℝ)

/-- The space-time derivative along the coordinate directions. -/
theorem totalDeriv_apply (g : Fin d → Rd d × ℝ → ℝ) (w : Rd d × ℝ → ℝ)
    (z : Rd d × ℝ) : totalDeriv g w z (timeDir d) = w z ∧
      ∀ i, totalDeriv g w z (spaceDir i) = g i z := by
  constructor
  · simp [totalDeriv, timeDir]
  · intro i
    simp [totalDeriv, spaceDir, Pi.single_apply]

/-- Differentiability on positive times from continuous partial derivatives. -/
theorem hasFDerivAt_spaceTime {f w : Rd d × ℝ → ℝ} {g : Fin d → Rd d × ℝ → ℝ}
    (hspace : ∀ i, ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => f (z + s • spaceDir i)) (g i z) 0)
    (htime : ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => f (z + s • timeDir d)) (w z) 0)
    (hg : ∀ i, ContinuousOn (g i) (positiveTimes d))
    (hw : ContinuousOn w (positiveTimes d)) {z : Rd d × ℝ} (hz : z ∈ positiveTimes d) :
    HasFDerivAt f (totalDeriv g w z) z := by
  have h := hasFDerivAt_of_partials (ι := Option (Fin d)) (U := positiveTimes d)
    (b := fun o => o.elim (timeDir d) spaceDir)
    (c := fun o => o.elim (ContinuousLinearMap.snd ℝ (Rd d) ℝ) fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Rd d) ℝ))
    (g := fun o => o.elim w g) (f := f) (fun v => ?_) isOpen_positiveTimes
    (fun o => ?_) (fun o => ?_) hz
  · rw [Fintype.sum_option] at h
    exact h
  · rw [Fintype.sum_option]
    ext j
    · simp [timeDir, spaceDir, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [timeDir, spaceDir, Prod.snd_sum]
  · cases o with
    | none => exact htime
    | some i => exact hspace i
  · cases o with
    | none => exact hw
    | some i => exact hg i

/-- The space-time derivative is as smooth as the partial derivatives. -/
theorem contDiffOn_totalDeriv {w : Rd d × ℝ → ℝ} {g : Fin d → Rd d × ℝ → ℝ}
    {m : WithTop ℕ∞} (hg : ∀ i, ContDiffOn ℝ m (g i) (positiveTimes d))
    (hw : ContDiffOn ℝ m w (positiveTimes d)) :
    ContDiffOn ℝ m (totalDeriv g w) (positiveTimes d) :=
  (hw.smul contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hg i).smul contDiffOn_const)

/-- A function with continuous derivative given by `totalDeriv` is `C¹`. -/
theorem contDiffOn_one_of_partials {f w : Rd d × ℝ → ℝ} {g : Fin d → Rd d × ℝ → ℝ}
    {m : ℕ} (hf : ∀ z ∈ positiveTimes d, HasFDerivAt f (totalDeriv g w z) z)
    (hg : ∀ i, ContDiffOn ℝ m (g i) (positiveTimes d))
    (hw : ContDiffOn ℝ m w (positiveTimes d)) :
    ContDiffOn ℝ (m + 1) f (positiveTimes d) := by
  rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_positiveTimes]
  refine ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt,
    fun h => by simp at h, ?_⟩
  exact (contDiffOn_totalDeriv hg hw).congr fun z hz => (hf z hz).fderiv

/-- A function is `C²` on positive times if its first partial derivatives have
continuous partial derivatives.  This also computes its time derivative and its
Laplacian. -/
theorem contDiffOn_two_of_partials {u w w' : Rd d × ℝ → ℝ}
    {v v' : Fin d → Rd d × ℝ → ℝ} {v₂ : Fin d → Fin d → Rd d × ℝ → ℝ}
    (hu : ∀ z ∈ positiveTimes d, HasFDerivAt u (totalDeriv v w z) z)
    (hv : ∀ i, ∀ z ∈ positiveTimes d, HasFDerivAt (v i) (totalDeriv (v₂ i) (v' i) z) z)
    (hw : ∀ z ∈ positiveTimes d, HasFDerivAt w (totalDeriv v' w' z) z)
    (hv₂ : ∀ i j, ContinuousOn (v₂ i j) (positiveTimes d))
    (hv' : ∀ i, ContinuousOn (v' i) (positiveTimes d))
    (hw' : ContinuousOn w' (positiveTimes d)) :
    ContDiffOn ℝ 2 u (positiveTimes d) ∧
      ∀ z ∈ positiveTimes d, dt u z = w z ∧ lap u z = ∑ i, v₂ i i z := by
  have hv1 : ∀ i, ContDiffOn ℝ ((0 : ℕ) + 1) (v i) (positiveTimes d) := fun i =>
    contDiffOn_one_of_partials (hv i) (fun j => contDiffOn_zero.mpr (hv₂ i j))
      (contDiffOn_zero.mpr (hv' i))
  have hw1 : ContDiffOn ℝ ((0 : ℕ) + 1) w (positiveTimes d) :=
    contDiffOn_one_of_partials hw (fun j => contDiffOn_zero.mpr (hv' j))
      (contDiffOn_zero.mpr hw')
  have h2 : ContDiffOn ℝ ((1 : ℕ) + 1) u (positiveTimes d) :=
    contDiffOn_one_of_partials hu (fun i => by simpa using hv1 i) (by simpa using hw1)
  refine ⟨by simpa [one_add_one_eq_two] using h2, fun z hz => ⟨?_, ?_⟩⟩
  · unfold dt
    rw [(hu z hz).fderiv]
    exact (totalDeriv_apply v w z).1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hev : (fun y => fderiv ℝ u y (spaceDir i)) =ᶠ[𝓝 z] v i := by
      filter_upwards [isOpen_positiveTimes.mem_nhds hz] with y hy
      rw [(hu y hy).fderiv]
      exact (totalDeriv_apply v w y).2 i
    have h3 : fderiv ℝ (fun y => fderiv ℝ u y (spaceDir i)) z (spaceDir i) = v₂ i i z := by
      rw [hev.fderiv_eq, (hv i z hz).fderiv]
      exact (totalDeriv_apply (v₂ i) (v' i) z).2 i
    exact h3

end OpenProblems.QEDM094

/-!
# The Gaussian kernel

The function `γ(y) = c exp(-|y|²/4)` with integral one, its first and second
derivatives, and averages of bounded functions against them.  Derivatives of an
average are averages against the derivative of the kernel.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- The sum of the squares of the coordinates. -/
def sqSum (y : Rd d) : ℝ := ∑ j, y j ^ 2

/-- The sum of squares is nonnegative. -/
theorem sqSum_nonneg (y : Rd d) : 0 ≤ sqSum y := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The sum of squares is continuous. -/
theorem continuous_sqSum : Continuous (sqSum (d := d)) := by
  unfold sqSum
  fun_prop

/-- The square of a coordinate is at most the sum of squares. -/
theorem sq_le_sqSum (y : Rd d) (i : Fin d) : y i ^ 2 ≤ sqSum y :=
  Finset.single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- A coordinate along a coordinate line. -/
theorem line_apply (y : Rd d) (i j : Fin d) (s : ℝ) :
    (y + s • (Pi.single i (1 : ℝ) : Rd d)) j = y j + s * if j = i then 1 else 0 := by
  simp [Pi.single_apply]

/-- The sum of squares along a coordinate line. -/
theorem sqSum_line (y : Rd d) (i : Fin d) (s : ℝ) :
    sqSum (y + s • (Pi.single i (1 : ℝ) : Rd d)) = sqSum y + 2 * s * y i + s ^ 2 := by
  unfold sqSum
  have h : ∀ j, (y + s • (Pi.single i (1 : ℝ) : Rd d)) j ^ 2
      = y j ^ 2 + if j = i then 2 * s * y j + s ^ 2 else 0 := by
    intro j
    rw [line_apply]
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  ring

/-- Gaussian functions are integrable. -/
theorem integrable_exp_sqSum {b : ℝ} (hb : 0 < b) :
    Integrable fun y : Rd d => Real.exp (-b * sqSum y) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => (volume : Measure ℝ))
    (f := fun _ (s : ℝ) => Real.exp (-b * s ^ 2)) fun _ => integrable_exp_neg_mul_sq hb
  rw [← volume_pi] at h
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [← Real.exp_sum, ← Finset.mul_sum]
  rfl

/-- A continuous function with Gaussian decay. -/
structure GaussianBound (m : Rd d → ℝ) : Prop where
  /-- The function is continuous. -/
  cont : Continuous m
  /-- The function has Gaussian decay. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |m y| ≤ C * Real.exp (-(1 / 8) * sqSum y)

/-- A function with Gaussian decay is integrable. -/
theorem GaussianBound.integrable {m : Rd d → ℝ} (hm : GaussianBound m) : Integrable m := by
  obtain ⟨C, -, hC⟩ := hm.bound
  exact ((integrable_exp_sqSum (by norm_num)).const_mul C).mono'
    hm.cont.aestronglyMeasurable (Eventually.of_forall hC)

/-- A function with Gaussian decay, moved along a coordinate line. -/
theorem GaussianBound.exists_shift_bound {m : Rd d → ℝ} (hm : GaussianBound m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : Rd d) (i : Fin d) (s : ℝ), |s| ≤ 1 →
      |m (y + s • Pi.single i (1 : ℝ))| ≤ C * Real.exp (-(1 / 16) * sqSum y) := by
  obtain ⟨C, hC0, hC⟩ := hm.bound
  refine ⟨C * Real.exp (1 / 4), by positivity, fun y i s hs => (hC _).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
  rw [sqSum_line]
  have h1 := sq_le_sqSum y i
  have h2 := (abs_le.mp hs).1
  have h3 := (abs_le.mp hs).2
  nlinarith [sq_nonneg (y i + 2 * s)]

/-- A function with Gaussian decay has finite moments of order at most one. -/
theorem GaussianBound.integrable_moment {m : Rd d → ℝ} (hm : GaussianBound m) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : Integrable fun y => ‖y‖ ^ θ * |m y| := by
  obtain ⟨C, hC0, hC⟩ := hm.bound
  have hcont : Continuous fun y : Rd d => ‖y‖ ^ θ * |m y| :=
    (continuous_norm.rpow_const fun _ => Or.inr hθ).mul hm.cont.abs
  refine ((integrable_exp_sqSum (b := 1 / 16) (by norm_num)).const_mul (18 * C)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hs := sqSum_nonneg y
  have hnorm : ‖y‖ ≤ 1 + sqSum y := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h1 := sq_le_sqSum y j
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (y j), sq_nonneg (|y j| - 1), abs_nonneg (y j)]
  have hpow : ‖y‖ ^ θ ≤ 1 + ‖y‖ := by
    have h1 : ‖y‖ ^ θ ≤ (1 + ‖y‖) ^ θ :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith [norm_nonneg y]) hθ
    refine h1.trans ?_
    have h2 := Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg y) : 1 ≤ 1 + ‖y‖) hθ1
    rwa [Real.rpow_one] at h2
  have hexp : 2 + sqSum y ≤ 18 * Real.exp (1 / 16 * sqSum y) := by
    have h1 := Real.add_one_le_exp (1 / 16 * sqSum y)
    linarith
  have h0 : 0 ≤ ‖y‖ ^ θ * |m y| := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  calc ‖y‖ ^ θ * |m y|
      ≤ 18 * Real.exp (1 / 16 * sqSum y) * (C * Real.exp (-(1 / 8) * sqSum y)) :=
        mul_le_mul (by linarith) (hC y) (abs_nonneg _) (by positivity)
    _ = 18 * C * (Real.exp (1 / 16 * sqSum y) * Real.exp (-(1 / 8) * sqSum y)) := by ring
    _ = 18 * C * Real.exp (-(1 / 16) * sqSum y) := by
        rw [← Real.exp_add]
        congr 2
        ring

/-- The function `m'` is the derivative of `m` in the `i`-th direction. -/
def IsPartial (i : Fin d) (m m' : Rd d → ℝ) : Prop :=
  ∀ y, HasDerivAt (fun s : ℝ => m (y + s • Pi.single i (1 : ℝ))) (m' y) 0

/-- The derivative of an average is an average against the derivative of the
kernel. -/
theorem hasDerivAt_average {m m' : Rd d → ℝ} (hm : GaussianBound m)
    (hm' : GaussianBound m') {i : Fin d} (hd : IsPartial i m m') {h : Rd d → ℝ}
    (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) {ρ : ℝ} (hρ : 0 < ρ) (x : Rd d) :
    HasDerivAt (fun s : ℝ => ∫ y, m y * h (x + s • Pi.single i (1 : ℝ) + ρ • y))
      (-ρ⁻¹ * ∫ y, m' y * h (x + ρ • y)) 0 := by
  obtain ⟨C, hC0, hC⟩ := hm'.exists_shift_bound
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set e : Rd d := Pi.single i (1 : ℝ) with he
  -- move the increment to the kernel
  have hshift : ∀ s : ℝ, ∫ y, m y * h (x + s • e + ρ • y)
      = ∫ y, m (y + (-(s / ρ)) • e) * h (x + ρ • y) := by
    intro s
    rw [← integral_add_right_eq_self (fun y => m y * h (x + s • e + ρ • y))
      ((-(s / ρ)) • e)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    congr 2
    rw [smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ hρ.ne', neg_smul]
    abel
  have hhc : Continuous fun y : Rd d => h (x + ρ • y) := hh.comp (by fun_prop)
  have hmc : ∀ s : ℝ, Continuous fun y : Rd d => m (y + (-(s / ρ)) • e) * h (x + ρ • y) :=
    fun s => (hm.cont.comp (by fun_prop)).mul hhc
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball (0 : ℝ) ρ) (x₀ := 0)
    (F := fun s y => m (y + (-(s / ρ)) • e) * h (x + ρ • y))
    (F' := fun s y => -ρ⁻¹ * m' (y + (-(s / ρ)) • e) * h (x + ρ • y))
    (bound := fun y => ρ⁻¹ * M * (C * Real.exp (-(1 / 16) * sqSum y)))
    (Metric.ball_mem_nhds 0 hρ)
    (Eventually.of_forall fun s => (hmc s).aestronglyMeasurable) ?_ ?_ ?_ ?_ ?_).2
  · simp_rw [hshift]
    refine hder.congr_deriv ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [zero_div, neg_zero, zero_smul, add_zero]
    ring
  · refine (hm.integrable.abs.mul_const M).mono' (hmc 0).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    simp only [zero_div, neg_zero, zero_smul, add_zero]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · exact ((continuous_const.mul (hm'.cont.comp (by fun_prop))).mul
      hhc).aestronglyMeasurable
  · refine Eventually.of_forall fun y s hs => ?_
    have hs1 : |-(s / ρ)| ≤ 1 := by
      rw [abs_neg, abs_div, abs_of_pos hρ, div_le_one hρ]
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      exact hs.le
    have h1 := hC y i _ hs1
    rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hρ)]
    have h2 := mul_le_mul h1 (hM (x + ρ • y)) (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hρ).le
    linarith
  · exact ((integrable_exp_sqSum (by norm_num)).const_mul C).const_mul _
  · refine Eventually.of_forall fun y s _ => ?_
    have h1 : HasDerivAt (fun r : ℝ => m (y + r • e)) (m' (y + (-(s / ρ)) • e))
        (-(s / ρ)) := hasDerivAt_line (hd _)
    have h2 : HasDerivAt (fun s : ℝ => -(s / ρ)) (-(1 / ρ)) s :=
      ((hasDerivAt_id s).div_const ρ).neg
    have h3 := (h1.comp s h2).mul_const (h (x + ρ • y))
    refine h3.congr_deriv ?_
    rw [one_div]
    ring

/-- The derivative of a kernel has integral zero. -/
theorem integral_eq_zero_of_isPartial {m m' : Rd d → ℝ} (hm : GaussianBound m)
    (hm' : GaussianBound m') {i : Fin d} (hd : IsPartial i m m') : ∫ y, m' y = 0 := by
  have h := hasDerivAt_average hm hm' hd (h := fun _ => 1) continuous_const (M := 1)
    (fun _ => by simp) one_pos 0
  simp only [mul_one] at h
  have h1 := h.unique (hasDerivAt_const (0 : ℝ) (∫ y, m y))
  simpa using h1

/-- The Gaussian kernel. -/
noncomputable def gauss (y : Rd d) : ℝ :=
  (∫ x : Rd d, Real.exp (-(1 / 4) * sqSum x))⁻¹ * Real.exp (-(1 / 4) * sqSum y)

/-- The first derivatives of the Gaussian kernel. -/
noncomputable def gauss₁ (i : Fin d) (y : Rd d) : ℝ := -(y i / 2) * gauss y

/-- The second derivatives of the Gaussian kernel. -/
noncomputable def gauss₂ (i j : Fin d) (y : Rd d) : ℝ :=
  (y i * y j / 4 - if i = j then 1 / 2 else 0) * gauss y

/-- The normalizing constant is positive. -/
theorem gauss_const_pos : 0 < (∫ x : Rd d, Real.exp (-(1 / 4) * sqSum x))⁻¹ :=
  inv_pos.mpr (integral_exp_pos (integrable_exp_sqSum (by norm_num)))

/-- The Gaussian kernel is positive. -/
theorem gauss_pos (y : Rd d) : 0 < gauss y := mul_pos gauss_const_pos (Real.exp_pos _)

/-- The Gaussian kernel is continuous. -/
theorem continuous_gauss : Continuous (gauss (d := d)) :=
  continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_sqSum))

/-- The Gaussian kernel has integral one. -/
theorem integral_gauss : ∫ y : Rd d, gauss y = 1 := by
  unfold gauss
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (inv_pos.mp gauss_const_pos).ne'

/-- A polynomial factor of degree two keeps the Gaussian decay. -/
theorem gaussianBound_mul {P : Rd d → ℝ} (hP : Continuous P)
    (hb : ∀ y, |P y| ≤ 1 + sqSum y) : GaussianBound fun y => P y * gauss y := by
  refine ⟨hP.mul continuous_gauss,
    8 * (∫ x : Rd d, Real.exp (-(1 / 4) * sqSum x))⁻¹,
    mul_nonneg (by norm_num) gauss_const_pos.le, fun y => ?_⟩
  have hexp : 1 + sqSum y ≤ 8 * Real.exp (1 / 8 * sqSum y) := by
    have h1 := Real.add_one_le_exp (1 / 8 * sqSum y)
    have h2 := sqSum_nonneg y
    linarith
  rw [abs_mul, abs_of_pos (gauss_pos y)]
  refine (mul_le_mul_of_nonneg_right ((hb y).trans hexp) (gauss_pos y).le).trans
    (le_of_eq ?_)
  unfold gauss
  have h3 : Real.exp (1 / 8 * sqSum y) * Real.exp (-(1 / 4) * sqSum y)
      = Real.exp (-(1 / 8) * sqSum y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h3]
  ring

/-- Gaussian decay of the kernel. -/
theorem gaussianBound_gauss : GaussianBound (gauss (d := d)) := by
  have h := gaussianBound_mul (d := d) (P := fun _ => 1) continuous_const fun y => by
    rw [abs_one]
    exact le_add_of_nonneg_right (sqSum_nonneg y)
  simpa using h

/-- Gaussian decay of the first derivatives. -/
theorem gaussianBound_gauss₁ (i : Fin d) : GaussianBound (gauss₁ i) :=
  gaussianBound_mul (by fun_prop) fun y => by
    have h := sq_le_sqSum y i
    rw [abs_neg, abs_div, abs_two]
    nlinarith [sq_abs (y i), sq_nonneg (|y i| - 1), abs_nonneg (y i)]

/-- Gaussian decay of the second derivatives. -/
theorem gaussianBound_gauss₂ (i j : Fin d) : GaussianBound (gauss₂ i j) :=
  gaussianBound_mul (by fun_prop) fun y => by
    have h1 := sq_le_sqSum y i
    have h2 := sq_le_sqSum y j
    have h3 : |y i * y j / 4| ≤ sqSum y := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (y i + y j), sq_nonneg (y i - y j)]
    have h4 : |if i = j then (1 / 2 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num [abs_le]
    have h5 := abs_sub (y i * y j / 4) (if i = j then (1 / 2 : ℝ) else 0)
    linarith

/-- The derivative of the Gaussian kernel. -/
theorem isPartial_gauss (i : Fin d) : IsPartial i gauss (gauss₁ i) := by
  intro y
  have h1 : HasDerivAt (fun s : ℝ => -(1 / 4) * (sqSum y + 2 * s * y i + s ^ 2))
      (-(y i / 2)) 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (y i)).const_add
      (sqSum y)).add ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
    refine (h2.const_mul (-(1 / 4))).congr_deriv ?_
    simp
    ring
  have h3 := h1.exp.const_mul (∫ x : Rd d, Real.exp (-(1 / 4) * sqSum x))⁻¹
  unfold gauss gauss₁
  simp_rw [sqSum_line]
  refine h3.congr_deriv ?_
  unfold gauss
  simp
  ring

/-- The derivative of the first derivatives. -/
theorem isPartial_gauss₁ (i j : Fin d) : IsPartial j (gauss₁ i) (gauss₂ i j) := by
  intro y
  have h1 := isPartial_gauss j y
  have h2 : HasDerivAt (fun s : ℝ => -((y i + s * if i = j then 1 else 0) / 2))
      (-((if i = j then 1 else 0) / 2)) 0 := by
    have h3 := ((((hasDerivAt_id (0 : ℝ)).mul_const
      (if i = j then (1 : ℝ) else 0)).const_add (y i)).div_const 2).neg
    rw [one_mul] at h3
    exact h3
  unfold gauss₁
  simp_rw [line_apply]
  refine (h2.mul h1).congr_deriv ?_
  unfold gauss₂ gauss₁
  simp only [zero_mul, zero_smul, add_zero]
  split_ifs <;> ring

end OpenProblems.QEDM094

/-!
# Gaussian averages of space-time functions

For a kernel `m` and a function `g` on `ℝ^d × ℝ` the average at time distance `r`
is `∫ m(y) g(x + √r y, t - r) dy`.  The file proves continuity, bounds and
derivatives of these averages, and of time integrals of averages that are
singular but integrable at `r = 0`.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- A function that is continuous on positive times and bounded on every time
interval `[a,T]` with `a > 0`. -/
structure Tame (g : Rd d × ℝ → ℝ) : Prop where
  /-- The function is continuous on positive times. -/
  cont : ContinuousOn g (positiveTimes d)
  /-- The function is bounded on every time interval. -/
  bound : ∀ a T : ℝ, 0 < a → ∃ M : ℝ, 0 ≤ M ∧ ∀ z, a ≤ z.2 → z.2 ≤ T → |g z| ≤ M

/-- A sum of tame functions is tame. -/
theorem Tame.add {g h : Rd d × ℝ → ℝ} (hg : Tame g) (hh : Tame h) :
    Tame fun z => g z + h z := by
  refine ⟨hg.cont.add hh.cont, fun a T ha => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hg.bound a T ha
  obtain ⟨K, hK0, hK⟩ := hh.bound a T ha
  exact ⟨M + K, add_nonneg hM0 hK0, fun z h1 h2 =>
    (abs_add_le _ _).trans (add_le_add (hM z h1 h2) (hK z h1 h2))⟩

/-- A product of tame functions is tame. -/
theorem Tame.mul {g h : Rd d × ℝ → ℝ} (hg : Tame g) (hh : Tame h) :
    Tame fun z => g z * h z := by
  refine ⟨hg.cont.mul hh.cont, fun a T ha => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hg.bound a T ha
  obtain ⟨K, hK0, hK⟩ := hh.bound a T ha
  refine ⟨M * K, mul_nonneg hM0 hK0, fun z h1 h2 => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hM z h1 h2) (hK z h1 h2) (abs_nonneg _) hM0

/-- A finite sum of tame functions is tame. -/
theorem Tame.sum {ι : Type*} (s : Finset ι) {g : ι → Rd d × ℝ → ℝ}
    (hg : ∀ i, Tame (g i)) : Tame fun z => ∑ i ∈ s, g i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuousOn_const, fun a T _ => ⟨0, le_rfl, fun z _ _ => by simp⟩⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j).add ih

/-- A slice of a tame function at a positive time is continuous and bounded. -/
theorem Tame.slice {g : Rd d × ℝ → ℝ} (hg : Tame g) {t : ℝ} (ht : 0 < t) :
    Continuous (fun x => g (x, t)) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |g (x, t)| ≤ M := by
  obtain ⟨M, hM0, hM⟩ := hg.bound t t ht
  exact ⟨hg.cont.comp_continuous (by fun_prop) fun x => ht,
    M, hM0, fun x => hM (x, t) le_rfl le_rfl⟩

/-- The average of `g` against the kernel `m` at time distance `r`. -/
noncomputable def average (m : Rd d → ℝ) (g : Rd d × ℝ → ℝ) (z : Rd d × ℝ) (r : ℝ) : ℝ :=
  ∫ y, m y * g (z.1 + √r • y, z.2 - r)

/-- The integrand of an average is integrable. -/
theorem integrable_average {m : Rd d → ℝ} {g : Rd d × ℝ → ℝ} (hm : GaussianBound m)
    (hg : Tame g) {z : Rd d × ℝ} {r : ℝ} (hr : r < z.2) :
    Integrable fun y => m y * g (z.1 + √r • y, z.2 - r) := by
  obtain ⟨hc, M, -, hM⟩ := hg.slice (sub_pos.mpr hr)
  have hc' : Continuous fun y : Rd d => g (z.1 + √r • y, z.2 - r) :=
    hc.comp (g := fun x => g (x, z.2 - r)) (f := fun y => z.1 + √r • y) (by fun_prop)
  refine (hm.integrable.abs.mul_const M).mono' (hm.cont.mul hc').aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

/-- Averages are bounded by the bound of the function. -/
theorem abs_average_le {m : Rd d → ℝ} {g : Rd d × ℝ → ℝ} (hm : GaussianBound m)
    {M : ℝ} {z : Rd d × ℝ} {r : ℝ} (hM : ∀ x, |g (x, z.2 - r)| ≤ M) :
    |average m g z r| ≤ M * ∫ y, |m y| := by
  have h := norm_integral_le_of_norm_le (hm.integrable.abs.mul_const M)
    (f := fun y => m y * g (z.1 + √r • y, z.2 - r)) (Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
  rw [integral_mul_const, mul_comm] at h
  exact h

/-- Averages are continuous in all variables. -/
theorem continuousAt_average {m : Rd d → ℝ} {g : Rd d × ℝ → ℝ} (hm : GaussianBound m)
    (hg : Tame g) {z : Rd d × ℝ} {r : ℝ} (hr : r < z.2) :
    ContinuousAt (fun q : (Rd d × ℝ) × ℝ => average m g q.1 q.2) (z, r) := by
  have hpos : 0 < z.2 - r := sub_pos.mpr hr
  obtain ⟨M, -, hM⟩ := hg.bound ((z.2 - r) / 2) (z.2 - r + 1) (by positivity)
  have htime : Tendsto (fun q : (Rd d × ℝ) × ℝ => q.1.2 - q.2) (𝓝 (z, r))
      (𝓝 (z.2 - r)) := by
    have hc : Continuous fun q : (Rd d × ℝ) × ℝ => q.1.2 - q.2 := by fun_prop
    exact hc.tendsto (z, r)
  have hnear : ∀ᶠ q : (Rd d × ℝ) × ℝ in 𝓝 (z, r),
      (z.2 - r) / 2 ≤ q.1.2 - q.2 ∧ q.1.2 - q.2 ≤ z.2 - r + 1 :=
    (htime.eventually_const_le (by linarith)).and
      (htime.eventually_le_const (by linarith))
  refine continuousAt_of_dominated (bound := fun y => |m y| * M) ?_ ?_
    (hm.integrable.abs.mul_const M) (Eventually.of_forall fun y => ?_)
  · filter_upwards [hnear] with q hq
    exact (integrable_average hm hg (by linarith [hq.1])).aestronglyMeasurable
  · filter_upwards [hnear] with q hq
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ hq.1 hq.2) (norm_nonneg _)
  · have hpath : Continuous fun q : (Rd d × ℝ) × ℝ =>
        (q.1.1 + √q.2 • y, q.1.2 - q.2) := by fun_prop
    have hgc : ContinuousAt g (z.1 + √r • y, z.2 - r) :=
      hg.cont.continuousAt (isOpen_positiveTimes.mem_nhds hpos)
    exact continuousAt_const.mul
      (ContinuousAt.comp (g := g) (f := fun q : (Rd d × ℝ) × ℝ =>
        (q.1.1 + √q.2 • y, q.1.2 - q.2)) (x := (z, r)) hgc hpath.continuousAt)

/-- The derivative of an average in a space direction. -/
theorem hasDerivAt_average_space {m m' : Rd d → ℝ} {g : Rd d × ℝ → ℝ}
    (hm : GaussianBound m) (hm' : GaussianBound m') {i : Fin d} (hd : IsPartial i m m')
    (hg : Tame g) {z : Rd d × ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r < z.2) :
    HasDerivAt (fun s : ℝ => average m g (z + s • spaceDir i) r)
      (-(√r)⁻¹ * average m' g z r) 0 := by
  obtain ⟨hc, M, -, hM⟩ := hg.slice (sub_pos.mpr hr)
  have h := hasDerivAt_average hm hm' hd hc hM (Real.sqrt_pos.mpr hr0) z.1
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp [average, spaceDir]

/-- The derivative of an average in time. -/
theorem hasDerivAt_average_time {m : Rd d → ℝ} {g g' : Rd d × ℝ → ℝ}
    (hm : GaussianBound m) (hg : Tame g) (hg' : Tame g')
    (hd : ∀ z ∈ positiveTimes d, HasDerivAt (fun s : ℝ => g (z + s • timeDir d)) (g' z) 0)
    {z : Rd d × ℝ} {r : ℝ} (hr : r < z.2) :
    HasDerivAt (fun s : ℝ => average m g (z + s • timeDir d) r) (average m g' z r) 0 := by
  have hpos : 0 < z.2 - r := sub_pos.mpr hr
  obtain ⟨M, -, hM⟩ := hg'.bound ((z.2 - r) / 2) (z.2 - r + (z.2 - r) / 2) (by positivity)
  have hz : ∀ s : ℝ, z + s • timeDir d = (z.1, z.2 + s) := fun s => by
    ext <;> simp [timeDir]
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := Metric.ball (0 : ℝ) ((z.2 - r) / 2)) (x₀ := 0)
    (F := fun s y => m y * g (z.1 + √r • y, z.2 + s - r))
    (F' := fun s y => m y * g' (z.1 + √r • y, z.2 + s - r))
    (bound := fun y => |m y| * M) (Metric.ball_mem_nhds 0 (by positivity)) ?_ ?_ ?_ ?_
    (hm.integrable.abs.mul_const M) ?_).2
  · simp only [add_zero] at hder
    refine hder.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [hz]
    rfl
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hpos)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact (integrable_average (z := (z.1, z.2 + s)) hm hg
      (by simp only; linarith [(abs_lt.mp hs).1])).aestronglyMeasurable
  · simp only [add_zero]
    exact integrable_average hm hg hr
  · simp only [add_zero]
    exact (integrable_average hm hg' hr).aestronglyMeasurable
  · refine Eventually.of_forall fun y s hs => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    obtain ⟨h1, h2⟩ := abs_lt.mp hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hM _ (by simp only; linarith) (by simp only; linarith)) (norm_nonneg _)
  · refine Eventually.of_forall fun y s hs => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hmem : (z.1 + √r • y, z.2 - r) + s • timeDir d ∈ positiveTimes d := by
      change 0 < ((z.1 + √r • y, z.2 - r) + s • timeDir d).2
      simp only [timeDir, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
      linarith [(abs_lt.mp hs).1]
    have hpt : ∀ σ : ℝ, (z.1 + √r • y, z.2 - r) + σ • timeDir d
        = (z.1 + √r • y, z.2 + σ - r) := fun σ => by
      ext
      · simp [timeDir]
      · simp [timeDir]
        ring
    have h := hasDerivAt_line (hd _ hmem)
    simp only [hpt] at h
    exact h.const_mul (m y)

/-- A function that is Hölder continuous in space, uniformly on time intervals. -/
def HolderInSpace (θ : ℝ) (g : Rd d × ℝ → ℝ) : Prop :=
  ∀ a T : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ (x x' : Rd d) (t : ℝ), a ≤ t → t ≤ T →
    |g (x', t) - g (x, t)| ≤ C * ‖x' - x‖ ^ θ

/-- Averages of a Hölder function against a kernel with integral zero are small
for small time distances. -/
theorem abs_average_le_of_holder {m : Rd d → ℝ} {g : Rd d × ℝ → ℝ}
    (hm : GaussianBound m) (hm0 : ∫ y, m y = 0) (hg : Tame g) {θ C : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) {z : Rd d × ℝ} {r : ℝ} (hr : r < z.2)
    (hC : ∀ x x' : Rd d, |g (x', z.2 - r) - g (x, z.2 - r)| ≤ C * ‖x' - x‖ ^ θ) :
    |average m g z r| ≤ C * √r ^ θ * ∫ y, ‖y‖ ^ θ * |m y| := by
  have hsub : average m g z r
      = ∫ y, m y * (g (z.1 + √r • y, z.2 - r) - g (z.1, z.2 - r)) := by
    simp_rw [mul_sub]
    rw [integral_sub (integrable_average hm hg hr) (hm.integrable.mul_const _),
      integral_mul_const, hm0, zero_mul, sub_zero]
    rfl
  rw [hsub, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hm.integrable_moment hθ hθ1).const_mul _)
    (Eventually.of_forall fun y => ?_)
  have h1 := hC z.1 (z.1 + √r • y)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg r),
    Real.mul_rpow (Real.sqrt_nonneg r) (norm_nonneg y)] at h1
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (m y))
  linarith

/-- A family that is continuous for `0 < r < t` and bounded by a multiple of
`r^(σ-1)`. -/
structure SingularFamily (σ : ℝ) (b : Rd d × ℝ → ℝ → ℝ) : Prop where
  /-- The family is continuous in all variables. -/
  cont : ∀ z r, 0 < r → r < z.2 →
    ContinuousAt (fun q : (Rd d × ℝ) × ℝ => b q.1 q.2) (z, r)
  /-- The family is bounded by a power of `r`. -/
  bound : ∀ a T : ℝ, 0 < a → ∃ C : ℝ, 0 ≤ C ∧ ∀ z r, 0 < r → a ≤ z.2 - r → z.2 ≤ T →
    |b z r| ≤ C * r ^ (σ - 1)

/-- A singular family is measurable in `r`. -/
theorem SingularFamily.measurable {σ : ℝ} {b : Rd d × ℝ → ℝ → ℝ}
    (hb : SingularFamily σ b) {z : Rd d × ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < z.2) :
    AEStronglyMeasurable (b z) (volume.restrict (Set.uIoc 0 τ)) := by
  rw [uIoc_of_le hτ0]
  refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioc
  have h := hb.cont z r hr.1 (hr.2.trans_lt hτ)
  exact (ContinuousAt.comp (g := fun q : (Rd d × ℝ) × ℝ => b q.1 q.2)
    (f := fun r : ℝ => (z, r)) h (by fun_prop)).continuousWithinAt

/-- A singular family is integrable in `r`. -/
theorem SingularFamily.intervalIntegrable {σ : ℝ} {b : Rd d × ℝ → ℝ → ℝ}
    (hb : SingularFamily σ b) (hσ : 0 < σ) {z : Rd d × ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ < z.2) : IntervalIntegrable (b z) volume 0 τ := by
  obtain ⟨C, -, hC⟩ := hb.bound (z.2 - τ) z.2 (sub_pos.mpr hτ)
  have hint : IntervalIntegrable (fun r : ℝ => C * r ^ (σ - 1)) volume 0 τ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
  refine hint.mono_fun' (hb.measurable hτ0 hτ) ?_
  rw [uIoc_of_le hτ0]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hC z r hr.1 (by linarith [hr.2]) le_rfl

/-- The time integral of a singular family is continuous. -/
theorem SingularFamily.continuousAt_integral {σ : ℝ} {b : Rd d × ℝ → ℝ → ℝ}
    (hb : SingularFamily σ b) (hσ : 0 < σ) {z : Rd d × ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : τ < z.2) : ContinuousAt (fun y => ∫ r in (0 : ℝ)..τ, b y r) z := by
  have hpos : 0 < z.2 - τ := sub_pos.mpr hτ
  obtain ⟨C, -, hC⟩ := hb.bound ((z.2 - τ) / 2) (z.2 + 1) (by positivity)
  have htime : Tendsto (fun y : Rd d × ℝ => y.2) (𝓝 z) (𝓝 z.2) :=
    continuous_snd.tendsto z
  have hnear : ∀ᶠ y : Rd d × ℝ in 𝓝 z, (z.2 - τ) / 2 + τ ≤ y.2 ∧ y.2 ≤ z.2 + 1 :=
    (htime.eventually_const_le (by linarith)).and
      (htime.eventually_le_const (by linarith))
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun r => C * r ^ (σ - 1)) ?_ ?_
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C) ?_
  · filter_upwards [hnear] with y hy
    exact hb.measurable hτ0 (by linarith [hy.1])
  · filter_upwards [hnear] with y hy
    refine Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hτ0] at hr
    exact hC y r hr.1 (by linarith [hr.2, hy.1]) hy.2
  · refine Eventually.of_forall fun r hr => ?_
    rw [uIoc_of_le hτ0] at hr
    exact ContinuousAt.comp (g := fun q : (Rd d × ℝ) × ℝ => b q.1 q.2)
      (f := fun y : Rd d × ℝ => (y, r)) (hb.cont z r hr.1 (hr.2.trans_lt hτ))
      (by fun_prop)

/-- The time integral of a singular family is bounded on time intervals. -/
theorem SingularFamily.exists_integral_bound {σ : ℝ} {b : Rd d × ℝ → ℝ → ℝ}
    (hb : SingularFamily σ b) (hσ : 0 < σ) {τ a T : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Rd d × ℝ, a ≤ z.2 → z.2 ≤ T →
      |∫ r in (0 : ℝ)..τ, b z r| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := hb.bound (a - τ) T (sub_pos.mpr hτ)
  have hint : IntervalIntegrable (fun r : ℝ => C * r ^ (σ - 1)) volume 0 τ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
  refine ⟨∫ r in (0 : ℝ)..τ, C * r ^ (σ - 1),
    intervalIntegral.integral_nonneg hτ0 fun r hr =>
      mul_nonneg hC0 (Real.rpow_nonneg hr.1 _), fun z h1 h2 => ?_⟩
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le hτ0
    (Eventually.of_forall fun r hr => hC z r hr.1 (by linarith [hr.2]) h2) hint

/-- The time integral of a singular family can be differentiated under the
integral sign. -/
theorem SingularFamily.hasDerivAt_integral {σ σ' : ℝ} {b b' : Rd d × ℝ → ℝ → ℝ}
    (hb : SingularFamily σ b) (hσ : 0 < σ) (hb' : SingularFamily σ' b') (hσ' : 0 < σ')
    {e : Rd d × ℝ} (hd : ∀ z r, 0 < r → r < z.2 →
      HasDerivAt (fun s : ℝ => b (z + s • e) r) (b' z r) 0)
    {z : Rd d × ℝ} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < z.2) :
    HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..τ, b (z + s • e) r)
      (∫ r in (0 : ℝ)..τ, b' z r) 0 := by
  have hpos : 0 < z.2 - τ := sub_pos.mpr hτ
  obtain ⟨C, -, hC⟩ := hb'.bound ((z.2 - τ) / 2) (z.2 + 1) (by positivity)
  have htime : Tendsto (fun s : ℝ => (z + s • e).2) (𝓝 0) (𝓝 z.2) := by
    have hc : Continuous fun s : ℝ => (z + s • e).2 := by fun_prop
    simpa using hc.tendsto 0
  have hnear : {s : ℝ | (z.2 - τ) / 2 + τ ≤ (z + s • e).2 ∧ (z + s • e).2 ≤ z.2 + 1}
      ∈ 𝓝 (0 : ℝ) :=
    (htime.eventually_const_le (by linarith)).and
      (htime.eventually_le_const (by linarith))
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := τ) (x₀ := (0 : ℝ))
    (F := fun s r => b (z + s • e) r) (F' := fun s r => b' (z + s • e) r)
    (bound := fun r => C * r ^ (σ' - 1)) hnear ?_ ?_ ?_ ?_
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C) ?_).2
  · simpa using h
  · filter_upwards [hnear] with s hs
    exact hb.measurable hτ0 (by linarith [hs.1])
  · simpa using hb.intervalIntegrable hσ hτ0 hτ
  · simpa using hb'.measurable hτ0 hτ
  · refine Eventually.of_forall fun r hr s hs => ?_
    rw [uIoc_of_le hτ0] at hr
    exact hC _ r hr.1 (by linarith [hr.2, hs.1]) hs.2
  · refine Eventually.of_forall fun r hr s hs => ?_
    rw [uIoc_of_le hτ0] at hr
    exact hasDerivAt_line (f := fun y => b y r)
      (hd (z + s • e) r hr.1 (by linarith [hr.2, hs.1]))

end OpenProblems.QEDM094

/-!
# Representation formulas for mild solutions

A mild solution `u` of `∂ₜu = Δu + f` satisfies, for every `0 < τ < t`,
`u(t) = S_τ u(t-τ) + ∫₀^τ S_r f(t-r) dr`.  With `τ` fixed, space derivatives fall
on the kernel and time derivatives fall on `u` and `f`.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- The factor produced by `k` space derivatives of an average. -/
noncomputable def weightFactor (k : ℕ) (r : ℝ) : ℝ := (-(√r)⁻¹) ^ k

/-- The size of the factor. -/
theorem abs_weightFactor (k : ℕ) {r : ℝ} (hr : 0 < r) :
    |weightFactor k r| = r ^ (-((k : ℝ) / 2)) := by
  unfold weightFactor
  rw [abs_pow, abs_neg, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr)),
    Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]
  congr 1
  ring

/-- The weighted averages are continuous for `0 < r < t`. -/
theorem continuousAt_weighted (k : ℕ) {m : Rd d → ℝ} {f : Rd d × ℝ → ℝ}
    (hm : GaussianBound m) (hf : Tame f) {z : Rd d × ℝ} {r : ℝ} (hr0 : 0 < r)
    (hr : r < z.2) : ContinuousAt (fun q : (Rd d × ℝ) × ℝ =>
      weightFactor k q.2 * average m f q.1 q.2) (z, r) := by
  have h1 : ContinuousAt (fun q : (Rd d × ℝ) × ℝ => (√q.2)⁻¹) (z, r) :=
    (Real.continuous_sqrt.comp continuous_snd).continuousAt.inv₀
      (Real.sqrt_pos.mpr hr0).ne'
  exact (h1.neg.pow k).mul (continuousAt_average hm hf hr)

/-- The weighted averages of a tame function form a singular family. -/
theorem singularFamily_weighted (k : ℕ) {m : Rd d → ℝ} {f : Rd d × ℝ → ℝ}
    (hm : GaussianBound m) (hf : Tame f) :
    SingularFamily (1 - (k : ℝ) / 2) fun z r => weightFactor k r * average m f z r := by
  refine ⟨fun z r hr0 hr => continuousAt_weighted k hm hf hr0 hr, fun a T ha => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.bound a T ha
  refine ⟨M * ∫ y, |m y|, mul_nonneg hM0 (integral_nonneg fun _ => abs_nonneg _),
    fun z r hr0 hra hzT => ?_⟩
  rw [abs_mul, abs_weightFactor k hr0, mul_comm,
    show 1 - (k : ℝ) / 2 - 1 = -((k : ℝ) / 2) by ring]
  exact mul_le_mul_of_nonneg_right
    (abs_average_le hm fun x => hM _ hra (by simp only; linarith))
    (Real.rpow_nonneg hr0.le _)

/-- For a Hölder function and a kernel with integral zero, two derivatives are
allowed. -/
theorem singularFamily_holder {m : Rd d → ℝ} {f : Rd d × ℝ → ℝ} (hm : GaussianBound m)
    (hm0 : ∫ y, m y = 0) (hf : Tame f) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hH : HolderInSpace θ f) :
    SingularFamily (θ / 2) fun z r => weightFactor 2 r * average m f z r := by
  refine ⟨fun z r hr0 hr => continuousAt_weighted 2 hm hf hr0 hr, fun a T ha => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hH a T ha
  have hI : 0 ≤ ∫ y, ‖y‖ ^ θ * |m y| := integral_nonneg fun y => by positivity
  refine ⟨C * ∫ y, ‖y‖ ^ θ * |m y|, mul_nonneg hC0 hI, fun z r hr0 hra hzT => ?_⟩
  have h1 := abs_average_le_of_holder hm hm0 hf hθ hθ1 (z := z) (r := r) (by linarith)
    fun x x' => hC x x' (z.2 - r) hra (by linarith)
  rw [abs_mul, abs_weightFactor 2 hr0]
  have h2 : √r ^ θ = r ^ (θ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
    congr 1
    ring
  have h3 : r ^ (θ / 2 - 1) = r ^ (-(((2 : ℕ) : ℝ) / 2)) * r ^ (θ / 2) := by
    rw [← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  rw [h2] at h1
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h1
    (Real.rpow_nonneg hr0.le (-(((2 : ℕ) : ℝ) / 2)))
  linarith

/-- The right side of the representation formula. -/
noncomputable def representation (k : ℕ) (m : Rd d → ℝ) (u f : Rd d × ℝ → ℝ) (τ : ℝ)
    (z : Rd d × ℝ) : ℝ :=
  weightFactor k τ * average m u z τ
    + ∫ r in (0 : ℝ)..τ, weightFactor k r * average m f z r

/-- The function `v` is represented by `u` and `f` for all `0 < τ < t`. -/
def Represents (k : ℕ) (m : Rd d → ℝ) (u f v : Rd d × ℝ → ℝ) : Prop :=
  ∀ (z : Rd d × ℝ) (τ : ℝ), 0 < τ → τ < z.2 → v z = representation k m u f τ z

/-- A space derivative of a represented function is represented by the
derivative of the kernel. -/
theorem Represents.exists_partial {k : ℕ} {m m' : Rd d → ℝ} {u f v : Rd d × ℝ → ℝ}
    (hv : Represents k m u f v) (hm : GaussianBound m) (hm' : GaussianBound m')
    {i : Fin d} (hd : IsPartial i m m') (hu : Tame u) (hf : Tame f) {σ σ' : ℝ}
    (hσ : 0 < σ) (hσ' : 0 < σ')
    (hs : SingularFamily σ fun z r => weightFactor k r * average m f z r)
    (hs' : SingularFamily σ' fun z r => weightFactor (k + 1) r * average m' f z r) :
    ∃ v' : Rd d × ℝ → ℝ, Tame v' ∧
      (∀ z ∈ positiveTimes d,
        HasDerivAt (fun s : ℝ => v (z + s • spaceDir i)) (v' z) 0) ∧
      Represents (k + 1) m' u f v' := by
  have hsnd : ∀ (z : Rd d × ℝ) (s : ℝ), (z + s • spaceDir i).2 = z.2 := fun z s => by
    simp [spaceDir]
  have hfactor : ∀ (r : ℝ) (A : ℝ),
      weightFactor k r * (-(√r)⁻¹ * A) = weightFactor (k + 1) r * A := fun r A => by
    unfold weightFactor
    ring
  -- every representation gives the derivative
  have hG : ∀ (z : Rd d × ℝ) (τ : ℝ), 0 < τ → τ < z.2 →
      HasDerivAt (fun s : ℝ => v (z + s • spaceDir i))
        (representation (k + 1) m' u f τ z) 0 := by
    intro z τ hτ0 hτ
    have h1 := (hasDerivAt_average_space hm hm' hd hu hτ0 hτ).const_mul (weightFactor k τ)
    rw [hfactor] at h1
    have h2 := hs.hasDerivAt_integral hσ hs' hσ' (e := spaceDir i)
      (fun y r hr0 hr => by
        have h := (hasDerivAt_average_space hm hm' hd hf hr0 hr).const_mul
          (weightFactor k r)
        rwa [hfactor] at h) hτ0.le hτ
    refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    exact hv _ τ hτ0 (by rwa [hsnd])
  have hhalf : ∀ z ∈ positiveTimes d, 0 < z.2 / 2 ∧ z.2 / 2 < z.2 := fun z hz =>
    ⟨half_pos hz, half_lt_self hz⟩
  have hrep : Represents (k + 1) m' u f fun z =>
      representation (k + 1) m' u f (z.2 / 2) z := by
    intro z τ hτ0 hτ
    have hz : z ∈ positiveTimes d := hτ0.trans hτ
    exact (hG z _ (hhalf z hz).1 (hhalf z hz).2).unique (hG z τ hτ0 hτ)
  refine ⟨fun z => representation (k + 1) m' u f (z.2 / 2) z, ⟨fun z hz => ?_,
    fun a T ha => ?_⟩, fun z hz => hG z _ (hhalf z hz).1 (hhalf z hz).2, hrep⟩
  · -- continuity
    obtain ⟨h0, h1⟩ := hhalf z hz
    have hc : ContinuousAt (representation (k + 1) m' u f (z.2 / 2)) z := by
      refine ContinuousAt.add (continuousAt_const.mul ?_)
        (hs'.continuousAt_integral hσ' h0.le h1)
      exact ContinuousAt.comp (g := fun q : (Rd d × ℝ) × ℝ => average m' u q.1 q.2)
        (f := fun y : Rd d × ℝ => (y, z.2 / 2)) (continuousAt_average hm' hu h1)
        (by fun_prop)
    refine (hc.congr ?_).continuousWithinAt
    have hnear : ∀ᶠ y : Rd d × ℝ in 𝓝 z, z.2 / 2 < y.2 :=
      (continuous_snd.tendsto z).eventually_const_lt h1
    filter_upwards [hnear] with y hy
    exact (hrep y _ h0 hy).symm
  · -- bounds
    have ha2 : 0 < a / 2 := half_pos ha
    obtain ⟨M, hM0, hM⟩ := hu.bound (a / 2) T ha2
    obtain ⟨K, hK0, hK⟩ := hs'.exists_integral_bound hσ' (T := T) ha2.le (half_lt_self ha)
    have hI : 0 ≤ ∫ y, |m' y| := integral_nonneg fun _ => abs_nonneg _
    refine ⟨|weightFactor (k + 1) (a / 2)| * (M * ∫ y, |m' y|) + K, by positivity,
      fun z hz hzT => ?_⟩
    have h1 : representation (k + 1) m' u f (z.2 / 2) z
        = representation (k + 1) m' u f (a / 2) z := hrep z _ ha2 (by linarith)
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hK z hz hzT))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_average_le hm' fun x =>
      hM _ (by simp only; linarith) (by simp only; linarith)) (abs_nonneg _)

/-- The time derivative of a represented function. -/
theorem Represents.hasDerivAt_time {k : ℕ} {m : Rd d → ℝ}
    {u f v w g : Rd d × ℝ → ℝ} (hv : Represents k m u f v) (hm : GaussianBound m)
    (hu : Tame u) (hf : Tame f) (hw : Tame w) (hg : Tame g)
    (hdu : ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => u (z + s • timeDir d)) (w z) 0)
    (hdf : ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => f (z + s • timeDir d)) (g z) 0)
    (hk : k ≤ 1) {z : Rd d × ℝ} {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < z.2) :
    HasDerivAt (fun s : ℝ => v (z + s • timeDir d)) (representation k m w g τ z) 0 := by
  have hσ : 0 < 1 - (k : ℝ) / 2 := by
    have h : (k : ℝ) ≤ 1 := by exact_mod_cast hk
    linarith
  have h1 := (hasDerivAt_average_time hm hu hw hdu hτ).const_mul (weightFactor k τ)
  have h2 := (singularFamily_weighted k hm hf).hasDerivAt_integral hσ
    (singularFamily_weighted k hm hg) hσ (e := timeDir d)
    (fun y r _ hr => (hasDerivAt_average_time hm hf hg hdf hr).const_mul
      (weightFactor k r)) hτ0.le hτ
  refine (h1.add h2).congr_of_eventuallyEq ?_
  have hlim : Tendsto (fun s : ℝ => (z + s • timeDir d).2) (𝓝 0) (𝓝 z.2) := by
    have hc : Continuous fun s : ℝ => (z + s • timeDir d).2 := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [hlim.eventually_const_lt hτ] with s hs
  exact hv _ τ hτ0 hs

end OpenProblems.QEDM094

/-!
# The heat semigroup at small times

For a bounded `C²` function `φ` with bounded derivatives, the right derivative of
`∫ γ(y) φ(x + √h y) dy` at `h = 0` is `Δφ(x)`.  This gives the time derivative of
a mild solution.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- Averages of a bounded continuous function depend continuously on the scale. -/
theorem continuous_scale_average {m h : Rd d → ℝ} (hm : GaussianBound m)
    (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) (x : Rd d) :
    Continuous fun ρ : ℝ => ∫ y, m y * h (x + ρ • y) := by
  refine continuous_of_dominated (bound := fun y => |m y| * M) (fun ρ => ?_)
    (fun ρ => Eventually.of_forall fun y => ?_) (hm.integrable.abs.mul_const M)
    (Eventually.of_forall fun y => ?_)
  · exact (hm.cont.mul (hh.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  · exact continuous_const.mul (hh.comp (by fun_prop))

/-- The integrand of such an average is integrable. -/
theorem integrable_scale_average {m h : Rd d → ℝ} (hm : GaussianBound m)
    (hh : Continuous h) {M : ℝ} (hM : ∀ y, |h y| ≤ M) (x : Rd d) (ρ : ℝ) :
    Integrable fun y => m y * h (x + ρ • y) := by
  refine (hm.integrable.abs.mul_const M).mono'
    (hm.cont.mul (hh.comp (by fun_prop))).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

/-- A space derivative of an average falls on the averaged function. -/
theorem hasDerivAt_average_inner {m h h' : Rd d → ℝ} (hm : GaussianBound m)
    (hh : Continuous h) (hh' : Continuous h') {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    (hM' : ∀ y, |h' y| ≤ M) {i : Fin d} (hd : IsPartial i h h') (x : Rd d) (ρ : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, m y * h (x + s • Pi.single i (1 : ℝ) + ρ • y))
      (∫ y, m y * h' (x + ρ • y)) 0 := by
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := univ) (x₀ := (0 : ℝ))
    (F := fun s y => m y * h (x + s • Pi.single i (1 : ℝ) + ρ • y))
    (F' := fun s y => m y * h' (x + s • Pi.single i (1 : ℝ) + ρ • y))
    (bound := fun y => |m y| * M) univ_mem
    (Eventually.of_forall fun s =>
      (integrable_scale_average hm hh hM _ ρ).aestronglyMeasurable)
    (integrable_scale_average hm hh hM _ ρ)
    (integrable_scale_average hm hh' hM' _ ρ).aestronglyMeasurable ?_
    (hm.integrable.abs.mul_const M) ?_).2
  · simpa using hder
  · refine Eventually.of_forall fun y s _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM' _) (norm_nonneg _)
  · refine Eventually.of_forall fun y s _ => ?_
    have h1 := hasDerivAt_line (f := h) (b := Pi.single i (1 : ℝ)) (x := x + ρ • y)
      (hd (x + ρ • y + s • Pi.single i (1 : ℝ)))
    have hpt : ∀ σ : ℝ, x + ρ • y + σ • (Pi.single i (1 : ℝ) : Rd d)
        = x + σ • Pi.single i (1 : ℝ) + ρ • y := fun σ => by abel
    simp only [hpt] at h1
    exact h1.const_mul (m y)

/-- The derivative of the Gaussian average with respect to the scale. -/
theorem hasDerivAt_gauss_scale {φ : Rd d → ℝ} {φ₁ φ₂ : Fin d → Rd d → ℝ} {M : ℝ}
    (hφ : Continuous φ) (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hM : ∀ y, |φ y| ≤ M) (hM₁ : ∀ i y, |φ₁ i y| ≤ M) (hM₂ : ∀ i y, |φ₂ i y| ≤ M)
    (hd₁ : ∀ i, IsPartial i φ (φ₁ i)) (hd₂ : ∀ i, IsPartial i (φ₁ i) (φ₂ i))
    (x : Rd d) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun ρ : ℝ => ∫ y, gauss y * φ (x + ρ • y))
      (2 * ρ * ∑ i, ∫ y, gauss y * φ₂ i (x + ρ • y)) ρ := by
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (s := univ) (x₀ := ρ) (F := fun ρ y => gauss y * φ (x + ρ • y))
    (F' := fun ρ y => ∑ i, -2 * (gauss₁ i y * φ₁ i (x + ρ • y)))
    (bound := fun y => ∑ i, 2 * (|gauss₁ i y| * M)) univ_mem
    (Eventually.of_forall fun s =>
      (integrable_scale_average gaussianBound_gauss hφ hM x s).aestronglyMeasurable)
    (integrable_scale_average gaussianBound_gauss hφ hM x ρ) ?_ ?_ ?_ ?_).2
  · refine hder.congr_deriv ?_
    rw [integral_finsetSum _ fun i _ => (integrable_scale_average
      (gaussianBound_gauss₁ i) (hφ₁ i) (hM₁ i) x ρ).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hasDerivAt_average gaussianBound_gauss (gaussianBound_gauss₁ i)
      (isPartial_gauss i) (hφ₁ i) (hM₁ i) hρ x
    have h2 := hasDerivAt_average_inner gaussianBound_gauss (hφ₁ i) (hφ₂ i) (hM₁ i)
      (hM₂ i) (hd₂ i) x ρ
    rw [integral_const_mul, ← h1.unique h2]
    field_simp
  · exact (integrable_finsetSum _ fun i _ => (integrable_scale_average
      (gaussianBound_gauss₁ i) (hφ₁ i) (hM₁ i) x ρ).const_mul _).aestronglyMeasurable
  · refine Eventually.of_forall fun y s _ => ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_neg, norm_mul, Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hM₁ i _) (norm_nonneg _)) zero_le_two
  · exact integrable_finsetSum _ fun i _ =>
      ((gaussianBound_gauss₁ i).integrable.abs.mul_const M).const_mul 2
  · refine Eventually.of_forall fun y s _ => ?_
    have h1 := hasFDerivAt_space hd₁ hφ₁ (x + s • y)
    have h2 : HasDerivAt (fun s : ℝ => x + s • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    refine ((h1.comp_hasDerivAt s h2).const_mul (gauss y)).congr_deriv ?_
    rw [sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, gauss₁]
    ring

/-- The right derivative of the heat semigroup at time zero. -/
theorem hasDerivWithinAt_heat {φ : Rd d → ℝ} {φ₁ φ₂ : Fin d → Rd d → ℝ} {M : ℝ}
    (hφ : Continuous φ) (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hM : ∀ y, |φ y| ≤ M) (hM₁ : ∀ i y, |φ₁ i y| ≤ M) (hM₂ : ∀ i y, |φ₂ i y| ≤ M)
    (hd₁ : ∀ i, IsPartial i φ (φ₁ i)) (hd₂ : ∀ i, IsPartial i (φ₁ i) (φ₂ i))
    (x : Rd d) :
    HasDerivWithinAt (fun h : ℝ => ∫ y, gauss y * φ (x + √h • y)) (∑ i, φ₂ i x)
      (Ici 0) 0 := by
  have hderiv : ∀ h : ℝ, 0 < h →
      HasDerivAt (fun h : ℝ => ∫ y, gauss y * φ (x + √h • y))
        (∑ i, ∫ y, gauss y * φ₂ i (x + √h • y)) h := by
    intro h hh
    have h1 := hasDerivAt_gauss_scale hφ hφ₁ hφ₂ hM hM₁ hM₂ hd₁ hd₂ x
      (Real.sqrt_pos.mpr hh)
    refine (h1.comp h (Real.hasDerivAt_sqrt hh.ne')).congr_deriv ?_
    have h2 : √h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
    field_simp
  have hlim : Tendsto (fun h : ℝ => ∑ i, ∫ y, gauss y * φ₂ i (x + √h • y)) (𝓝 0)
      (𝓝 (∑ i, φ₂ i x)) := by
    have hc : Continuous fun h : ℝ => ∑ i, ∫ y, gauss y * φ₂ i (x + √h • y) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_scale_average gaussianBound_gauss (hφ₂ i) (hM₂ i) x).comp
          Real.continuous_sqrt
    have h := hc.tendsto 0
    simpa [integral_mul_const, integral_gauss] using h
  refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun h hh => (hderiv h hh).differentiableAt.differentiableWithinAt)
    ((continuous_scale_average gaussianBound_gauss hφ hM x).comp
      Real.continuous_sqrt).continuousWithinAt self_mem_nhdsWithin ?_
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hderiv h hh).deriv.symm

/-- The source term of a mild solution near the initial time. -/
theorem hasDerivWithinAt_source {f : Rd d × ℝ → ℝ} (hf : Tame f) {z : Rd d × ℝ}
    (hz : 0 < z.2) :
    HasDerivWithinAt (fun h : ℝ => ∫ r in (0 : ℝ)..h,
      weightFactor 0 r * average gauss f (z + h • timeDir d) r) (f z) (Ici 0) 0 := by
  have hfam := singularFamily_weighted 0 (gaussianBound_gauss (d := d)) hf
  have hval : average gauss f z 0 = f z := by
    simp [average, integral_mul_const, integral_gauss]
  have hcont := continuousAt_average (gaussianBound_gauss (d := d)) hf hz
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  simp only at hball
  rw [hval] at hball
  have hmem : Iio δ ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hδ
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hmem] with h hh hhδ
  have hh0 : 0 ≤ h := hh
  have hsnd : (z + h • timeDir d).2 = z.2 + h := by simp [timeDir]
  have hint : IntervalIntegrable (fun r =>
      weightFactor 0 r * average gauss f (z + h • timeDir d) r) volume 0 h :=
    hfam.intervalIntegrable (by norm_num) hh0 (by rw [hsnd]; linarith)
  rw [intervalIntegral.integral_same, sub_zero, sub_zero, smul_eq_mul]
  have hconst : ∫ _r in (0 : ℝ)..h, f z = h * f z := by simp
  rw [← hconst, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h)
    (C := ε) (f := fun r =>
      weightFactor 0 r * average gauss f (z + h • timeDir d) r - f z) fun r hr => by
    rw [uIoc_of_le hh0] at hr
    have hdist : dist (z + h • timeDir d, r) (z, (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hh0]
        have h1 : ‖timeDir d‖ = 1 := by simp [timeDir, Prod.norm_def]
        rw [h1, mul_one]
        exact hhδ
      · rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
        exact hr.2.trans_lt hhδ
    have h2 := hball hdist
    rw [weightFactor, pow_zero, one_mul]
    exact h2.le
  rwa [sub_zero] at hbound

/-- A mild solution with tame first and second space derivatives solves the
equation. -/
theorem hasDerivAt_time_of_mild {u f : Rd d × ℝ → ℝ} (hu : Tame u) (hf : Tame f)
    (hrep : Represents 0 gauss u f u) {v v₂ : Fin d → Rd d × ℝ → ℝ}
    (hv : ∀ i, Tame (v i)) (hv₂ : ∀ i, Tame (v₂ i))
    (hd : ∀ i, ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => u (z + s • spaceDir i)) (v i z) 0)
    (hd₂ : ∀ i, ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => v i (z + s • spaceDir i)) (v₂ i z) 0) :
    ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => u (z + s • timeDir d)) (∑ i, v₂ i z + f z) 0 := by
  have hw : Tame fun z => ∑ i, v₂ i z + f z := (Tame.sum Finset.univ hv₂).add hf
  -- the right derivative
  have hright : ∀ z ∈ positiveTimes d, HasDerivWithinAt
      (fun s : ℝ => u (z + s • timeDir d)) (∑ i, v₂ i z + f z) (Ici 0) 0 := by
    intro z hz
    have hz0 : 0 < z.2 := hz
    obtain ⟨hc, M, hM0, hM⟩ := hu.slice hz0
    choose hc₁ M₁ hM₁0 hM₁ using fun i => (hv i).slice hz0
    choose hc₂ M₂ hM₂0 hM₂ using fun i => (hv₂ i).slice hz0
    set K := M + ∑ i, M₁ i + ∑ i, M₂ i with hK
    have hs₁ : ∀ i, M₁ i ≤ ∑ j, M₁ j := fun i =>
      Finset.single_le_sum (fun j _ => hM₁0 j) (Finset.mem_univ i)
    have hs₂ : ∀ i, M₂ i ≤ ∑ j, M₂ j := fun i =>
      Finset.single_le_sum (fun j _ => hM₂0 j) (Finset.mem_univ i)
    have hS₁ : 0 ≤ ∑ j, M₁ j := Finset.sum_nonneg fun j _ => hM₁0 j
    have hS₂ : 0 ≤ ∑ j, M₂ j := Finset.sum_nonneg fun j _ => hM₂0 j
    have hline : ∀ (i : Fin d) (x : Rd d) (s : ℝ),
        ((x, z.2) + s • spaceDir i : Rd d × ℝ) = (x + s • Pi.single i (1 : ℝ), z.2) :=
      fun i x s => by simp [spaceDir]
    have h1 := hasDerivWithinAt_heat (φ := fun x => u (x, z.2))
      (φ₁ := fun i x => v i (x, z.2)) (φ₂ := fun i x => v₂ i (x, z.2)) (M := K)
      hc hc₁ hc₂ (fun y => (hM y).trans (by linarith))
      (fun i y => (hM₁ i y).trans (by linarith [hs₁ i]))
      (fun i y => (hM₂ i y).trans (by linarith [hs₂ i]))
      (fun i x => by
        have h := hd i (x, z.2) hz0
        simp only [hline] at h
        exact h)
      (fun i x => by
        have h := hd₂ i (x, z.2) hz0
        simp only [hline] at h
        exact h) z.1
    refine (h1.add (hasDerivWithinAt_source hf hz0)).congr_of_mem (fun h hh => ?_)
      self_mem_Ici
    have hh0 : 0 ≤ h := hh
    have hsnd : (z + h • timeDir d).2 = z.2 + h := by simp [timeDir]
    have hfst : (z + h • timeDir d).1 = z.1 := by simp [timeDir]
    rcases hh0.eq_or_lt with rfl | hpos
    · simp [integral_mul_const, integral_gauss]
    · rw [hrep _ h hpos (by rw [hsnd]; linarith)]
      simp only [representation, Pi.add_apply]
      congr 1
      rw [weightFactor, pow_zero, one_mul, average, hsnd, hfst, add_sub_cancel_right]
  -- a continuous right derivative is a derivative
  intro z hz
  have hz0 : 0 < z.2 := hz
  have hpt : ∀ t : ℝ, z + t • timeDir d = (z.1, z.2 + t) := fun t => by
    ext <;> simp [timeDir]
  set c := z.2 / 2 with hc
  have hc0 : 0 < c := half_pos hz0
  set F : ℝ → ℝ := fun s => u (z + s • timeDir d) with hF
  set W : ℝ → ℝ := fun s => ∑ i, v₂ i (z + s • timeDir d) + f (z + s • timeDir d) with hW
  have hmem : ∀ s ∈ Ioi (-z.2), z + s • timeDir d ∈ positiveTimes d := by
    intro s hs
    rw [hpt]
    change 0 < z.2 + s
    have h1 : -z.2 < s := hs
    linarith
  have hpath : Continuous fun s : ℝ => z + s • timeDir d := by fun_prop
  have hFc : ContinuousOn F (Ioi (-z.2)) := hu.cont.comp hpath.continuousOn hmem
  have hWc : ContinuousOn W (Ioi (-z.2)) := hw.cont.comp hpath.continuousOn hmem
  have hFr : ∀ s ∈ Ioi (-z.2), HasDerivWithinAt F (W s) (Ici s) s := by
    intro s hs
    have h1 := hright _ (hmem s hs)
    have h2 : HasDerivWithinAt (fun r : ℝ => u (z + s • timeDir d + r • timeDir d))
        (W s) (Ici 0) (s - s) := by rwa [sub_self]
    have h3 : HasDerivWithinAt (fun r : ℝ => r - s) 1 (Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have h4 := HasDerivWithinAt.comp
      (h₂ := fun r : ℝ => u (z + s • timeDir d + r • timeDir d))
      (h := fun r : ℝ => r - s) (s' := Ici 0) s h2 h3 fun r hr =>
        (sub_nonneg.mpr hr : 0 ≤ r - s)
    rw [mul_one] at h4
    refine h4.congr_of_mem (fun r _ => ?_) self_mem_Ici
    simp only [hF, Function.comp_apply]
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have hsub : ∀ s : ℝ, Icc (-c) s ⊆ Ioi (-z.2) := fun s r hr => by
    have h1 := hr.1
    change -z.2 < r
    linarith
  have hprim : ∀ s : ℝ, -c ≤ s → F s = F (-c) + ∫ r in (-c)..s, W r := by
    intro s hs
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
      (hFc.mono (hsub s))
      (fun r hr => (hFr r (hsub s (Ioo_subset_Icc_self hr))).mono Ioi_subset_Ici_self)
      ((hWc.mono (by rw [uIcc_of_le hs]; exact hsub s)).intervalIntegrable)]
    ring
  have h0mem : (0 : ℝ) ∈ Ioi (-z.2) := by
    change -z.2 < 0
    linarith
  have hder := (intervalIntegral.integral_hasDerivAt_right
    ((hWc.mono (by rw [uIcc_of_le (by linarith : -c ≤ 0)]; exact hsub 0)).intervalIntegrable)
    (hWc.stronglyMeasurableAtFilter isOpen_Ioi 0 h0mem)
    (hWc.continuousAt (isOpen_Ioi.mem_nhds h0mem))).const_add (F (-c))
  have hfinal : HasDerivAt F (W 0) 0 := by
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (by linarith : -c < 0)] with s hs
    exact hprim s (le_of_lt hs)
  simpa [hW] using hfinal

end OpenProblems.QEDM094

/-!
# Regularity of mild solutions of a semilinear heat equation

A mild solution of `∂ₜu = Δu + a(x) F(u)` is `C²` in space and time for positive
times if `a` is bounded and Lipschitz, `F` is Lipschitz and its derivative is
Hölder continuous.  The time derivative of `u` is again a mild solution, and this
gives the second time derivative.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- Tame partial derivatives give a Lipschitz bound in space. -/
theorem holderInSpace_of_partials {g : Rd d × ℝ → ℝ} {v : Fin d → Rd d × ℝ → ℝ}
    (hv : ∀ i, Tame (v i)) (hd : ∀ i, ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => g (z + s • spaceDir i)) (v i z) 0) :
    HolderInSpace 1 g := by
  intro a T ha
  choose M hM0 hM using fun i => (hv i).bound a T ha
  refine ⟨∑ i, M i, Finset.sum_nonneg fun i _ => hM0 i, fun x x' t hat htT => ?_⟩
  have ht : 0 < t := ha.trans_le hat
  have hline : ∀ (i : Fin d) (y : Rd d) (s : ℝ),
      ((y, t) + s • spaceDir i : Rd d × ℝ) = (y + s • Pi.single i (1 : ℝ), t) :=
    fun i y s => by simp [spaceDir]
  have hfd := fun y => hasFDerivAt_space (f := fun x => g (x, t))
    (g := fun i x => v i (x, t)) (fun i y => by
      have h := hd i (y, t) ht
      simp only [hline] at h
      exact h) (fun i => ((hv i).slice ht).1) y
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun x => g (x, t)) (C := ∑ i, M i)
    (fun y _ => (hfd y).hasFDerivWithinAt) (fun y _ => ?_) (mem_univ x) (mem_univ x')
  · rw [Real.rpow_one]
    exact h
  · refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ => hM0 i) fun e => ?_
    rw [sum_apply, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [smul_apply, ContinuousLinearMap.proj_apply, norm_smul]
    exact mul_le_mul (hM i (y, t) hat htT) (norm_le_pi_norm e i) (norm_nonneg _) (hM0 i)

/-- A bounded Lipschitz function is Hölder continuous. -/
theorem HolderInSpace.weaken {g : Rd d × ℝ → ℝ} (h : HolderInSpace 1 g) (hg : Tame g)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : HolderInSpace θ g := by
  intro a T ha
  obtain ⟨C, hC0, hC⟩ := h a T ha
  obtain ⟨M, hM0, hM⟩ := hg.bound a T ha
  refine ⟨C + 2 * M, by positivity, fun x x' t hat htT => ?_⟩
  have hpow : 0 ≤ ‖x' - x‖ ^ θ := Real.rpow_nonneg (norm_nonneg _) _
  rcases le_total ‖x' - x‖ 1 with hle | hge
  · have h1 := hC x x' t hat htT
    have h2 := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x' - x)) hle hθ hθ1
    have h3 := mul_le_mul_of_nonneg_left h2 hC0
    have h4 : 0 ≤ 2 * M * ‖x' - x‖ ^ θ := by positivity
    linarith
  · have h1 := (abs_sub (g (x', t)) (g (x, t))).trans
      (add_le_add (hM (x', t) hat htT) (hM (x, t) hat htT))
    have h2 := mul_le_mul_of_nonneg_left (Real.one_le_rpow hge hθ)
      (by positivity : 0 ≤ 2 * M)
    have h3 : 0 ≤ C * ‖x' - x‖ ^ θ := by positivity
    linarith

/-- A product of tame Hölder functions is Hölder. -/
theorem HolderInSpace.mul {g h : Rd d × ℝ → ℝ} {θ : ℝ} (hgH : HolderInSpace θ g)
    (hhH : HolderInSpace θ h) (hg : Tame g) (hh : Tame h) :
    HolderInSpace θ fun z => g z * h z := by
  intro a T ha
  obtain ⟨C, hC0, hC⟩ := hgH a T ha
  obtain ⟨D, hD0, hD⟩ := hhH a T ha
  obtain ⟨M, hM0, hM⟩ := hg.bound a T ha
  obtain ⟨K, hK0, hK⟩ := hh.bound a T ha
  refine ⟨C * K + M * D, by positivity, fun x x' t hat htT => ?_⟩
  have hsplit : g (x', t) * h (x', t) - g (x, t) * h (x, t)
      = (g (x', t) - g (x, t)) * h (x', t) + g (x, t) * (h (x', t) - h (x, t)) := by
    ring
  have hpow : 0 ≤ ‖x' - x‖ ^ θ := Real.rpow_nonneg (norm_nonneg _) _
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul (hC x x' t hat htT) (hK (x', t) hat htT) (abs_nonneg _)
    (mul_nonneg hC0 hpow)
  have h2 := mul_le_mul (hM (x, t) hat htT) (hD x x' t hat htT) (abs_nonneg _) hM0
  linarith

/-- A Hölder function of a Lipschitz function is Hölder. -/
theorem HolderInSpace.comp {u : Rd d × ℝ → ℝ} (hu : HolderInSpace 1 u) {G : ℝ → ℝ}
    {θ L : ℝ} (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hG : ∀ s s', |G s' - G s| ≤ L * |s' - s| ^ θ) :
    HolderInSpace θ fun z => G (u z) := by
  intro a T ha
  obtain ⟨C, hC0, hC⟩ := hu a T ha
  refine ⟨L * C ^ θ, mul_nonneg hL (Real.rpow_nonneg hC0 _), fun x x' t hat htT => ?_⟩
  refine (hG _ _).trans ?_
  have h1 := hC x x' t hat htT
  rw [Real.rpow_one] at h1
  have h2 := Real.rpow_le_rpow (abs_nonneg _) h1 hθ
  rw [Real.mul_rpow hC0 (norm_nonneg _)] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 hL
  linarith

/-- A continuous function of a tame function is tame. -/
theorem Tame.comp {u : Rd d × ℝ → ℝ} (hu : Tame u) {G : ℝ → ℝ} (hG : Continuous G) :
    Tame fun z => G (u z) := by
  refine ⟨hG.comp_continuousOn hu.cont, fun a T ha => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hu.bound a T ha
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK 0 ⟨by linarith, hM0⟩), fun z h1 h2 =>
    hK _ (abs_le.mp (hM z h1 h2))⟩

/-- A bounded Lipschitz function of the space variable. -/
structure BoundedLipschitz (A : ℝ) (a : Rd d → ℝ) : Prop where
  /-- The function is bounded. -/
  bound : ∀ x, |a x| ≤ A
  /-- The function is Lipschitz. -/
  lipschitz : ∀ x x', |a x' - a x| ≤ A * ‖x' - x‖
  /-- The function is continuous. -/
  cont : Continuous a

/-- Such a function is tame and Lipschitz in space. -/
theorem BoundedLipschitz.tame {A : ℝ} {a : Rd d → ℝ} (ha : BoundedLipschitz A a) :
    Tame (fun z : Rd d × ℝ => a z.1) ∧ HolderInSpace 1 (fun z : Rd d × ℝ => a z.1) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha.bound 0)
  refine ⟨⟨(ha.cont.comp continuous_fst).continuousOn, fun _ _ _ =>
    ⟨A, hA, fun z _ _ => ha.bound z.1⟩⟩, fun _ _ _ => ⟨A, hA, fun x x' t _ _ => ?_⟩⟩
  rw [Real.rpow_one]
  exact ha.lipschitz x x'

/-- A represented solution with a Hölder source has tame first and second
space derivatives and solves the equation. -/
theorem exists_derivatives_of_mild {u f : Rd d × ℝ → ℝ} (hu : Tame u) (hf : Tame f)
    (hrep : Represents 0 gauss u f u) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hH : (∀ v : Fin d → Rd d × ℝ → ℝ, (∀ i, Tame (v i)) →
      (∀ i, ∀ z ∈ positiveTimes d,
        HasDerivAt (fun s : ℝ => u (z + s • spaceDir i)) (v i z) 0) →
      HolderInSpace θ f)) :
    ∃ (v : Fin d → Rd d × ℝ → ℝ) (v₂ : Fin d → Fin d → Rd d × ℝ → ℝ),
      (∀ i, Tame (v i)) ∧ (∀ i j, Tame (v₂ i j)) ∧
      (∀ i, ∀ z ∈ positiveTimes d,
        HasDerivAt (fun s : ℝ => u (z + s • spaceDir i)) (v i z) 0) ∧
      (∀ i, Represents 1 (gauss₁ i) u f (v i)) ∧
      (∀ i j, ∀ z ∈ positiveTimes d,
        HasDerivAt (fun s : ℝ => v i (z + s • spaceDir j)) (v₂ i j z) 0) ∧
      ∀ z ∈ positiveTimes d,
        HasDerivAt (fun s : ℝ => u (z + s • timeDir d)) (∑ i, v₂ i i z + f z) 0 := by
  have hσ₀ : 0 < 1 - ((0 : ℕ) : ℝ) / 2 := by norm_num
  have hσ₁ : 0 < 1 - ((1 : ℕ) : ℝ) / 2 := by norm_num
  choose v hv hd hr using fun i => hrep.exists_partial gaussianBound_gauss
    (gaussianBound_gauss₁ i) (isPartial_gauss i) hu hf hσ₀ hσ₁
    (singularFamily_weighted 0 gaussianBound_gauss hf)
    (singularFamily_weighted 1 (gaussianBound_gauss₁ i) hf)
  have hfH := hH v hv hd
  choose v₂ hv₂ hd₂ _ using fun i j => (hr i).exists_partial (gaussianBound_gauss₁ i)
    (gaussianBound_gauss₂ i j) (isPartial_gauss₁ i j) hu hf hσ₁ (half_pos hθ)
    (singularFamily_weighted 1 (gaussianBound_gauss₁ i) hf)
    (singularFamily_holder (gaussianBound_gauss₂ i j)
      (integral_eq_zero_of_isPartial (gaussianBound_gauss₁ i) (gaussianBound_gauss₂ i j)
        (isPartial_gauss₁ i j)) hf hθ.le hθ1 hfH)
  exact ⟨v, v₂, hv, hv₂, hd, hr, hd₂, hasDerivAt_time_of_mild hu hf hrep hv
    (fun i => hv₂ i i) hd fun i => hd₂ i i⟩

/-- A mild solution of the semilinear equation is `C²` for positive times and
solves the equation. -/
theorem contDiffOn_of_mild {A K L θ : ℝ} {a : Rd d → ℝ} {F F' : ℝ → ℝ}
    (ha : BoundedLipschitz A a) (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : Continuous F') (hK : 0 ≤ K) (hFK : ∀ s s', |F s' - F s| ≤ K * |s' - s|)
    (hL : 0 ≤ L) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hFL : ∀ s s', |F' s' - F' s| ≤ L * |s' - s| ^ θ) {u : Rd d × ℝ → ℝ} (hu : Tame u)
    (hrep : Represents 0 gauss u (fun z => a z.1 * F (u z)) u) :
    ContDiffOn ℝ 2 u (positiveTimes d) ∧
      ∀ z ∈ positiveTimes d, dt u z = lap u z + a z.1 * F (u z) := by
  obtain ⟨haT, haH⟩ := ha.tame
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  have hf : Tame fun z => a z.1 * F (u z) := haT.mul (hu.comp hFc)
  -- the first step: space derivatives of `u` and its time derivative `w`
  obtain ⟨v, v₂, hv, hv₂, hd, hr, hd₂, hdt⟩ := exists_derivatives_of_mild hu hf hrep
    one_pos le_rfl fun v hv hd => haH.mul
      ((holderInSpace_of_partials hv hd).comp zero_le_one hK fun s s' => by
        rw [Real.rpow_one]
        exact hFK s s') haT (hu.comp hFc)
  set w : Rd d × ℝ → ℝ := fun z => ∑ i, v₂ i i z + a z.1 * F (u z) with hw_def
  have hw : Tame w := (Tame.sum Finset.univ fun i => hv₂ i i).add hf
  have huLip : HolderInSpace 1 u := holderInSpace_of_partials hv hd
  -- the time derivative of the source
  set g : Rd d × ℝ → ℝ := fun z => a z.1 * F' (u z) * w z with hg_def
  have hg : Tame g := (haT.mul (hu.comp hF')).mul hw
  have hdf : ∀ z ∈ positiveTimes d, HasDerivAt
      (fun s : ℝ => a (z + s • timeDir d).1 * F (u (z + s • timeDir d))) (g z) 0 := by
    intro z hz
    have hfst : ∀ s : ℝ, (z + s • timeDir d).1 = z.1 := fun s => by simp [timeDir]
    have h1 : HasDerivAt F (F' (u z)) (u (z + (0 : ℝ) • timeDir d)) := by
      rw [zero_smul, add_zero]
      exact hF _
    simp only [hfst]
    refine ((h1.comp 0 (hdt z hz)).const_mul (a z.1)).congr_deriv ?_
    simp only [hg_def, hw_def]
    ring
  -- `w` is a mild solution with source `g`
  have hwrep : Represents 0 gauss w g w := by
    intro z τ hτ0 hτ
    exact (hdt z (hτ0.trans hτ)).unique (hrep.hasDerivAt_time gaussianBound_gauss hu hf hw
      hg hdt hdf zero_le_one hτ0 hτ)
  obtain ⟨v', v'₂, hv', hv'₂, hd', hr', -, hdt'⟩ := exists_derivatives_of_mild hw hg hwrep
    hθ hθ1 fun v' hv' hd' =>
      ((haH.weaken haT hθ.le hθ1).mul (huLip.comp hθ.le hL hFL) haT (hu.comp hF')).mul
        ((holderInSpace_of_partials hv' hd').weaken hw hθ.le hθ1)
        (haT.mul (hu.comp hF')) hw
  -- the mixed derivatives
  have hmixed : ∀ i, ∀ z ∈ positiveTimes d,
      HasDerivAt (fun s : ℝ => v i (z + s • timeDir d)) (v' i z) 0 := by
    intro i z hz
    have hz0 : 0 < z.2 := hz
    rw [hr' i z (z.2 / 2) (half_pos hz0) (half_lt_self hz0)]
    exact (hr i).hasDerivAt_time (gaussianBound_gauss₁ i) hu hf hw hg hdt hdf le_rfl
      (half_pos hz0) (half_lt_self hz0)
  have hw' : Tame fun z => ∑ i, v'₂ i i z + g z :=
    (Tame.sum Finset.univ fun i => hv'₂ i i).add hg
  obtain ⟨hC2, hformula⟩ := contDiffOn_two_of_partials (u := u) (w := w)
    (w' := fun z => ∑ i, v'₂ i i z + g z) (v := v) (v' := v') (v₂ := v₂)
    (fun z hz => hasFDerivAt_spaceTime hd hdt (fun i => (hv i).cont) hw.cont hz)
    (fun i z hz => hasFDerivAt_spaceTime (hd₂ i) (hmixed i) (fun j => (hv₂ i j).cont)
      (hv' i).cont hz)
    (fun z hz => hasFDerivAt_spaceTime hd' hdt' (fun i => (hv' i).cont) hw'.cont hz)
    (fun i j => (hv₂ i j).cont) (fun i => (hv' i).cont) hw'.cont
  refine ⟨hC2, fun z hz => ?_⟩
  rw [(hformula z hz).1, (hformula z hz).2]

end OpenProblems.QEDM094

/-!
# The semigroup property and the restart formula

Two successive Gaussian averages are one Gaussian average.  It follows that a
solution of the integral equation with initial time zero satisfies the same
equation with any later initial time.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- A linear change of variables. -/
theorem integral_affine (G : Rd d → ℝ) {l : ℝ} (hl : 0 < l) (v : Rd d) :
    l ^ d * ∫ z, G (l • z - v) = ∫ z, G z := by
  have h := Measure.integral_comp_smul (volume : Measure (Rd d)) (fun y => G (y - v)) l
  rw [integral_sub_right_eq_self G v, Module.finrank_fin_fun,
    abs_of_pos (inv_pos.mpr (pow_pos hl d)), smul_eq_mul] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_pos hl d).ne', one_mul]

/-- The change of variables keeps integrability. -/
theorem integrable_affine {G : Rd d → ℝ} (hG : Integrable G) {l : ℝ} (hl : 0 < l)
    (v : Rd d) : Integrable fun z => G (l • z - v) :=
  (hG.comp_sub_right v).comp_smul hl.ne'

/-- The symmetry of a product of two Gaussian kernels. -/
theorem gauss_mul_gauss {l k : ℝ} (hlk : l ^ 2 = 1 + k ^ 2) (y z : Rd d) :
    gauss y * gauss (l • z - k • y) = gauss z * gauss (l • y - k • z) := by
  have hsum : sqSum y + sqSum (l • z - k • y) = sqSum z + sqSum (l • y - k • z) := by
    unfold sqSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (z j ^ 2 - y j ^ 2) * hlk
  have hprod : ∀ p q : Rd d, gauss p * gauss q
      = ((∫ x : Rd d, Real.exp (-(1 / 4) * sqSum x))⁻¹) ^ 2
        * Real.exp (-(1 / 4) * (sqSum p + sqSum q)) := by
    intro p q
    rw [mul_add, Real.exp_add]
    unfold gauss
    ring
  rw [hprod, hprod, hsum]

/-- The semigroup property of Gaussian averages. -/
theorem gauss_semigroup {h : Rd d → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) (x : Rd d) {p q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hpq : c ^ 2 = p ^ 2 + q ^ 2) :
    ∫ y, gauss y * ∫ y', gauss y' * h (x + p • y + q • y')
      = ∫ z, gauss z * h (x + c • z) := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = c / q := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = p / q := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ div_pos hc hq
  have hlk : l ^ 2 = 1 + k ^ 2 := by
    rw [hl, hk, div_pow, div_pow, hpq]
    field_simp
    ring
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  -- the change of variables in the inner integral
  have hinner : ∀ y, gauss y * ∫ y', gauss y' * h (x + p • y + q • y')
      = ∫ z, l ^ d * (gauss z * gauss (l • y - k • z) * h (x + c • z)) := by
    intro y
    rw [← integral_affine (fun y' => gauss y' * h (x + p • y + q • y')) hl0 (k • y),
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hpt : x + p • y + q • (l • z - k • y) = x + c • z := by
      rw [smul_sub, smul_smul, smul_smul, hl, hk, mul_div_cancel₀ _ hq.ne',
        mul_div_cancel₀ _ hq.ne']
      abel
    simp only
    rw [hpt, ← gauss_mul_gauss hlk]
    ring
  simp_rw [hinner]
  -- Fubini's theorem
  have hmeas : Continuous fun r : Rd d × Rd d =>
      gauss r.2 * gauss (l • r.1 - k • r.2) :=
    (continuous_gauss.comp continuous_snd).mul (continuous_gauss.comp (by fun_prop))
  have hbase : Integrable (fun r : Rd d × Rd d =>
      gauss r.2 * gauss (l • r.1 - k • r.2)) (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z =>
      (integrable_affine gaussianBound_gauss.integrable hl0 (k • z)).const_mul
        (gauss z), ?_⟩
    refine (gaussianBound_gauss.integrable.mul_const ((l ^ d)⁻¹)).congr
      (Eventually.of_forall fun z => ?_)
    have h1 : ∀ y : Rd d, ‖gauss z * gauss (l • y - k • z)‖
        = gauss z * gauss (l • y - k • z) := fun y =>
      abs_of_pos (mul_pos (gauss_pos _) (gauss_pos _))
    simp_rw [h1]
    rw [integral_const_mul]
    congr 1
    have h2 := integral_affine gauss hl0 (k • z)
    rw [integral_gauss] at h2
    exact (eq_inv_of_mul_eq_one_right h2).symm
  have hint : Integrable (Function.uncurry fun y z : Rd d =>
      l ^ d * (gauss z * gauss (l • y - k • z) * h (x + c • z)))
      (volume.prod volume) := by
    refine Integrable.const_mul ?_ _
    refine (hbase.mul_const M).mono' ?_ (Eventually.of_forall fun r => ?_)
    · exact (hmeas.mul (hh.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (gauss_pos r.2) (gauss_pos (l • r.1 - k • r.2)))]
      exact mul_le_mul_of_nonneg_left (hM _)
        (mul_pos (gauss_pos _) (gauss_pos _)).le
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have h1 : ∀ y : Rd d, l ^ d * (gauss z * gauss (l • y - k • z) * h (x + c • z))
      = gauss z * h (x + c • z) * (l ^ d * gauss (l • y - k • z)) := fun y => by ring
  simp only [h1]
  rw [integral_const_mul, integral_const_mul, integral_affine gauss hl0, integral_gauss,
    mul_one]

/-- A continuous function that is bounded on `t ≤ T` for every `T`. -/
structure StripBounded (f : Rd d × ℝ → ℝ) : Prop where
  /-- The function is continuous. -/
  cont : Continuous f
  /-- The function is bounded for bounded times. -/
  bound : ∀ T : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, z.2 ≤ T → |f z| ≤ M

/-- Such a function is tame, also after a translation in time. -/
theorem StripBounded.tame_shift {f : Rd d × ℝ → ℝ} (hf : StripBounded f) (B : ℝ) :
    Tame fun z => f (z.1, z.2 - B) := by
  refine ⟨(hf.cont.comp (by fun_prop)).continuousOn, fun a T _ => ?_⟩
  obtain ⟨M, hM0, hM⟩ := hf.bound (T - B)
  exact ⟨M, hM0, fun z _ h2 => hM _ (by simp only; linarith)⟩

/-- Such a function is tame. -/
theorem StripBounded.tame {f : Rd d × ℝ → ℝ} (hf : StripBounded f) : Tame f := by
  simpa using hf.tame_shift 0

/-- Averages of a function that does not depend on time. -/
theorem stripBounded_space {h : Rd d → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ y, |h y| ≤ M) : StripBounded fun z : Rd d × ℝ => h z.1 :=
  ⟨hh.comp continuous_fst, fun _ => ⟨M, (abs_nonneg _).trans (hM 0), fun z _ => hM z.1⟩⟩

/-- Averages after a translation in time. -/
theorem average_shift (m : Rd d → ℝ) (f : Rd d × ℝ → ℝ) (z : Rd d × ℝ) (r B : ℝ) :
    average m (fun y => f (y.1, y.2 - B)) (z.1, z.2 + B) r = average m f z r := by
  unfold average
  simp only
  rw [show z.2 + B - r - B = z.2 - r by ring]

/-- Averages are continuous in all variables, without a restriction on the
time. -/
theorem continuous_average {m : Rd d → ℝ} {f : Rd d × ℝ → ℝ} (hm : GaussianBound m)
    (hf : StripBounded f) :
    Continuous fun q : (Rd d × ℝ) × ℝ => average m f q.1 q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, r⟩
  have h1 := continuousAt_average (z := (z.1, z.2 + (r - z.2 + 1))) (r := r) hm
    (hf.tame_shift (r - z.2 + 1)) (by simp only; linarith)
  have h2 := ContinuousAt.comp
    (g := fun q : (Rd d × ℝ) × ℝ =>
      average m (fun y => f (y.1, y.2 - (r - z.2 + 1))) q.1 q.2)
    (f := fun q : (Rd d × ℝ) × ℝ => ((q.1.1, q.1.2 + (r - z.2 + 1)), q.2))
    (x := (z, r)) h1 (by fun_prop)
  refine h2.congr (Eventually.of_forall fun q => ?_)
  exact average_shift m f q.1 q.2 _

/-- The integral of the absolute value of the Gaussian kernel is one. -/
theorem integral_abs_gauss : ∫ y : Rd d, |gauss y| = 1 := by
  simp_rw [abs_of_pos (gauss_pos _)]
  exact integral_gauss

/-- A solution of the integral equation satisfies the restart formula. -/
theorem represents_of_integral_equation {u f : Rd d × ℝ → ℝ} {u₀ : Rd d → ℝ}
    (hu₀ : Continuous u₀) {M : ℝ} (hM : ∀ x, |u₀ x| ≤ M) (hf : StripBounded f)
    (hu : ∀ z : Rd d × ℝ, 0 ≤ z.2 → u z = (∫ y, gauss y * u₀ (z.1 + √z.2 • y))
      + ∫ r in (0 : ℝ)..z.2, average gauss f z r) :
    Represents 0 gauss u f u := by
  intro z τ hτ0 hτ
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = z.2 - τ := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; linarith
  have hz0 : 0 < z.2 := hτ0.trans hτ
  have hgB := gaussianBound_gauss (d := d)
  have hac := continuous_average hgB hf
  simp only [representation, weightFactor, pow_zero, one_mul]
  -- the value at the intermediate time
  set Q : Rd d → ℝ → ℝ := fun y s => average gauss f (z.1 + √τ • y, T) s with hQ
  have hQc : Continuous (Function.uncurry Q) :=
    hac.comp (g := fun q : (Rd d × ℝ) × ℝ => average gauss f q.1 q.2)
      (f := fun q : Rd d × ℝ => ((z.1 + √τ • q.1, T), q.2)) (by fun_prop)
  have hmid : average gauss u z τ = ∫ y, (gauss y *
      (∫ y', gauss y' * u₀ (z.1 + √τ • y + √T • y'))
        + gauss y * ∫ s in (0 : ℝ)..T, Q y s) := by
    unfold average
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← hT, hu _ hT0.le, mul_add]
  -- the two integrands are integrable
  have hI1 : Integrable fun y => gauss y *
      ∫ y', gauss y' * u₀ (z.1 + √τ • y + √T • y') := by
    have hs := stripBounded_space hu₀ hM
    have hc : Continuous fun y : Rd d =>
        average gauss (fun w : Rd d × ℝ => u₀ w.1) (z.1 + √τ • y, 0) T :=
      (continuous_average hgB hs).comp
        (g := fun q : (Rd d × ℝ) × ℝ => average gauss (fun w : Rd d × ℝ => u₀ w.1) q.1 q.2)
        (f := fun y : Rd d => ((z.1 + √τ • y, (0 : ℝ)), T)) (by fun_prop)
    refine (hgB.integrable.mul_const M).mono' (hgB.cont.mul hc).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gauss_pos y)]
    refine mul_le_mul_of_nonneg_left ?_ (gauss_pos y).le
    have h := abs_average_le (g := fun w : Rd d × ℝ => u₀ w.1)
      (z := (z.1 + √τ • y, (0 : ℝ))) (r := T) hgB fun x => hM x
    rw [integral_abs_gauss, mul_one] at h
    exact h
  obtain ⟨K, hK0, hK⟩ := hf.bound T
  have hprod : Integrable (Function.uncurry fun (y : Rd d) (s : ℝ) => gauss y * Q y s)
      (volume.prod (volume.restrict (Ioc 0 T))) := by
    have hconst : Integrable (fun _ : ℝ => K) (volume.restrict (Ioc 0 T)) :=
      integrable_const K
    refine (hgB.integrable.mul_prod hconst).mono'
      ((hgB.cont.comp continuous_fst).mul hQc).aestronglyMeasurable ?_
    have hrestrict : (volume : Measure (Rd d)).prod (volume.restrict (Ioc (0 : ℝ) T))
        = ((volume : Measure (Rd d)).prod volume).restrict (univ ×ˢ Ioc 0 T) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hrestrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with r hr
    have hr2 : 0 < r.2 := hr.2.1
    rw [Function.uncurry, norm_mul, Real.norm_eq_abs, abs_of_pos (gauss_pos r.1)]
    refine mul_le_mul_of_nonneg_left ?_ (gauss_pos r.1).le
    have h := abs_average_le (g := f) (z := (z.1 + √τ • r.1, T)) (r := r.2) hgB
      fun x => hK (x, T - r.2) (by simp only; linarith)
    rw [integral_abs_gauss, mul_one] at h
    exact h
  have hIoc : ∀ y, gauss y * ∫ s in (0 : ℝ)..T, Q y s
      = ∫ s in Ioc 0 T, gauss y * Q y s := fun y => by
    rw [intervalIntegral.integral_of_le hT0.le, integral_const_mul]
  have hI2 : Integrable fun y => gauss y * ∫ s in (0 : ℝ)..T, Q y s := by
    simp_rw [hIoc]
    exact hprod.integral_prod_left
  -- the first term
  have hT1 : ∫ y, gauss y * ∫ y', gauss y' * u₀ (z.1 + √τ • y + √T • y')
      = ∫ y, gauss y * u₀ (z.1 + √z.2 • y) := by
    refine gauss_semigroup hu₀ hM z.1 (Real.sqrt_pos.mpr hT0)
      (Real.sqrt_pos.mpr hz0) ?_
    rw [Real.sq_sqrt hz0.le, Real.sq_sqrt hτ0.le, Real.sq_sqrt hT0.le, hT]
    ring
  -- the second term
  have hT2 : ∫ y, gauss y * ∫ s in (0 : ℝ)..T, Q y s
      = ∫ r in τ..z.2, average gauss f z r := by
    simp_rw [hIoc]
    rw [integral_integral_swap hprod]
    have hcongr : ∀ s ∈ Ioc 0 T, ∫ y, gauss y * Q y s = average gauss f z (τ + s) := by
      intro s hs
      have hslice : Continuous fun x => f (x, T - s) := hf.cont.comp (by fun_prop)
      have hbd : ∀ x, |f (x, T - s)| ≤ K := fun x =>
        hK _ (by simp only; linarith [hs.1])
      have h := gauss_semigroup (h := fun x => f (x, T - s)) (p := √τ) hslice hbd z.1
        (Real.sqrt_pos.mpr hs.1)
        (Real.sqrt_pos.mpr (add_pos hτ0 hs.1)) (by
          rw [Real.sq_sqrt (add_pos hτ0 hs.1).le, Real.sq_sqrt hτ0.le,
            Real.sq_sqrt hs.1.le])
      have htime : z.2 - (τ + s) = T - s := by rw [hT]; ring
      unfold average
      rw [htime]
      exact h
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hT0.le,
      intervalIntegral.integral_comp_add_left (fun r => average gauss f z r) τ, add_zero,
      hT, add_sub_cancel]
  have hcz : Continuous fun r : ℝ => average gauss f z r :=
    hac.comp (g := fun q : (Rd d × ℝ) × ℝ => average gauss f q.1 q.2)
      (f := fun r : ℝ => (z, r)) (by fun_prop)
  rw [hmid, integral_add hI1 hI2, hT1, hT2, hu z hz0.le,
    ← intervalIntegral.integral_add_adjacent_intervals (hcz.intervalIntegrable 0 τ)
      (hcz.intervalIntegrable τ z.2)]
  ring

end OpenProblems.QEDM094

/-!
# Existence of mild solutions

The integral equation for `∂ₜu = Δu + a(x) F(u)` with a Lipschitz function `F` has a
solution for all times.  It is found by a contraction in a norm with an
exponential weight in time.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

variable {d : ℕ}

/-- The Duhamel integral, with negative times replaced by zero. -/
noncomputable def duhamel (f : Rd d × ℝ → ℝ) (z : Rd d × ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..max z.2 0, average gauss f (z.1, max z.2 0) r

/-- The Duhamel integral is continuous. -/
theorem continuous_duhamel {f : Rd d × ℝ → ℝ} (hf : StripBounded f) :
    Continuous (duhamel f) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : Rd d × ℝ) r => average gauss f (z.1, max z.2 0) r) ?_ (by fun_prop)
  exact (continuous_average gaussianBound_gauss hf).comp
    (g := fun q : (Rd d × ℝ) × ℝ => average gauss f q.1 q.2)
    (f := fun q : (Rd d × ℝ) × ℝ => ((q.1.1, max q.1.2 0), q.2)) (by fun_prop)

/-- The Duhamel integral of a difference. -/
theorem duhamel_sub {f g : Rd d × ℝ → ℝ} (hf : StripBounded f) (hg : StripBounded g)
    (z : Rd d × ℝ) : duhamel (fun y => f y - g y) z = duhamel f z - duhamel g z := by
  have hB := gaussianBound_gauss (d := d)
  have hc : ∀ {h : Rd d × ℝ → ℝ}, StripBounded h →
      Continuous fun r => average gauss h (z.1, max z.2 0) r := fun {h} hh =>
    (continuous_average hB hh).comp
      (g := fun q : (Rd d × ℝ) × ℝ => average gauss h q.1 q.2)
      (f := fun r : ℝ => ((z.1, max z.2 0), r)) (by fun_prop)
  have hI : ∀ {h : Rd d × ℝ → ℝ}, StripBounded h → ∀ r : ℝ,
      Integrable fun y => gauss y * h (z.1 + √r • y, max z.2 0 - r) := by
    intro h hh r
    obtain ⟨M, -, hM⟩ := hh.bound (max z.2 0 - r)
    refine (hB.integrable.abs.mul_const M).mono'
      (hB.cont.mul (hh.cont.comp (by fun_prop))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ le_rfl) (norm_nonneg _)
  unfold duhamel
  rw [← intervalIntegral.integral_sub ((hc hf).intervalIntegrable _ _)
    ((hc hg).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [average, mul_sub]
  exact integral_sub (hI hf r) (hI hg r)

/-- The Duhamel integral of a function with exponential growth in time. -/
theorem abs_duhamel_le {f : Rd d × ℝ → ℝ} {D k : ℝ} (hk : 0 < k) (hD : 0 ≤ D)
    (hf : ∀ z : Rd d × ℝ, 0 ≤ z.2 → |f z| ≤ D * Real.exp (k * z.2)) (z : Rd d × ℝ) :
    |duhamel f z| ≤ D / k * Real.exp (k * max z.2 0) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = max z.2 0 := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ le_max_right _ _
  have hderiv : ∀ r ∈ uIcc 0 t, HasDerivAt
      (fun r : ℝ => -(D / k) * Real.exp (k * (t - r))) (D * Real.exp (k * (t - r))) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => k * (t - r)) (k * -1) r :=
      ((hasDerivAt_id r).const_sub t).const_mul k
    refine (h1.exp.const_mul (-(D / k))).congr_deriv ?_
    field_simp
  have hcont : Continuous fun r : ℝ => D * Real.exp (k * (t - r)) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 t)
  have h := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := t)
    (f := fun r => average gauss f (z.1, t) r)
    (g := fun r => D * Real.exp (k * (t - r))) (μ := volume) ht0
    (Eventually.of_forall fun r hr => by
      have h1 := abs_average_le (g := f) (z := (z.1, t)) (r := r)
        (M := D * Real.exp (k * (t - r))) (gaussianBound_gauss (d := d)) fun x =>
          hf (x, t - r) (sub_nonneg.mpr hr.2)
      rw [integral_abs_gauss, mul_one] at h1
      exact h1) (hcont.intervalIntegrable 0 t)
  rw [hint] at h
  unfold duhamel
  rw [← ht]
  refine h.trans ?_
  have h2 : 0 ≤ D / k := div_nonneg hD hk.le
  rw [sub_self, mul_zero, Real.exp_zero, sub_zero]
  linarith

/-- Existence of a solution of the integral equation for all times. -/
theorem exists_integral_equation {A K M : ℝ} {a u₀ : Rd d → ℝ} {F : ℝ → ℝ}
    (haA : ∀ x, |a x| ≤ A) (hac : Continuous a) (hK : 0 ≤ K) (hF0 : F 0 = 0)
    (hFK : ∀ s s', |F s' - F s| ≤ K * |s' - s|) (hFc : Continuous F)
    (hu₀ : Continuous u₀) (hM : ∀ x, |u₀ x| ≤ M) :
    ∃ u : Rd d × ℝ → ℝ, StripBounded u ∧ StripBounded (fun z => a z.1 * F (u z)) ∧
      (∀ x, u (x, 0) = u₀ x) ∧
      ∀ z : Rd d × ℝ, 0 ≤ z.2 → u z = (∫ y, gauss y * u₀ (z.1 + √z.2 • y))
        + ∫ r in (0 : ℝ)..z.2, average gauss (fun z => a z.1 * F (u z)) z r := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (haA 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * (A * K) + 1 := ⟨_, rfl⟩
  have hAK : 0 ≤ A * K := mul_nonneg hA hK
  have hk0 : 0 < k := by rw [hk]; positivity
  have hAKk : A * K / k ≤ 1 / 2 := by
    rw [div_le_iff₀ hk0, hk]
    linarith
  -- the unknown with its weight
  let E : Rd d × ℝ → ℝ := fun z => Real.exp (k * max z.2 0)
  have hEc : Continuous E := by fun_prop
  have hE0 : ∀ z, 0 < E z := fun z => Real.exp_pos _
  let U : BoundedContinuousFunction (Rd d × ℝ) ℝ → Rd d × ℝ → ℝ := fun v z => E z * v z
  let S : BoundedContinuousFunction (Rd d × ℝ) ℝ → Rd d × ℝ → ℝ :=
    fun v z => a z.1 * F (U v z)
  have hU : ∀ v, StripBounded (U v) := by
    intro v
    refine ⟨hEc.mul v.continuous, fun T => ⟨Real.exp (k * max T 0) * ‖v‖, by positivity,
      fun z hz => ?_⟩⟩
    change |E z * v z| ≤ _
    rw [abs_mul, abs_of_pos (hE0 z)]
    exact mul_le_mul (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (max_le_max hz le_rfl) hk0.le)) (v.norm_coe_le_norm z)
      (abs_nonneg _) (Real.exp_pos _).le
  have hF : ∀ s, |F s| ≤ K * |s| := fun s => by
    have h := hFK 0 s
    rwa [hF0, sub_zero, sub_zero] at h
  have hSstrip : ∀ v, StripBounded (S v) := by
    intro v
    refine ⟨(hac.comp continuous_fst).mul (hFc.comp (hU v).cont), fun T => ?_⟩
    obtain ⟨N, hN0, hN⟩ := (hU v).bound T
    refine ⟨A * (K * N), by positivity, fun z hz => ?_⟩
    change |a z.1 * F (U v z)| ≤ _
    rw [abs_mul]
    exact mul_le_mul (haA _) ((hF _).trans (mul_le_mul_of_nonneg_left (hN z hz) hK))
      (abs_nonneg _) hA
  have hSexp : ∀ v (z : Rd d × ℝ), 0 ≤ z.2 →
      |S v z| ≤ A * K * ‖v‖ * Real.exp (k * z.2) := by
    intro v z hz
    have h1 : E z = Real.exp (k * z.2) := by
      change Real.exp (k * max z.2 0) = _
      rw [max_eq_left hz]
    change |a z.1 * F (U v z)| ≤ _
    rw [abs_mul]
    have h2 : |U v z| ≤ Real.exp (k * z.2) * ‖v‖ := by
      change |E z * v z| ≤ _
      rw [abs_mul, abs_of_pos (hE0 z), h1]
      exact mul_le_mul_of_nonneg_left (v.norm_coe_le_norm z) (Real.exp_pos _).le
    have h3 := mul_le_mul (haA z.1) ((hF (U v z)).trans (mul_le_mul_of_nonneg_left h2 hK))
      (abs_nonneg _) hA
    linarith
  have hSdiff : ∀ v w (z : Rd d × ℝ), 0 ≤ z.2 →
      |S v z - S w z| ≤ A * K * dist v w * Real.exp (k * z.2) := by
    intro v w z hz
    have h1 : E z = Real.exp (k * z.2) := by
      change Real.exp (k * max z.2 0) = _
      rw [max_eq_left hz]
    change |a z.1 * F (U v z) - a z.1 * F (U w z)| ≤ _
    rw [← mul_sub, abs_mul]
    have h2 : |U v z - U w z| ≤ Real.exp (k * z.2) * dist v w := by
      change |E z * v z - E z * w z| ≤ _
      rw [← mul_sub, abs_mul, abs_of_pos (hE0 z), h1]
      have h3 := BoundedContinuousFunction.dist_coe_le_dist (f := v) (g := w) z
      rw [Real.dist_eq] at h3
      exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have h3 := mul_le_mul (haA z.1)
      ((hFK (U w z) (U v z)).trans (mul_le_mul_of_nonneg_left h2 hK))
      (abs_nonneg _) hA
    linarith
  -- the free evolution of the initial datum
  let P : Rd d × ℝ → ℝ := fun z =>
    average gauss (fun w : Rd d × ℝ => u₀ w.1) (z.1, 0) (max z.2 0)
  have hPc : Continuous P :=
    (continuous_average gaussianBound_gauss (stripBounded_space hu₀ hM)).comp
      (g := fun q : (Rd d × ℝ) × ℝ => average gauss (fun w : Rd d × ℝ => u₀ w.1) q.1 q.2)
      (f := fun z : Rd d × ℝ => ((z.1, (0 : ℝ)), max z.2 0)) (by fun_prop)
  have hPb : ∀ z, |P z| ≤ M := by
    intro z
    have h := abs_average_le (g := fun w : Rd d × ℝ => u₀ w.1)
      (z := (z.1, (0 : ℝ))) (r := max z.2 0) (gaussianBound_gauss (d := d)) fun x => hM x
    rw [integral_abs_gauss, mul_one] at h
    exact h
  -- the contraction
  have hEinv : ∀ z, (E z)⁻¹ ≤ 1 := fun z =>
    inv_le_one_of_one_le₀ (Real.one_le_exp (mul_nonneg hk0.le (le_max_right _ _)))
  have hbound : ∀ v z, ‖(E z)⁻¹ * (P z + duhamel (S v) z)‖ ≤ M + A * K * ‖v‖ / k := by
    intro v z
    have h1 := abs_duhamel_le hk0 (by positivity : 0 ≤ A * K * ‖v‖) (hSexp v) z
    have hEi : 0 < (E z)⁻¹ := inv_pos.mpr (hE0 z)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hEi]
    have h2 := mul_le_mul_of_nonneg_left
      ((abs_add_le (P z) (duhamel (S v) z)).trans (add_le_add (hPb z) h1)) hEi.le
    refine h2.trans ?_
    have h3 : (E z)⁻¹ * (A * K * ‖v‖ / k * Real.exp (k * max z.2 0))
        = A * K * ‖v‖ / k := by
      change (E z)⁻¹ * (A * K * ‖v‖ / k * E z) = _
      rw [mul_comm (A * K * ‖v‖ / k), ← mul_assoc, inv_mul_cancel₀ (hE0 z).ne', one_mul]
    rw [mul_add, h3]
    have h4 := mul_le_mul_of_nonneg_right (hEinv z) hM0
    linarith
  let T : BoundedContinuousFunction (Rd d × ℝ) ℝ → BoundedContinuousFunction (Rd d × ℝ) ℝ :=
    fun v => BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => (E z)⁻¹ * (P z + duhamel (S v) z))
      ((hEc.inv₀ fun z => (hE0 z).ne').mul (hPc.add (continuous_duhamel (hSstrip v))))
      (M + A * K * ‖v‖ / k) (hbound v)
  have hTval : ∀ v z, T v z = (E z)⁻¹ * (P z + duhamel (S v) z) := fun v z => rfl
  have hcontr : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun z => ?_
    have h1 := abs_duhamel_le hk0 (by positivity : 0 ≤ A * K * dist v w) (hSdiff v w) z
    rw [duhamel_sub (hSstrip v) (hSstrip w)] at h1
    have hEi : 0 < (E z)⁻¹ := inv_pos.mpr (hE0 z)
    have h2 : T v z - T w z = (E z)⁻¹ * (duhamel (S v) z - duhamel (S w) z) := by
      rw [hTval, hTval]
      ring
    rw [Real.dist_eq, h2, abs_mul, abs_of_pos hEi]
    refine (mul_le_mul_of_nonneg_left h1 hEi.le).trans ?_
    have h3 : (E z)⁻¹ * (A * K * dist v w / k * Real.exp (k * max z.2 0))
        = A * K / k * dist v w := by
      change (E z)⁻¹ * (A * K * dist v w / k * E z) = _
      have h4 := (hE0 z).ne'
      field_simp
    rw [h3]
    have h5 := mul_le_mul_of_nonneg_right hAKk (dist_nonneg (x := v) (y := w))
    simpa using h5
  -- the fixed point
  obtain ⟨v, hv⟩ : ∃ v, T v = v := ⟨_, hcontr.fixedPoint_isFixedPt⟩
  have hfix : ∀ z, U v z = P z + duhamel (S v) z := by
    intro z
    have h1 : v z = (E z)⁻¹ * (P z + duhamel (S v) z) := by
      rw [← hTval, hv]
    change E z * v z = _
    rw [h1, ← mul_assoc, mul_inv_cancel₀ (hE0 z).ne', one_mul]
  have heq : ∀ z : Rd d × ℝ, 0 ≤ z.2 → U v z = (∫ y, gauss y * u₀ (z.1 + √z.2 • y))
      + ∫ r in (0 : ℝ)..z.2, average gauss (S v) z r := by
    intro z hz
    rw [hfix]
    simp only [P, duhamel, average, max_eq_left hz]
  refine ⟨U v, hU v, hSstrip v, fun x => ?_, heq⟩
  rw [heq (x, 0) le_rfl]
  simp [integral_mul_const, integral_gauss]

end OpenProblems.QEDM094

/-!
# Global solutions for small data when `p > 1 + 1/d`

For small `ε` the datum `ε u₀` lies below the global supersolution.  The mild
solution of the truncated equation is a classical solution, and it stays between
zero and the supersolution.  It is therefore a global solution of the original
equation.
-/

open MeasureTheory Set Filter Topology

namespace OpenProblems.QEDM094

/-- A smooth periodic function is bounded and Lipschitz. -/
theorem exists_boundedLipschitz {n : ℕ} {a : Rd (n + 1) → ℝ}
    (ha : ∀ m : ℕ, ContDiff ℝ m a)
    (hper : ∀ x (i : Fin (n + 1)), a (x + Pi.single i (1 : ℝ)) = a x) :
    ∃ A : ℝ, BoundedLipschitz A a := by
  have ha1 : ContDiff ℝ 1 a := by exact_mod_cast ha 1
  obtain ⟨A, hA0, hA⟩ := exists_bound_of_periodic (ha 0).continuous hper
  have hfper : ∀ x (i : Fin (n + 1)),
      ‖fderiv ℝ a (x + Pi.single i (1 : ℝ))‖ = ‖fderiv ℝ a x‖ := by
    intro x i
    have h : (fun y => a (y + Pi.single i (1 : ℝ))) = a := funext fun y => hper y i
    rw [← fderiv_comp_add_right, h]
  obtain ⟨D, hD0, hD⟩ := exists_bound_of_periodic
    (ha1.continuous_fderiv one_ne_zero).norm hfper
  refine ⟨A + D, fun x => (hA x).trans (le_add_of_nonneg_right hD0), fun x x' => ?_,
    (ha 0).continuous⟩
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := a) (C := D)
    (fun y _ => ha1.differentiable one_ne_zero y)
    (fun y _ => (le_abs_self _).trans (hD y)) (mem_univ x) (mem_univ x')
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact le_add_of_nonneg_left hA0

/-- For small `ε` the datum `ε u₀` lies below a positive continuous function. -/
theorem exists_small_datum {d : ℕ} {u₀ g : Rd d → ℝ} (hu₀ : AdmissibleDatum d u₀)
    (hg : Continuous g) (hgpos : ∀ x, 0 < g x) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ x, ε * u₀ x ≤ g x := by
  obtain ⟨hc, hsupp, h0, x₀, hx₀⟩ := hu₀
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨x₁, -, hx₁⟩ := IsCompact.exists_isMinOn hsupp
    ⟨x₀, subset_tsupport _ hx₀⟩ hg.continuousOn
  refine ⟨g x₁ / (M + 1), div_pos (hgpos x₁) (by positivity), fun ε hε hεε₀ x => ?_⟩
  by_cases hx : x ∈ tsupport u₀
  · rw [lt_div_iff₀ (by positivity)] at hεε₀
    have h1 : u₀ x ≤ M := (le_abs_self _).trans (hM x)
    have h2 := mul_le_mul_of_nonneg_left h1 hε.le
    have h3 : g x₁ ≤ g x := hx₁ hx
    linarith
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    exact (hgpos x).le

/-- For `p > 1 + 1/d` small multiples of every datum have a global solution. -/
theorem exists_isGlobalSolution {d : ℕ} (hd : 1 ≤ d) {a : Rd d → ℝ}
    (ha : AdmissibleWeight d a) {p : ℝ} (hp : 1 + 1 / (d : ℝ) < p) {u₀ : Rd d → ℝ}
    (hu₀ : AdmissibleDatum d u₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ u : Rd d × ℝ → ℝ, IsGlobalSolution d a p (fun x => ε * u₀ x) u := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨hasm, haper, hamean, hane⟩ := ha
  have hp1 : 1 < p := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hp
  -- the supersolution
  obtain ⟨φ, -, -, B, -, hB, hφ, -, hφB, -, hgφ, -, -, hPφ, -⟩ :=
    exists_correctors p hasm haper hamean hane
  obtain ⟨ubar, M, hbar⟩ := exists_supersolution hd hp hB hφ hφB hgφ hPφ
  have hM : 0 ≤ M := by
    obtain ⟨-, h1, h2, -⟩ := hbar (0, 0) le_rfl
    linarith
  have hbarc : Continuous fun x : Rd (n + 1) => ubar (x, 0) :=
    continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g := ubar) (f := fun x : Rd (n + 1) => (x, (0 : ℝ)))
        (hbar (x, 0) le_rfl).1.continuousAt (by fun_prop)
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_small_datum hu₀ hbarc fun x =>
    (hbar (x, 0) le_rfl).2.1
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ => ?_⟩
  obtain ⟨hu₀c, hu₀s, hu₀0, -⟩ := hu₀
  obtain ⟨N, hN⟩ := hu₀s.exists_bound_of_continuous hu₀c
  -- the mild solution of the truncated equation
  obtain ⟨A, hA⟩ := exists_boundedLipschitz hasm haper
  have hK : 0 ≤ p * M ^ (p - 1) :=
    mul_nonneg (zero_le_one.trans hp1.le) (Real.rpow_nonneg hM _)
  have hlip : ∀ s s' : ℝ, |truncatedPower p M s' - truncatedPower p M s|
      ≤ p * M ^ (p - 1) * |s' - s| := fun s s' => abs_truncatedPower_sub_le hp1 hM s' s
  have hFc : Continuous (truncatedPower p M) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_truncatedPower hp1 M s).continuousAt
  have hF0 : truncatedPower p M 0 = 0 := intervalIntegral.integral_same
  have hdata : ∀ x, |ε * u₀ x| ≤ ε * N := fun x => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (hN x) hε.le
  have hdatac : Continuous fun x => ε * u₀ x := continuous_const.mul hu₀c
  obtain ⟨u, hu, hf, hinit, heq⟩ := exists_integral_equation hA.bound hA.cont hK hF0
    hlip hFc hdatac hdata
  have hrep := represents_of_integral_equation hdatac hdata hf heq
  -- it is a classical solution
  obtain ⟨θ, L, hθ, hθ1, hL, hhol⟩ := exists_holder_truncatedSlope hp1 hM
  obtain ⟨hC2, hpde⟩ := contDiffOn_of_mild hA (hasDerivAt_truncatedPower hp1 M)
    (continuous_truncatedSlope hp1 M) hK hlip hL hθ hθ1 hhol hu.tame hrep
  -- it stays below the supersolution
  have hbounds : ∀ z : Rd (n + 1) × ℝ, 0 ≤ z.2 → 0 ≤ u z ∧ u z ≤ ubar z := by
    intro z hz
    obtain ⟨R, -, hR⟩ := hu.bound z.2
    refine truncated_solution_bounds (T := z.2) hp1 hM hA.bound hC2
      hu.cont.continuousOn (fun y _ hy => hR y hy) hbar (fun x => ?_) (fun x => ?_)
      (fun y hy => ?_) hz le_rfl
    · rw [hinit]
      exact mul_nonneg hε.le (hu₀0 x)
    · rw [hinit]
      exact hsmall ε hε hεε₀ x
    · unfold heatOp
      rw [hpde y hy]
      ring
  have huM : ∀ z : Rd (n + 1) × ℝ, 0 ≤ z.2 → u z ≤ M := fun z hz =>
    (hbounds z hz).2.trans (hbar z hz).2.2.1
  refine ⟨u, hC2, hu.cont.continuousOn, hinit, fun z hz => (hbounds z hz).1,
    fun T => ⟨M, fun z hz _ => ?_⟩, fun z hz => ?_⟩
  · rw [abs_of_nonneg (hbounds z hz).1]
    exact huM z hz
  · rw [hpde z hz, truncatedPower_eq hp1 (hbounds z (le_of_lt hz)).1
      (huM z (le_of_lt hz))]

end OpenProblems.QEDM094

/-!
# The critical exponent

Both parts of the claim: no global solutions for `1 < p ≤ 1 + 1/d`, and global
solutions for small multiples of every datum for `p > 1 + 1/d`.
-/

open OpenProblems.QEDM094 in
/-- The critical exponent for a periodic weight with mean zero is `1 + 1/d`. -/
theorem solution : OpenProblems.QEDM094.Claim := fun _ hd _ ha _ hp =>
  ⟨fun hpd _ hu₀ u => not_isGlobalSolution hd ha hp hpd hu₀ u,
    fun hpd _ hu₀ => exists_isGlobalSolution hd ha hpd hu₀⟩
