-- Prove2me | solution 1 for LeblSCV.BallPolydisc.cartan_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T01:15:58.652372+00:00
-- url     : https://prove2.me/submissions/57851433-83a5-4e8d-96c6-db4ad6f633c1

import Mathlib
import Theorems.hex_49.hex_bf.Thm_LeblSCV_Holomorphic_identity_theorem
open Set Metric Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma flat_dist {a x y : E} {R D : ℝ} (hR : 0 < R) (hD : 0 < D) {r : ℝ}
    (hr : 0 < r) (small : 2*r ≤ R) (tiny : 16*D*r ≤ R^2) {m : ℕ} {g : E → E}
    (hd : DifferentiableOn ℂ g (ball a R)) (der : HasFDerivAt g (0 : E →L[ℂ] E) a)
    (bounded : MapsTo g (ball a R) (closedBall (g a) (m*D)))
    (hx : x ∈ ball a (r/2)) (hy : y ∈ ball a (r/2)) : dist (g y) (g x) ≤ (m/2 : ℝ) * dist y x := by
  have quad (z : E) (hz : dist z a < 2*r) : dist (g z) (g a) ≤ m*D*(2*r/R)^2 := by
    have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hd bounded (by simpa using der.isLittleO.norm_right) (mem_ball.mpr (hz.trans_le small))
    exact h.trans (by gcongr)
  have sub : ball x r ⊆ ball a (2*r) := by intro z hz; exact (dist_triangle z x a).trans_lt (by have := mem_ball.mp hx; have := mem_ball.mp hz; linarith)
  have bound : MapsTo g (ball x r) (closedBall (g x) (2*(m*D*(2*r/R)^2))) := by
    intro z hz; apply (dist_triangle_right ..).trans; have hh := quad _ (sub hz); have hh' := quad x (by have := mem_ball.mp hx; linarith); linarith
  have yx : y ∈ ball x r := (dist_triangle_right ..).trans_lt (by have := mem_ball.mp hx; have := mem_ball.mp hy; linarith)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd.mono (sub.trans (ball_subset_ball small))) bound yx
  apply h.trans; apply mul_le_mul_of_nonneg_right _ dist_nonneg
  have minor := mul_le_mul_of_nonneg_left tiny (show 0 ≤ (m:ℝ)*r by positivity)
  calc
    2 * (m * D * (2*r/R)^2) / r = ((m:ℝ) * (16*D*r)) / (2*R^2) := by field_simp; ring
    _ ≤ ((m:ℝ) * R^2) / (2*R^2) := by gcongr
    _ = m/2 := by field_simp
private lemma fixed_near {U : Set E} (ho : IsOpen U) (hb : Bornology.IsBounded U) {a : E} (ha : a ∈ U) {f : E → E} (hf : DifferentiableOn ℂ f U) (maps : MapsTo f U U) (fix : f a = a) (der : HasFDerivAt f (ContinuousLinearMap.id ℂ E) a) : f =ᶠ[𝓝 a] id := by
  classical
  obtain ⟨D,hD,diam⟩ := (Metric.isBounded_iff_exists_ge 1).mp hb
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  let r := min (R/2) (R^2/(16*D))
  have dp : 0 < D := by linarith
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have small : 2*r ≤ R := by have := min_le_left (R/2) (R^2/(16*D)); dsimp [r]; linarith
  have tiny : 16*D*r ≤ R^2 := by have h := (le_div_iff₀ (show 0 < 16*D by positivity)).mp (min_le_right (R/2) (R^2/(16*D))); simpa [r,mul_comm] using h
  let g (m : ℕ) (z : E) := ∑ k ∈ Finset.range m, (f^[k] z - z)
  have ga (m) : g m a = 0 := by apply Finset.sum_eq_zero; intro k _; exact sub_eq_zero.mpr ((show Function.IsFixedPt f a from fix).iterate k)
  have gd (m) : DifferentiableOn ℂ (g m) (ball a R) := by apply DifferentiableOn.fun_sum; intro k hk; exact ((hf.iterate maps k).sub differentiableOn_id).mono sub
  have gz (m : ℕ) : HasFDerivAt (g m) (0 : E →L[ℂ] E) a := by
    have each (k : ℕ) : HasFDerivAt (fun z => f^[k] z - z) (0 : E →L[ℂ] E) a := by simpa [Pi.sub_def,← ContinuousLinearMap.one_def] using (der.iterate fix k).sub (hasFDerivAt_id (𝕜:=ℂ) a)
    simpa only [g, Finset.sum_const_zero] using HasFDerivAt.fun_sum (fun k (_ : k ∈ Finset.range m) => each k)
  have bound (m) : MapsTo (g m) (ball a R) (closedBall (g m a) (m*D)) := by
    intro z hz; rw [ga,mem_closedBall,dist_zero_right]; calc
      _ ≤ ∑ k ∈ Finset.range m, ‖f^[k] z - z‖ := norm_sum_le ..
      _ ≤ ∑ _k ∈ Finset.range m, D := Finset.sum_le_sum (fun k _ => by simpa [dist_eq_norm] using diam (maps.iterate k (sub hz)) (sub hz))
      _ = _ := by simp
  have tel (m : ℕ) (z : E) : g m (f z) - g m z = f^[m] z - z - m • (f z - z) := by
    induction m with
    | zero => simp [g]
    | succ m ih => simp only [g,Finset.sum_range_succ,Function.iterate_succ_apply,succ_nsmul] at *; abel_nf at *; linear_combination (norm := abel) ih
  have hx := ball_mem_nhds a (show 0 < r/2 by positivity)
  have fx : ∀ᶠ x in 𝓝 a, f x ∈ ball a (r/2) := der.continuousAt.tendsto (by simpa only [fix] using hx : ball a (r/2) ∈ 𝓝 (f a))
  filter_upwards [hx,fx,ho.mem_nhds ha] with z hz hfz zu
  change f z = z; by_contra hn
  have pos := dist_pos.mpr hn
  obtain ⟨m,hm⟩ := exists_nat_gt (2*D/(dist (f z) z)); have large := (div_lt_iff₀ pos).mp hm
  have lip := flat_dist hR dp hr small tiny (gd m) (gz m) (bound m) hz hfz
  have sumid : m • (f z - z) = (f^[m] z - z) - (g m (f z) - g m z) := by rw [tel]; abel
  have hnorm := norm_sub_le (f^[m] z - z) (g m (f z) - g m z); rw [← sumid,← Nat.cast_smul_eq_nsmul ℂ,norm_smul,Complex.norm_natCast] at hnorm
  simp only [← dist_eq_norm] at hnorm
  linarith [diam (maps.iterate m zu) zu]

private lemma hol_of_diff {n : ℕ} {U : Set (Fin n → ℂ)} (ho : IsOpen U) {h : (Fin n → ℂ) → ℂ} (hd : DifferentiableOn ℂ h U) : LeblSCV.Holomorphic.IsHolomorphicOn h U := by
  classical
  constructor
  · intro p hp; have ct := (hd.differentiableAt (ho.mem_nhds hp)).continuousAt.norm
    let N := {z | ‖h z‖ < ‖h p‖ + 1}; refine ⟨N,ct (Iio_mem_nhds (by linarith)),‖h p‖+1,fun z hz => hz.1.le⟩
  · intro z hz k
    have d : Differentiable ℂ (fun ξ : ℂ => Function.update z k (z k + ξ)) := by
      apply differentiable_pi.mpr; intro j; by_cases eq : j=k <;> simp [Function.update,eq] <;> fun_prop
    apply DifferentiableAt.comp (x := (0:ℂ)) _ (d _); simpa using hd.differentiableAt (ho.mem_nhds hz)

theorem solution {n : ℕ} (U : Set (Fin n → ℂ)) (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U) (a : Fin n → ℂ) (ha : a ∈ U) (f : (Fin n → ℂ) → (Fin n → ℂ)) (hf : DifferentiableOn ℂ f U) (hfU : Set.MapsTo f U U) (hfa : f a = a) (hDf : fderiv ℂ f a = ContinuousLinearMap.id ℂ (Fin n → ℂ)) : ∀ z ∈ U, f z = z := by
  have der := (hf.differentiableAt (hUo.mem_nhds ha)).hasFDerivAt
  rw [hDf] at der
  have near := fixed_near hUo hUb ha hf hfU hfa der
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near (hUo.mem_nhds ha))
  intro z hz; ext i; apply sub_eq_zero.mp
  apply LeblSCV.Holomorphic.identity_theorem hUo hUc (f := fun z => f z i - z i) (hol_of_diff hUo ?_) isOpen_ball (nonempty_ball.mpr hr) (fun x hx => (sub hx).2) _ z hz
  · exact ((differentiable_apply i).comp_differentiableOn hf).sub (differentiable_apply i).differentiableOn
  · intro x hx; change f x i - x i = 0; rw [show f x = x from (sub hx).1,sub_self]
