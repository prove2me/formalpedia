-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lyapunovA4_of_cqlf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:00:42.822156+00:00
-- url     : https://prove2.me/submissions/fefdb812-0594-4716-8713-38779725e2f5

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_9c.hex_cb.Def_GPhNGIDiffusion_EMError_Diffusion
import Definitions.hex_08.hex_b5.Def_GPhNGIDiffusion_EMError_Lyapunov


-- ===== A_Cutoff =====

open GPhNGIDiffusion.EMError Filter Topology

namespace LyapB

/-- gluing two functions with the same derivative at the junction -/
lemma hasDerivAt_ite_le {f g : ℝ → ℝ} {a f' : ℝ} (hf : HasDerivAt f f' a) (hg : HasDerivAt g f' a)
    (heq : f a = g a) : HasDerivAt (fun z => if a ≤ z then f z else g z) f' a := by
  have h1 : HasDerivWithinAt (fun z => if a ≤ z then f z else g z) f' (Set.Ici a) a := by
    apply hf.hasDerivWithinAt.congr
    · intro z hz; simp [Set.mem_Ici.mp hz]
    · simp
  have h2 : HasDerivWithinAt (fun z => if a ≤ z then f z else g z) f' (Set.Iic a) a := by
    apply hg.hasDerivWithinAt.congr
    · intro z hz
      rcases eq_or_lt_of_le (Set.mem_Iic.mp hz) with h | h
      · subst h; simp [heq]
      · simp [not_le.mpr h]
    · simp [heq]
  have := h2.union h1
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at this

noncomputable def P0 (z : ℝ) : ℝ := -(1 / 2) * z ^ 4 - z ^ 3 + z
noncomputable def P1 (z : ℝ) : ℝ := -2 * z ^ 3 - 3 * z ^ 2 + 1
noncomputable def P2 (z : ℝ) : ℝ := -6 * z ^ 2 - 6 * z

lemma hasDerivAt_P0 (z : ℝ) : HasDerivAt P0 (P1 z) z := by
  have := (((hasDerivAt_pow 4 z).const_mul (-(1/2 : ℝ))).sub (hasDerivAt_pow 3 z)).add (hasDerivAt_id z)
  have e1 : P0 = fun z => -(1/2 : ℝ) * z ^ 4 - z ^ 3 + id z := by funext w; simp [P0]
  rw [e1]; exact this.congr_deriv (by unfold P1; simp; ring)

lemma hasDerivAt_P1 (z : ℝ) : HasDerivAt P1 (P2 z) z := by
  have := (((hasDerivAt_pow 3 z).const_mul (-2 : ℝ)).sub ((hasDerivAt_pow 2 z).const_mul 3)).add_const (1:ℝ)
  have e1 : P1 = fun z => -2 * z ^ 3 - 3 * z ^ 2 + (1:ℝ) := by funext w; simp [P1]
  rw [e1]; exact this.congr_deriv (by unfold P2; simp; ring)

/-- first derivative of the cutoff -/
noncomputable def cut1 (z : ℝ) : ℝ := if 0 ≤ z then 1 else if z ≤ -1 then 0 else P1 z
/-- second derivative of the cutoff -/
noncomputable def cut2 (z : ℝ) : ℝ := if 0 ≤ z then 0 else if z ≤ -1 then 0 else P2 z

lemma cutoff_eq (z : ℝ) : cutoff z = if 0 ≤ z then z else if z ≤ -1 then -1 / 2 else P0 z := by
  unfold cutoff P0; rfl

/-- generic: a function given by three polynomial-like pieces -/
lemma hasDerivAt_three {F F' : ℝ → ℝ} {A B C A' B' C' : ℝ → ℝ}
    (hF : ∀ z, F z = if 0 ≤ z then A z else if z ≤ -1 then B z else C z)
    (hF' : ∀ z, F' z = if 0 ≤ z then A' z else if z ≤ -1 then B' z else C' z)
    (hA : ∀ z, HasDerivAt A (A' z) z) (hB : ∀ z, HasDerivAt B (B' z) z)
    (hC : ∀ z, HasDerivAt C (C' z) z)
    (h0 : A 0 = C 0) (h0' : A' 0 = C' 0) (h1 : B (-1) = C (-1)) (h1' : B' (-1) = C' (-1)) (z : ℝ) :
    HasDerivAt F (F' z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rcases lt_trichotomy z (-1) with hz1 | rfl | hz1
    · -- B region
      have hev : F =ᶠ[𝓝 z] B := by
        filter_upwards [Iio_mem_nhds hz1] with w hw
        rw [hF]; simp [not_le.mpr (by linarith [show w < -1 from hw] : w < 0), le_of_lt (show w < -1 from hw)]
      rw [hF']; simp [not_le.mpr hz, le_of_lt hz1]
      exact (hB z).congr_of_eventuallyEq hev
    · -- junction at -1: F = if -1 ≤ w then C w else B w near -1
      have hev : F =ᶠ[𝓝 (-1)] (fun w => if -1 ≤ w then C w else B w) := by
        filter_upwards [Iio_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
        rw [hF]; simp only [not_le.mpr (show w < 0 from hw), if_false]
        by_cases hw1 : w ≤ -1
        · rcases eq_or_lt_of_le hw1 with h | h
          · subst h; simp [h1]
          · simp [hw1, not_le.mpr h]
        · simp [hw1, le_of_lt (not_le.mp hw1)]
      rw [hF']; simp only [show ¬ (0:ℝ) ≤ -1 by norm_num, le_refl, if_true, if_false]
      have hC' : HasDerivAt C (B' (-1)) (-1) := by rw [h1']; exact hC (-1)
      exact (hasDerivAt_ite_le hC' (hB (-1)) h1.symm).congr_of_eventuallyEq hev
    · -- C region
      have hev : F =ᶠ[𝓝 z] C := by
        filter_upwards [Ioo_mem_nhds hz1 hz] with w hw
        rw [hF]; simp [not_le.mpr hw.2, not_le.mpr hw.1]
      rw [hF']; simp [not_le.mpr hz, not_le.mpr hz1]
      exact (hC z).congr_of_eventuallyEq hev
  · have hev : F =ᶠ[𝓝 0] (fun w => if 0 ≤ w then A w else C w) := by
      filter_upwards [Ioi_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with w hw
      rw [hF]
      by_cases hw0 : 0 ≤ w
      · simp [hw0]
      · simp [hw0, not_le.mpr (show (-1:ℝ) < w from hw)]
    rw [hF']; simp only [le_refl, if_true]
    have hC' : HasDerivAt C (A' 0) 0 := by rw [h0']; exact hC 0
    exact (hasDerivAt_ite_le (hA 0) hC' h0).congr_of_eventuallyEq hev
  · have hev : F =ᶠ[𝓝 z] A := by
      filter_upwards [Ioi_mem_nhds hz] with w hw
      rw [hF]; simp [le_of_lt (show 0 < w from hw)]
    rw [hF']; simp [le_of_lt hz]
    exact (hA z).congr_of_eventuallyEq hev

lemma hasDerivAt_cutoff (z : ℝ) : HasDerivAt cutoff (cut1 z) z :=
  hasDerivAt_three (A := id) (B := fun _ => -1/2) (C := P0) (A' := fun _ => 1) (B' := fun _ => 0)
    (C' := P1) cutoff_eq (fun z => by unfold cut1; rfl) (fun z => hasDerivAt_id z)
    (fun z => hasDerivAt_const z _) hasDerivAt_P0 (by simp [P0]) (by simp [P1])
    (by norm_num [P0]) (by norm_num [P1]) z

lemma hasDerivAt_cut1 (z : ℝ) : HasDerivAt cut1 (cut2 z) z :=
  hasDerivAt_three (A := fun _ => 1) (B := fun _ => 0) (C := P1) (A' := fun _ => 0) (B' := fun _ => 0)
    (C' := P2) (fun z => by unfold cut1; rfl) (fun z => by unfold cut2; rfl)
    (fun z => hasDerivAt_const z _) (fun z => hasDerivAt_const z _) hasDerivAt_P1 (by simp [P1])
    (by simp [P2]) (by norm_num [P1]) (by norm_num [P2]) z

lemma cut2_eq (z : ℝ) : cut2 z = max 0 (-6 * z * (z + 1)) := by
  unfold cut2 P2
  split_ifs with h0 h1
  · symm; apply max_eq_left; nlinarith
  · symm; apply max_eq_left; nlinarith
  · push_neg at h0 h1; rw [max_eq_right (by nlinarith)]; ring

lemma continuous_cut2 : Continuous cut2 := by
  have : cut2 = fun z => max 0 (-6 * z * (z + 1)) := funext cut2_eq
  rw [this]; fun_prop

lemma contDiff_cutoff : ContDiff ℝ 2 cutoff := by
  have hd1 : deriv cutoff = cut1 := funext fun z => (hasDerivAt_cutoff z).deriv
  have hd2 : deriv cut1 = cut2 := funext fun z => (hasDerivAt_cut1 z).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun z => (hasDerivAt_cutoff z).differentiableAt, by simp, ?_⟩
  rw [hd1, show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun z => (hasDerivAt_cut1 z).differentiableAt, by simp, ?_⟩
  rw [hd2]; exact contDiff_zero.mpr continuous_cut2

lemma cut1_nonneg (z : ℝ) : 0 ≤ cut1 z := by
  unfold cut1 P1; split_ifs with h0 h1 <;> try norm_num
  push_neg at h0 h1; nlinarith [mul_nonneg (sq_nonneg (1 + z)) (by linarith : (0:ℝ) ≤ 1 - 2 * z)]

lemma cut1_le_one (z : ℝ) : cut1 z ≤ 1 := by
  unfold cut1 P1; split_ifs with h0 h1 <;> try norm_num
  push_neg at h0 h1; nlinarith [mul_nonneg (sq_nonneg z) (by linarith : (0:ℝ) ≤ 2 * z + 3)]

lemma cut2_nonneg (z : ℝ) : 0 ≤ cut2 z := by rw [cut2_eq]; exact le_max_left _ _

lemma cut2_le (z : ℝ) : cut2 z ≤ 2 := by
  rw [cut2_eq]; apply max_le (by norm_num); nlinarith [sq_nonneg (2 * z + 1)]

lemma abs_cutoff_le (z : ℝ) : |cutoff z| ≤ |z| + 1 := by
  rw [cutoff_eq]; unfold P0; split_ifs with h0 h1
  · linarith [abs_nonneg z]
  · rw [abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]; linarith [abs_nonneg z]
  · push_neg at h0 h1
    rw [abs_of_neg h0, abs_le]; constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z^2)]

/-- `cutoff z = z` for `z ≥ 0` -/
lemma cutoff_of_nonneg {z : ℝ} (h : 0 ≤ z) : cutoff z = z := by rw [cutoff_eq]; simp [h]
lemma cutoff_of_le {z : ℝ} (h : z ≤ -1) : cutoff z = -1/2 := by
  rw [cutoff_eq]; simp [h, not_le.mpr (by linarith : z < 0)]
lemma cut1_of_nonneg {z : ℝ} (h : 0 ≤ z) : cut1 z = 1 := by unfold cut1; simp [h]
lemma cut1_of_le {z : ℝ} (h : z ≤ -1) : cut1 z = 0 := by
  unfold cut1; simp [h, not_le.mpr (by linarith : z < 0)]
lemma cut2_of_nonneg {z : ℝ} (h : 0 ≤ z) : cut2 z = 0 := by unfold cut2; simp [h]
lemma cut2_of_le {z : ℝ} (h : z ≤ -1) : cut2 z = 0 := by
  unfold cut2; simp [h, not_le.mpr (by linarith : z < 0)]

end LyapB


-- ===== B_Setup =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def eV (d : ℕ) : E d := WithLp.toLp 2 (fun _ => 1)
noncomputable def pV (M : Model d) : E d := WithLp.toLp 2 M.p
noncomputable def sF (y : E d) : ℝ := ⟪eV d, y⟫
noncomputable def uF (M : Model d) (y : E d) : E d := y - cutoff (sF y) • pV M
noncomputable def QL (Q : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q

noncomputable def Vf (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 : ℝ) (y : E d) : ℝ :=
  sF y ^ 2 + κ * ⟪uF M y, QL Q (uF M y)⟫ + c2

lemma sF_eq (y : E d) : sF y = ∑ i, y i := by
  simp [sF, eV, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

lemma lyapunovA4_eq (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 : ℝ) :
    lyapunovA4 M Q κ c2 = Vf M Q κ c2 := by
  funext y
  simp only [lyapunovA4, Vf, ← sF_eq, uF, QL, pV]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_toLp,
    star_trivial]
  rw [dotProduct_comm]

lemma sF_add (y z : E d) : sF (y + z) = sF y + sF z := by simp [sF, inner_add_right]
lemma sF_smul (a : ℝ) (y : E d) : sF (a • y) = a * sF y := by simp [sF, inner_smul_right]
lemma sF_sub (y z : E d) : sF (y - z) = sF y - sF z := by simp [sF, inner_sub_right]
lemma sF_pV (M : Model d) : sF (pV M) = 1 := by rw [sF_eq]; simpa [pV] using M.hp_sum
lemma abs_sF_le (y : E d) : |sF y| ≤ ‖eV d‖ * ‖y‖ := abs_real_inner_le_norm _ _

end LyapB


-- ===== C_Deriv =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ) (κ c2 : ℝ)

noncomputable def duF (y v : E d) : E d := v - (cut1 (sF y) * sF v) • pV M
noncomputable def dduF (y w v : E d) : E d := -(cut2 (sF y) * sF w * sF v) • pV M

noncomputable def Dform (y v : E d) : ℝ :=
  2 * sF y * sF v + κ * (⟪duF M y v, QL Q (uF M y)⟫ + ⟪uF M y, QL Q (duF M y v)⟫)

noncomputable def D2form (y w v : E d) : ℝ :=
  2 * sF w * sF v + κ * (⟪duF M y v, QL Q (duF M y w)⟫ + ⟪dduF M y w v, QL Q (uF M y)⟫ +
    (⟪uF M y, QL Q (dduF M y w v)⟫ + ⟪duF M y w, QL Q (duF M y v)⟫))

lemma contDiff_sF : ContDiff ℝ 2 (sF (d := d)) := by
  have : (sF (d := d)) = fun y => innerSL ℝ (eV d) y := by funext y; simp [sF]
  rw [this]; exact (innerSL ℝ (eV d)).contDiff

lemma contDiff_Vf : ContDiff ℝ 2 (Vf M Q κ c2) := by
  have hs := contDiff_sF (d := d)
  have hc : ContDiff ℝ 2 (fun y : E d => cutoff (sF y)) := contDiff_cutoff.comp hs
  have hu : ContDiff ℝ 2 (uF M) := contDiff_id.sub (hc.smul contDiff_const)
  have hq : ContDiff ℝ 2 (fun y => QL Q (uF M y)) := (QL Q).contDiff.comp hu
  unfold Vf
  exact ((hs.pow 2).add (contDiff_const.mul (hu.inner ℝ hq))).add contDiff_const

lemma hasDerivAt_sF_line (y v : E d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => sF (y + t • v)) (sF v) t := by
  have : (fun t : ℝ => sF (y + t • v)) = fun t => sF y + t * sF v := by
    funext t; rw [sF_add, sF_smul]
  rw [this]; simpa using ((hasDerivAt_id t).mul_const (sF v)).const_add (sF y)

lemma hasDerivAt_uF_line (y v : E d) :
    HasDerivAt (fun t : ℝ => uF M (y + t • v)) (duF M y v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have h2 : HasDerivAt (fun t : ℝ => cutoff (sF (y + t • v))) (cut1 (sF y) * sF v) 0 := by
    have := (hasDerivAt_cutoff (sF (y + (0:ℝ) • v))).comp (0:ℝ) (hasDerivAt_sF_line y v 0)
    simp only [zero_smul, add_zero] at this
    exact this
  have := h1.sub (h2.smul_const (pV M))
  exact this

lemma hasDerivAt_V_line (y v : E d) :
    HasDerivAt (fun t : ℝ => Vf M Q κ c2 (y + t • v)) (Dform M Q κ y v) 0 := by
  have hu := hasDerivAt_uF_line M y v
  have hq : HasDerivAt (fun t : ℝ => QL Q (uF M (y + t • v))) (QL Q (duF M y v)) 0 :=
    (QL Q).hasFDerivAt.comp_hasDerivAt 0 hu
  have hi := hu.inner ℝ hq
  have hs := (hasDerivAt_sF_line y v 0).pow 2
  have := (hs.add (hi.const_mul κ)).add_const c2
  refine this.congr_deriv ?_
  simp only [zero_smul, add_zero]; unfold Dform; push_cast; ring

lemma differentiable_Vf : Differentiable ℝ (Vf M Q κ c2) :=
  (contDiff_Vf M Q κ c2).differentiable (by norm_num)

lemma fderiv_Vf (y v : E d) : fderiv ℝ (Vf M Q κ c2) y v = Dform M Q κ y v := by
  have h1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have h2 : HasFDerivAt (Vf M Q κ c2) (fderiv ℝ (Vf M Q κ c2) (y + (0:ℝ) • v)) (y + (0:ℝ) • v) :=
    (differentiable_Vf M Q κ c2 _).hasFDerivAt
  have := h2.comp_hasDerivAt (0:ℝ) h1
  simp only [zero_smul, add_zero] at this
  exact this.unique (hasDerivAt_V_line M Q κ c2 y v)

lemma hasDerivAt_duF_line (y w v : E d) :
    HasDerivAt (fun t : ℝ => duF M (y + t • w) v) (dduF M y w v) 0 := by
  have h2 : HasDerivAt (fun t : ℝ => cut1 (sF (y + t • w))) (cut2 (sF y) * sF w) 0 := by
    have := (hasDerivAt_cut1 (sF (y + (0:ℝ) • w))).comp (0:ℝ) (hasDerivAt_sF_line y w 0)
    simp only [zero_smul, add_zero] at this
    exact this
  have := ((h2.mul_const (sF v)).smul_const (pV M)).const_sub v
  refine this.congr_deriv ?_
  unfold dduF; rw [neg_smul]

lemma hasDerivAt_D_line (y w v : E d) :
    HasDerivAt (fun t : ℝ => Dform M Q κ (y + t • w) v) (D2form M Q κ y w v) 0 := by
  have hu := hasDerivAt_uF_line M y w
  have hd := hasDerivAt_duF_line M y w v
  have hqu : HasDerivAt (fun t : ℝ => QL Q (uF M (y + t • w))) (QL Q (duF M y w)) 0 :=
    (QL Q).hasFDerivAt.comp_hasDerivAt 0 hu
  have hqd : HasDerivAt (fun t : ℝ => QL Q (duF M (y + t • w) v)) (QL Q (dduF M y w v)) 0 :=
    (QL Q).hasFDerivAt.comp_hasDerivAt 0 hd
  have h1 := hd.inner ℝ hqu
  have h2 := hu.inner ℝ hqd
  have hs := ((hasDerivAt_sF_line y w 0).const_mul 2).mul_const (sF v)
  have := hs.add ((h1.add h2).const_mul κ)
  have heq : (fun t : ℝ => Dform M Q κ (y + t • w) v) = fun t =>
      2 * sF (y + t • w) * sF v + κ * (⟪duF M (y + t • w) v, QL Q (uF M (y + t • w))⟫ +
        ⟪uF M (y + t • w), QL Q (duF M (y + t • w) v)⟫) := by
    funext t; rfl
  rw [heq]
  refine this.congr_deriv ?_
  simp only [zero_smul, add_zero]; unfold D2form; ring

lemma fderiv_fderiv_Vf (y w v : E d) :
    fderiv ℝ (fderiv ℝ (Vf M Q κ c2)) y w v = D2form M Q κ y w v := by
  have hC1 : ContDiff ℝ 1 (fderiv ℝ (Vf M Q κ c2)) :=
    (contDiff_Vf M Q κ c2).fderiv_right (m := 1) (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ (Vf M Q κ c2)) := hC1.differentiable (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
  have h2 := (hdiff (y + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h1
  simp only [zero_smul, add_zero] at h2
  have h3 := h2.clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [map_zero, add_zero] at h3
  have heq : (fun y_1 : ℝ => ((fderiv ℝ (Vf M Q κ c2) ∘ fun t : ℝ => y + t • w) y_1) v) =
      fun t => Dform M Q κ (y + t • w) v := by
    funext t; exact fderiv_Vf M Q κ c2 _ _
  rw [heq] at h3
  exact h3.unique (hasDerivAt_D_line M Q κ y w v)

lemma partial2_Vf (y : E d) (i j : Fin d) :
    partial2 (Vf M Q κ c2) i j y =
      D2form M Q κ y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  unfold partial2
  rw [iteratedFDeriv_two_apply]
  exact fderiv_fderiv_Vf M Q κ c2 y _ _

lemma inner_gradient_Vf (y v : E d) : ⟪gradient (Vf M Q κ c2) y, v⟫ = Dform M Q κ y v := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply, fderiv_Vf]

end LyapB


-- ===== D_Matrix =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ}

noncomputable def ML (A : Matrix (Fin d) (Fin d) ℝ) : E d →L[ℝ] E d :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A

lemma QL_eq (Q : Matrix (Fin d) (Fin d) ℝ) : QL Q = ML Q := rfl

lemma ML_apply (A : Matrix (Fin d) (Fin d) ℝ) (w : E d) :
    ML A w = WithLp.toLp 2 (A *ᵥ WithLp.ofLp w) := rfl

lemma inner_ML (A : Matrix (Fin d) (Fin d) ℝ) (u w : E d) :
    ⟪u, ML A w⟫ = WithLp.ofLp u ⬝ᵥ (A *ᵥ WithLp.ofLp w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [ML]

lemma ML_mul (A B : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (A * B) w = ML A (ML B w) := by
  simp [ML_apply, Matrix.mulVec_mulVec]

lemma ML_add (A B : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (A + B) w = ML A w + ML B w := by
  simp [ML_apply, Matrix.add_mulVec]

lemma ML_sub (A B : Matrix (Fin d) (Fin d) ℝ) (w : E d) : ML (A - B) w = ML A w - ML B w := by
  simp [ML_apply, Matrix.sub_mulVec]

lemma ML_one (w : E d) : ML 1 w = w := by simp [ML_apply]

lemma inner_ML_transpose (A : Matrix (Fin d) (Fin d) ℝ) (u w : E d) :
    ⟪u, ML Aᵀ w⟫ = ⟪ML A u, w⟫ := by
  rw [inner_ML, real_inner_comm, inner_ML, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [dotProduct_comm]

lemma ML_pe (M : Model d) (w : E d) :
    ML (Matrix.of (fun i (_ : Fin d) => M.p i)) w = sF w • pV M := by
  ext i; simp [ML_apply, Matrix.mulVec, dotProduct, sF_eq, pV, Finset.sum_mul, mul_comm]

lemma ML_ep (M : Model d) (w : E d) :
    ML (Matrix.of (fun (_ : Fin d) j => M.p j)) w = ⟪pV M, w⟫ • eV d := by
  ext i
  simp [ML_apply, Matrix.mulVec, dotProduct, pV, eV, EuclideanSpace.inner_eq_star_dotProduct,
    mul_comm]

/-- the projection `Π w = (I − pe′) w` -/
noncomputable def Pi_ (M : Model d) (w : E d) : E d := w - sF w • pV M

lemma sF_Pi (M : Model d) (w : E d) : sF (Pi_ M w) = 0 := by
  simp [Pi_, sF_sub, sF_smul, sF_pV]

lemma Q_symm (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.IsHermitian) (u w : E d) :
    ⟪u, QL Q w⟫ = ⟪QL Q u, w⟫ := by
  have hT : Qᵀ = Q := by
    have := hQ.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [QL_eq, ← hT, inner_ML_transpose, hT]

lemma quad_eq_inner (A : Matrix (Fin d) (Fin d) ℝ) (z : E d) :
    star (WithLp.ofLp z) ⬝ᵥ (A *ᵥ WithLp.ofLp z) = ⟪z, ML A z⟫ := by
  rw [inner_ML]; simp

/-- coercivity of a positive definite matrix -/
lemma posDef_coercive (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosDef) :
    ∃ c > 0, ∀ z : E d, c * ‖z‖ ^ 2 ≤ ⟪z, ML A z⟫ := by
  have hpos : ∀ z : E d, z ≠ 0 → 0 < ⟪z, ML A z⟫ := by
    intro z hz
    rw [← quad_eq_inner]
    apply hA.dotProduct_mulVec_pos
    intro h; apply hz; simpa using congrArg (WithLp.toLp 2) h
  have hcont : Continuous fun z : E d => ⟪z, ML A z⟫ := by fun_prop
  by_cases hd : (Metric.sphere (0 : E d) 1).Nonempty
  · obtain ⟨z0, hz0, hmin⟩ := (isCompact_sphere (0 : E d) 1).exists_isMinOn hd hcont.continuousOn
    have hz0ne : z0 ≠ 0 := by
      intro h; rw [h, mem_sphere_iff_norm] at hz0; simp at hz0
    refine ⟨⟪z0, ML A z0⟫, hpos z0 hz0ne, fun z => ?_⟩
    by_cases hz : z = 0
    · subst hz; simp
    · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      set w := ‖z‖⁻¹ • z with hw
      have hwS : w ∈ Metric.sphere (0 : E d) 1 := by
        rw [mem_sphere_iff_norm, sub_zero, hw, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn.ne']
      have hle := hmin hwS
      have hzw : z = ‖z‖ • w := by rw [hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have : ⟪z, ML A z⟫ = ‖z‖ ^ 2 * ⟪w, ML A w⟫ := by
        conv_lhs => rw [hzw]
        rw [map_smul, inner_smul_left, inner_smul_right]; simp; ring
      rw [this]
      exact mul_comm (⟪z0, ML A z0⟫) (‖z‖ ^ 2) ▸
        mul_le_mul_of_nonneg_left hle (by positivity)
  · refine ⟨1, one_pos, fun z => ?_⟩
    have : z = 0 := by
      by_contra hz
      apply hd
      refine ⟨‖z‖⁻¹ • z, ?_⟩
      rw [mem_sphere_iff_norm, sub_zero, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']
    subst this; simp

end LyapB


-- ===== E_Facts =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ)

noncomputable def RL : E d →L[ℝ] E d := ML M.R
noncomputable def xV : E d := WithLp.toLp 2 (M.R⁻¹ *ᵥ M.p)
noncomputable def q1 (z : E d) : ℝ := ⟪QL Q z, RL M z⟫
noncomputable def q2 (z : E d) : ℝ := ⟪QL Q z, Pi_ M (RL M z)⟫

lemma R_det_isUnit : IsUnit M.R.det := by
  have h1 : (1 - M.Pᵀ) = (1 - M.P)ᵀ := by rw [transpose_sub, transpose_one]
  rw [Model.R, det_mul, h1, det_transpose, det_diagonal]
  refine M.hP_inv.mul (isUnit_iff_ne_zero.mpr ?_)
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (M.hv i).ne'

lemma RL_xV : RL M (xV M) = pV M := by
  simp [RL, ML_apply, xV, Matrix.mulVec_mulVec, mul_nonsing_inv _ (R_det_isUnit M), pV]

lemma sF_xV : sF (xV M) = 1 := by
  rw [sF_eq]; simpa [xV, Model.R] using M.hζ

lemma RL_surj (v : E d) : RL M (ML M.R⁻¹ v) = v := by
  simp [RL, ML_apply, Matrix.mulVec_mulVec, mul_nonsing_inv _ (R_det_isUnit M)]

lemma Pi_pV : Pi_ M (pV M) = 0 := by simp [Pi_, sF_pV]

lemma two_q1 (hQ : Q.PosDef) (z : E d) : ⟪z, ML (Q * M.R + M.Rᵀ * Q) z⟫ = 2 * q1 M Q z := by
  rw [ML_add, inner_add_right, ML_mul, ML_mul, ← QL_eq, Q_symm Q hQ.isHermitian,
    inner_ML_transpose, q1, RL, real_inner_comm (ML M.R z)]
  ring

lemma two_q2 (hQ : Q.PosDef) (z : E d) :
    ⟪z, ML (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q) z⟫ = 2 * q2 M Q z := by
  rw [ML_add, inner_add_right, ML_mul, ML_mul, ML_mul, ML_mul, ← QL_eq,
    Q_symm Q hQ.isHermitian, inner_ML_transpose, ML_sub, ML_sub, ML_one, ML_one, ML_pe, ML_ep]
  simp only [q2, Pi_, RL, inner_sub_right, inner_smul_right]
  rw [real_inner_comm (eV d) (ML M.R z), real_inner_comm (QL Q z) (pV M),
    real_inner_comm (ML M.R z) (QL Q z)]
  simp only [sF]; ring

lemma q1_coercive (hQ : Q.PosDef) (h1 : (Q * M.R + M.Rᵀ * Q).PosDef) :
    ∃ c > 0, ∀ z : E d, c * ‖z‖ ^ 2 ≤ q1 M Q z := by
  obtain ⟨c, hc, h⟩ := posDef_coercive _ h1
  refine ⟨c / 2, by positivity, fun z => ?_⟩
  have := h z; rw [two_q1 M Q hQ] at this; linarith

lemma q2_nonneg (hQ : Q.PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) (z : E d) :
    0 ≤ q2 M Q z := by
  have := h2.dotProduct_mulVec_nonneg (WithLp.ofLp z)
  rw [quad_eq_inner, two_q2 M Q hQ] at this; linarith

/-- the bilinear expansion of `q2` -/
lemma q2_add (x z : E d) (t : ℝ) :
    q2 M Q (x + t • z) = q2 M Q x + t * (⟪QL Q x, Pi_ M (RL M z)⟫ + ⟪QL Q z, Pi_ M (RL M x)⟫)
      + t ^ 2 * q2 M Q z := by
  simp only [q2, Pi_, map_add, map_smul, sF_add, sF_smul, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_sub_right, add_smul, RCLike.conj_to_real]
  ring

/-- `Q̃ R⁻¹ p` is a multiple of `e` -/
lemma QL_xV (hQ : Q.PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) :
    QL Q (xV M) = ⟪QL Q (xV M), pV M⟫ • eV d := by
  have hPx : Pi_ M (RL M (xV M)) = 0 := by rw [RL_xV, Pi_pV]
  have hq2x : q2 M Q (xV M) = 0 := by simp [q2, hPx]
  -- the cross term vanishes
  have hB : ∀ z, ⟪QL Q (xV M), Pi_ M (RL M z)⟫ = 0 := by
    intro z
    set B := ⟪QL Q (xV M), Pi_ M (RL M z)⟫
    set q := q2 M Q z
    have hq : 0 ≤ q := q2_nonneg M Q hQ h2 z
    have key : ∀ t : ℝ, 0 ≤ t * B + t ^ 2 * q := by
      intro t
      have := q2_nonneg M Q hQ h2 (xV M + t • z)
      rw [q2_add M Q, hq2x, hPx, inner_zero_right, add_zero] at this; linarith
    by_contra hB0
    have := key (-B / (q + 1))
    have hq1 : 0 < q + 1 := by linarith
    have : (-B / (q + 1)) * B + (-B / (q + 1)) ^ 2 * q = -B ^ 2 / (q + 1) ^ 2 := by
      field_simp; ring
    have hneg : -B ^ 2 / (q + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos _ (by positivity)
      have : 0 < B ^ 2 := by positivity
      linarith
    linarith [key (-B / (q + 1))]
  apply ext_inner_right ℝ
  intro v
  have := hB (ML M.R⁻¹ v)
  rw [RL_surj, Pi_, inner_sub_right, inner_smul_right] at this
  rw [inner_smul_left, RCLike.conj_to_real]
  simp only [sF] at this
  linarith

/-- `q2(z) = q1(z − (e′Rz) R⁻¹p)` -/
lemma q2_eq_q1 (hQ : Q.PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) (z : E d) :
    q2 M Q z = q1 M Q (z - sF (RL M z) • xV M) := by
  have hx := QL_xV M Q hQ h2
  have hR : RL M (z - sF (RL M z) • xV M) = Pi_ M (RL M z) := by
    rw [map_sub, map_smul, RL_xV]; rfl
  rw [q1, hR, map_sub, map_smul, hx, q2, inner_sub_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real]
  have : ⟪eV d, Pi_ M (RL M z)⟫ = 0 := sF_Pi M _
  rw [this]; ring

end LyapB


-- ===== F_Cases =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ)

lemma q2_lower (hQ : Q.PosDef) (h1 : (Q * M.R + M.Rᵀ * Q).PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) :
    ∃ a2 > 0, ∃ b2 ≥ 0, ∀ y : E d, a2 * ‖y‖ ^ 2 - b2 * sF y ^ 2 ≤ q2 M Q y := by
  obtain ⟨c1, hc1, hq1⟩ := q1_coercive M Q hQ h1
  set K := 1 + ‖eV d‖ * ‖xV M‖ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨c1 / (2 * K ^ 2), by positivity, c1 * ‖xV M‖ ^ 2 / K ^ 2, by positivity, fun y => ?_⟩
  set a := sF (RL M y)
  set z := y - a • xV M with hz
  have hq : q2 M Q y = q1 M Q z := q2_eq_q1 M Q hQ h2 y
  have hsz : sF z = sF y - a := by rw [hz, sF_sub, sF_smul, sF_xV]; ring
  have hyz : y = z + a • xV M := by rw [hz]; abel
  have ha : |a| ≤ |sF y| + ‖eV d‖ * ‖z‖ := by
    have : a = sF y - sF z := by linarith
    rw [this]
    calc |sF y - sF z| ≤ |sF y| + |sF z| := abs_sub _ _
      _ ≤ |sF y| + ‖eV d‖ * ‖z‖ := by gcongr; exact abs_sF_le z
  have hny : ‖y‖ ≤ K * ‖z‖ + ‖xV M‖ * |sF y| := by
    calc ‖y‖ = ‖z + a • xV M‖ := by rw [← hyz]
      _ ≤ ‖z‖ + |a| * ‖xV M‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z‖ + (|sF y| + ‖eV d‖ * ‖z‖) * ‖xV M‖ := by gcongr
      _ = K * ‖z‖ + ‖xV M‖ * |sF y| := by rw [hK]; ring
  have hny2 : ‖y‖ ^ 2 ≤ 2 * K ^ 2 * ‖z‖ ^ 2 + 2 * ‖xV M‖ ^ 2 * sF y ^ 2 := by
    have h0 : 0 ≤ ‖y‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 hny 2
    nlinarith [sq_nonneg (K * ‖z‖ - ‖xV M‖ * |sF y|), sq_abs (sF y)]
  have hqz := hq1 z
  rw [hq]
  have : c1 / (2 * K ^ 2) * ‖y‖ ^ 2 ≤ c1 * ‖z‖ ^ 2 + c1 * ‖xV M‖ ^ 2 / K ^ 2 * sF y ^ 2 := by
    have hK2 : 0 < 2 * K ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hK2]
    have : c1 * ‖xV M‖ ^ 2 / K ^ 2 * sF y ^ 2 * (2 * K ^ 2) = 2 * c1 * ‖xV M‖ ^ 2 * sF y ^ 2 := by
      field_simp
    rw [add_mul, this]
    nlinarith
  linarith

lemma drift_eq (y : E d) :
    M.drift y = -(M.β • pV M) - RL M y + max 0 (sF y) • (RL M (pV M) - M.α • pV M) := by
  simp only [Model.drift, sF_eq, RL, ML_apply, pV, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec]
  rfl

variable (κ : ℝ)

lemma sF_neg (y : E d) : sF (-y) = -sF y := by simp [sF, inner_neg_right]

lemma Dform_symm (hQ : Q.PosDef) (y v : E d) :
    Dform M Q κ y v = 2 * sF y * sF v + 2 * κ * ⟪QL Q (uF M y), duF M y v⟫ := by
  unfold Dform
  rw [Q_symm Q hQ.isHermitian (uF M y), real_inner_comm (duF M y v)]; ring

/-- region `e′y ≥ 0` -/
lemma G_case1 (hQ : Q.PosDef) (y : E d) (hs : 0 ≤ sF y) :
    Dform M Q κ y (M.drift y) = 2 * sF y * (-M.β - sF (RL M (uF M y)) - sF y * M.α)
      - 2 * κ * q2 M Q (uF M y) := by
  rw [Dform_symm M Q κ hQ]
  have hu : uF M y = y - sF y • pV M := by simp [uF, cutoff_of_nonneg hs]
  have hg : M.drift y = -(M.β • pV M) - RL M (uF M y) - (sF y * M.α) • pV M := by
    rw [drift_eq, max_eq_right hs, hu, map_sub, map_smul]; module
  have hsg : sF (M.drift y) = -M.β - sF (RL M (uF M y)) - sF y * M.α := by
    rw [hg, sF_sub, sF_sub, sF_neg, sF_smul, sF_smul, sF_pV]; ring
  have hdu : duF M y (M.drift y) = -(Pi_ M (RL M (uF M y))) := by
    rw [duF, cut1_of_nonneg hs, hsg, hg, Pi_]; module
  rw [hdu, hsg, inner_neg_right, q2]; ring

/-- region `e′y ≤ −1` -/
lemma G_case2 (hQ : Q.PosDef) (y : E d) (hs : sF y ≤ -1) :
    Dform M Q κ y (M.drift y) = 2 * sF y * (-M.β - sF (RL M y))
      - 2 * κ * (q1 M Q y + M.β * ⟪QL Q y, pV M⟫ + (1/2) * M.β * ⟪QL Q (pV M), pV M⟫
        + (1/2) * ⟪QL Q (pV M), RL M y⟫) := by
  rw [Dform_symm M Q κ hQ]
  have hs0 : sF y ≤ 0 := by linarith
  have hu : uF M y = y + (1/2 : ℝ) • pV M := by
    simp only [uF, cutoff_of_le hs]; module
  have hg : M.drift y = -(M.β • pV M) - RL M y := by
    rw [drift_eq, max_eq_left hs0, zero_smul, add_zero]
  have hsg : sF (M.drift y) = -M.β - sF (RL M y) := by
    rw [hg, sF_sub, sF_neg, sF_smul, sF_pV]; ring
  have hdu : duF M y (M.drift y) = -(M.β • pV M) - RL M y := by
    rw [duF, cut1_of_le hs, hg]; simp
  rw [hdu, hsg, hu, map_add, map_smul, q1]
  simp only [inner_add_left, inner_smul_left, inner_sub_right, inner_neg_right, inner_smul_right,
    RCLike.conj_to_real]
  ring

/-- region `−1 < e′y < 0` -/
lemma G_case3 (hQ : Q.PosDef) (y : E d) (hs : sF y < 0) :
    Dform M Q κ y (M.drift y) = 2 * sF y * (-M.β - sF (RL M y))
      - 2 * κ * ((1 - cut1 (sF y)) * M.β * ⟪QL Q (uF M y), pV M⟫
        + (1 - cut1 (sF y)) * (q1 M Q y - cutoff (sF y) * ⟪QL Q (pV M), RL M y⟫)
        + cut1 (sF y) * (q2 M Q y - cutoff (sF y) * ⟪QL Q (pV M), Pi_ M (RL M y)⟫)) := by
  rw [Dform_symm M Q κ hQ]
  have hg : M.drift y = -(M.β • pV M) - RL M y := by
    rw [drift_eq, max_eq_left hs.le, zero_smul, add_zero]
  have hsg : sF (M.drift y) = -M.β - sF (RL M y) := by
    rw [hg, sF_sub, sF_neg, sF_smul, sF_pV]; ring
  set t := cut1 (sF y)
  have hdu : duF M y (M.drift y) =
      -(((1 - t) * M.β) • pV M) - (1 - t) • RL M y - t • Pi_ M (RL M y) := by
    rw [duF, hsg, hg, Pi_]; module
  have hu : uF M y = y - cutoff (sF y) • pV M := rfl
  rw [hdu, hsg, q1, q2]
  conv_lhs => rw [hu]
  simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, inner_sub_right, inner_neg_right,
    inner_smul_right, RCLike.conj_to_real]
  rw [hu]
  simp only [map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

end LyapB


-- ===== G_Real =====

namespace LyapB

lemma abs_mul_le_of {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : a * b ≤ A * B := by
  have h1 := abs_nonneg a; have h2 := abs_nonneg b
  calc a * b ≤ |a * b| := le_abs_self _
    _ = |a| * |b| := abs_mul _ _
    _ ≤ A * B := mul_le_mul ha hb h2 (h1.trans ha)

lemma real_case1 {s A U Y β α κ a2 K nP nE q : ℝ} (hα : 0 < α) (hκa : 0 < κ * a2) (hκ : 0 ≤ κ)
    (hU : 0 ≤ U) (hK : 0 ≤ K) (hnP : 0 ≤ nP) (hA : |A| ≤ K * U) (hKκ : K ^ 2 ≤ κ * a2 * α)
    (hYle : Y ≤ U + nP * |s|) (hY : 0 ≤ Y) (hsY : |s| ≤ nE * Y) (hq : a2 * U ^ 2 ≤ q) :
    2 * s * (-β - A - s * α) - 2 * κ * q ≤
      -(min α (κ * a2) / (2 * (1 + nP ^ 2))) * Y ^ 2 + 2 * |β| * nE * Y := by
  set m := min α (κ * a2)
  have hm : 0 < m := lt_min hα hκa
  have hm1 : m ≤ α := min_le_left _ _
  have hm2 : m ≤ κ * a2 := min_le_right _ _
  have e1 : -(s * A) ≤ |s| * (K * U) := by
    have := abs_mul_le_of (neg_abs_le s |>.trans (le_refl _) |> fun _ => (abs_neg s).le) hA
    have h' : |(-s)| ≤ |s| := (abs_neg s).le
    have := abs_mul_le_of h' hA
    linarith [show -(s * A) = (-s) * A by ring]
  have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
  have e2 : 2 * |s| * K * U ≤ α * s ^ 2 + κ * a2 * U ^ 2 := by
    have h1 : α * (2 * |s| * K * U) ≤ α * (α * s ^ 2 + κ * a2 * U ^ 2) := by
      have := mul_le_mul_of_nonneg_right hKκ (sq_nonneg U)
      calc α * (2 * |s| * K * U) = 2 * (α * |s|) * (K * U) := by ring
        _ ≤ (α * |s|) ^ 2 + (K * U) ^ 2 := two_mul_le_add_sq _ _
        _ = α ^ 2 * s ^ 2 + K ^ 2 * U ^ 2 := by rw [mul_pow, mul_pow, hs2]
        _ ≤ α ^ 2 * s ^ 2 + κ * a2 * α * U ^ 2 := by linarith
        _ = α * (α * s ^ 2 + κ * a2 * U ^ 2) := by ring
    exact le_of_mul_le_mul_left h1 hα
  have e3 : -(s * β) ≤ |β| * (nE * Y) := by
    have := abs_mul_le_of (show |(-s)| ≤ nE * Y by rw [abs_neg]; exact hsY) (le_refl |β|)
    linarith [show -(s * β) = (-s) * β by ring]
  have e4 : Y ^ 2 ≤ 2 * (1 + nP ^ 2) * (U ^ 2 + s ^ 2) := by
    have h0 : Y ^ 2 ≤ (U + nP * |s|) ^ 2 := pow_le_pow_left₀ hY hYle 2
    nlinarith [sq_nonneg (U - nP * |s|), sq_nonneg nP, sq_nonneg U, sq_nonneg s]
  have e5 : 2 * κ * (a2 * U ^ 2) ≤ 2 * κ * q := by
    exact mul_le_mul_of_nonneg_left hq (by positivity)
  have e6 : m / (2 * (1 + nP ^ 2)) * Y ^ 2 ≤ m * (U ^ 2 + s ^ 2) := by
    have hpos : 0 < 2 * (1 + nP ^ 2) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left e4 hm.le]
  have e7 : m * (U ^ 2 + s ^ 2) ≤ α * s ^ 2 + κ * a2 * U ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg s),
      mul_le_mul_of_nonneg_right hm2 (sq_nonneg U)]
  nlinarith

lemma real_case2 {s B Y β κ c1 nE nR q P1 P0 P2 C1 C0 C2 : ℝ} (hκ : 0 ≤ κ) (hY : 0 ≤ Y)
    (hsY : |s| ≤ nE * Y) (hB : |B| ≤ nE * nR * Y)
    (hq : c1 * Y ^ 2 ≤ q) (hκc : 2 * nE ^ 2 * nR ≤ κ * c1)
    (hP1 : |P1| ≤ C1 * Y) (hP0 : |P0| ≤ C0) (hP2 : |P2| ≤ C2 * Y) :
    2 * s * (-β - B) - 2 * κ * (q + β * P1 + (1/2) * β * P0 + (1/2) * P2) ≤
      -(κ * c1) * Y ^ 2 + κ * |β| * C0 + (2 * |β| * nE + 2 * κ * |β| * C1 + κ * C2) * Y := by
  have e1 : -(s * β) ≤ |β| * (nE * Y) := by
    have := abs_mul_le_of (show |(-s)| ≤ nE * Y by rw [abs_neg]; exact hsY) (le_refl |β|)
    linarith [show -(s * β) = (-s) * β by ring]
  have e2 : -(s * B) ≤ (nE * Y) * (nE * nR * Y) := by
    have := abs_mul_le_of (show |(-s)| ≤ nE * Y by rw [abs_neg]; exact hsY) hB
    linarith [show -(s * B) = (-s) * B by ring]
  have e3 : -(β * P1) ≤ |β| * (C1 * Y) := by
    have := abs_mul_le_of (show |(-β)| ≤ |β| by rw [abs_neg]) hP1
    linarith [show -(β * P1) = (-β) * P1 by ring]
  have e4 : -(β * P0) ≤ |β| * C0 := by
    have := abs_mul_le_of (show |(-β)| ≤ |β| by rw [abs_neg]) hP0
    linarith [show -(β * P0) = (-β) * P0 by ring]
  have e5 : -P2 ≤ C2 * Y := by linarith [neg_abs_le P2]
  have f3 := mul_le_mul_of_nonneg_right hκc (sq_nonneg Y)
  have f4 := mul_le_mul_of_nonneg_left e3 (by positivity : (0:ℝ) ≤ 2 * κ)
  have f5 := mul_le_mul_of_nonneg_left e4 hκ
  have f6 := mul_le_mul_of_nonneg_left e5 hκ
  have f7 := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 2 * κ)
  have hexp : 2 * s * (-β - B) - 2 * κ * (q + β * P1 + (1/2) * β * P0 + (1/2) * P2) =
      2 * (-(s * β)) + 2 * (-(s * B)) - 2 * κ * q + 2 * κ * (-(β * P1)) + κ * (-(β * P0))
        + κ * (-P2) := by ring
  rw [hexp]
  nlinarith

lemma real_case3 {s B Y β κ c1 a2 b2 t φ q1 q2 P1 P2 P3 nE nR C1 C1' C2 C3 : ℝ}
    (hκ : 0 ≤ κ) (hY : 0 ≤ Y) (hs : |s| ≤ 1) (hB : |B| ≤ nE * nR * Y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hφ : |φ| ≤ 2) (hq1 : c1 * Y ^ 2 ≤ q1) (hq2 : a2 * Y ^ 2 - b2 ≤ q2) (hb2 : 0 ≤ b2)
    (hP1 : |P1| ≤ C1 * Y + C1') (hP2 : |P2| ≤ C2 * Y) (hP3 : |P3| ≤ C3 * Y) :
    2 * s * (-β - B) - 2 * κ * ((1 - t) * β * P1 + (1 - t) * (q1 - φ * P2) + t * (q2 - φ * P3)) ≤
      -(2 * κ * min c1 a2) * Y ^ 2 + (2 * |β| + 2 * κ * b2 + 2 * κ * |β| * C1')
        + (2 * nE * nR + 2 * κ * |β| * C1 + 4 * κ * C2 + 4 * κ * C3) * Y := by
  set m := min c1 a2
  have hm1 : m ≤ c1 := min_le_left _ _
  have hm2 : m ≤ a2 := min_le_right _ _
  have e1 : -(s * β) ≤ |β| := by
    have := abs_mul_le_of (show |(-s)| ≤ 1 by rw [abs_neg]; exact hs) (le_refl |β|)
    linarith [show -(s * β) = (-s) * β by ring]
  have e2 : -(s * B) ≤ nE * nR * Y := by
    have := abs_mul_le_of (show |(-s)| ≤ 1 by rw [abs_neg]; exact hs) hB
    linarith [show -(s * B) = (-s) * B by ring]
  have h1t : 0 ≤ 1 - t := by linarith
  have e3 : -((1 - t) * β * P1) ≤ |β| * (C1 * Y + C1') := by
    have hh : |(-((1 - t) * β))| ≤ |β| := by
      rw [abs_neg, abs_mul, abs_of_nonneg h1t]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have := abs_mul_le_of hh hP1
    linarith [show -((1 - t) * β * P1) = (-((1 - t) * β)) * P1 by ring]
  have e4 : φ * P2 ≤ 2 * (C2 * Y) := abs_mul_le_of hφ hP2
  have e5 : φ * P3 ≤ 2 * (C3 * Y) := abs_mul_le_of hφ hP3
  have e6 : m * Y ^ 2 - b2 ≤ (1 - t) * q1 + t * q2 := by
    have a1 : (1 - t) * (m * Y ^ 2) ≤ (1 - t) * q1 :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hm1 (sq_nonneg Y)).trans hq1) h1t
    have a2' : t * (m * Y ^ 2 - b2) ≤ t * q2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_right hm2 (sq_nonneg Y)]) ht0
    have htb : t * b2 ≤ b2 := by nlinarith
    have hexp : (1 - t) * (m * Y ^ 2) + t * (m * Y ^ 2 - b2) = m * Y ^ 2 - t * b2 := by ring
    linarith
  have hC2 : 0 ≤ C2 * Y := (abs_nonneg _).trans hP2
  have hC3 : 0 ≤ C3 * Y := (abs_nonneg _).trans hP3
  have f1 : (1 - t) * (φ * P2) ≤ 2 * (C2 * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left e4 h1t]
  have f2 : t * (φ * P3) ≤ 2 * (C3 * Y) := by
    nlinarith [mul_le_mul_of_nonneg_left e5 ht0]
  have inner : -((1 - t) * β * P1 + (1 - t) * (q1 - φ * P2) + t * (q2 - φ * P3)) ≤
      -(m * Y ^ 2) + b2 + |β| * (C1 * Y + C1') + 2 * (C2 * Y) + 2 * (C3 * Y) := by
    nlinarith
  have key := mul_le_mul_of_nonneg_left inner (by positivity : (0:ℝ) ≤ 2 * κ)
  have hexp : 2 * s * (-β - B) - 2 * κ * ((1 - t) * β * P1 + (1 - t) * (q1 - φ * P2)
      + t * (q2 - φ * P3)) = 2 * (-(s * β)) + 2 * (-(s * B))
      + 2 * κ * (-((1 - t) * β * P1 + (1 - t) * (q1 - φ * P2) + t * (q2 - φ * P3))) := by ring
  rw [hexp]
  nlinarith

end LyapB


-- ===== H_Bound =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ)

lemma norm_RL_le (v : E d) : ‖RL M v‖ ≤ ‖RL M‖ * ‖v‖ := (RL M).le_opNorm v
lemma norm_QL_le (v : E d) : ‖QL Q v‖ ≤ ‖QL Q‖ * ‖v‖ := (QL Q).le_opNorm v

lemma abs_sF_RL (v : E d) : |sF (RL M v)| ≤ ‖eV d‖ * ‖RL M‖ * ‖v‖ := by
  calc |sF (RL M v)| ≤ ‖eV d‖ * ‖RL M v‖ := abs_sF_le _
    _ ≤ ‖eV d‖ * (‖RL M‖ * ‖v‖) := by gcongr; exact norm_RL_le M v
    _ = _ := by ring

lemma abs_inner_QL (a b : E d) : |⟪QL Q a, b⟫| ≤ ‖QL Q‖ * ‖a‖ * ‖b‖ := by
  calc |⟪QL Q a, b⟫| ≤ ‖QL Q a‖ * ‖b‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖QL Q‖ * ‖a‖) * ‖b‖ := by gcongr; exact norm_QL_le Q a

lemma norm_Pi_le (w : E d) : ‖Pi_ M w‖ ≤ (1 + ‖eV d‖ * ‖pV M‖) * ‖w‖ := by
  calc ‖Pi_ M w‖ ≤ ‖w‖ + ‖sF w • pV M‖ := norm_sub_le _ _
    _ = ‖w‖ + |sF w| * ‖pV M‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖w‖ + (‖eV d‖ * ‖w‖) * ‖pV M‖ := by gcongr; exact abs_sF_le w
    _ = _ := by ring

/-- the global bound on `⟨∇V, g⟩` -/
lemma G_bound (hQ : Q.PosDef) (h1 : (Q * M.R + M.Rᵀ * Q).PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) :
    ∃ κ > 0, ∃ c > 0, ∃ K0 K1 : ℝ, ∀ y : E d,
      Dform M Q κ y (M.drift y) ≤ -c * ‖y‖ ^ 2 + K0 + K1 * ‖y‖ := by
  obtain ⟨c1, hc1, hq1⟩ := q1_coercive M Q hQ h1
  obtain ⟨a2, ha2, b2, hb2, hq2⟩ := q2_lower M Q hQ h1 h2
  set nE := ‖eV d‖
  set nP := ‖pV M‖
  set nR := ‖RL M‖
  set nQ := ‖QL Q‖
  have hnE : 0 ≤ nE := norm_nonneg _
  have hnP : 0 ≤ nP := norm_nonneg _
  have hnR : 0 ≤ nR := norm_nonneg _
  have hnQ : 0 ≤ nQ := norm_nonneg _
  have hα := M.hα
  set κ := (nE * nR) ^ 2 / (M.α * a2) + 2 * nE ^ 2 * nR / c1 + 1 with hκdef
  have hk1 : 0 ≤ (nE * nR) ^ 2 / (M.α * a2) := by positivity
  have hk2 : 0 ≤ 2 * nE ^ 2 * nR / c1 := by positivity
  have hκ : 0 < κ := by positivity
  have hKκ : (nE * nR) ^ 2 ≤ κ * a2 * M.α := by
    have : (nE * nR) ^ 2 / (M.α * a2) * a2 * M.α = (nE * nR) ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show (nE * nR) ^ 2 / (M.α * a2) ≤ κ by linarith)
      (show 0 ≤ a2 * M.α by positivity)]
  have hκc : 2 * nE ^ 2 * nR ≤ κ * c1 := by
    have : 2 * nE ^ 2 * nR / c1 * c1 = 2 * nE ^ 2 * nR := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right (show 2 * nE ^ 2 * nR / c1 ≤ κ by linarith) hc1.le]
  -- the three constants
  set cA := min M.α (κ * a2) / (2 * (1 + nP ^ 2)) with hcAdef
  set cB := κ * c1 with hcBdef
  set cC := 2 * κ * min c1 a2 with hcCdef
  have hcA : 0 < cA := by
    have : 0 < min M.α (κ * a2) := lt_min hα (by positivity)
    positivity
  have hcB : 0 < cB := by positivity
  have hcC : 0 < cC := by
    have : 0 < min c1 a2 := lt_min hc1 ha2
    positivity
  set c := min cA (min cB cC)
  have hc : 0 < c := lt_min hcA (lt_min hcB hcC)
  set K0B := κ * |M.β| * (nQ * nP ^ 2) with hK0Bdef
  set K1A := 2 * |M.β| * nE with hK1Adef
  set K1B := 2 * |M.β| * nE + 2 * κ * |M.β| * (nQ * nP) + κ * (nQ * nP * nR) with hK1Bdef
  set K0C := 2 * |M.β| + 2 * κ * b2 + 2 * κ * |M.β| * (2 * nQ * nP ^ 2) with hK0Cdef
  set K1C := 2 * nE * nR + 2 * κ * |M.β| * (nQ * nP) + 4 * κ * (nQ * nP * nR)
    + 4 * κ * (nQ * nP * ((1 + nE * nP) * nR)) with hK1Cdef
  have hcle : c ≤ cA ∧ c ≤ cB ∧ c ≤ cC :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hRL : ∀ v, ‖RL M v‖ ≤ nR * ‖v‖ := norm_RL_le M
  have hsRL : ∀ v, |sF (RL M v)| ≤ nE * nR * ‖v‖ := abs_sF_RL M
  have hQi : ∀ a b, |⟪QL Q a, b⟫| ≤ nQ * ‖a‖ * ‖b‖ := abs_inner_QL Q
  have hPi : ∀ w, ‖Pi_ M w‖ ≤ (1 + nE * nP) * ‖w‖ := norm_Pi_le M
  have hsF : ∀ v : E d, |sF v| ≤ nE * ‖v‖ := abs_sF_le
  have hnPdef : ‖pV M‖ = nP := rfl
  clear_value nE nP nR nQ κ c
  refine ⟨κ, hκ, c, hc, |K0B| + |K0C|, |K1A| + |K1B| + |K1C|, fun y => ?_⟩
  set s := sF y
  have hY : 0 ≤ ‖y‖ := norm_nonneg _
  have hsY : |s| ≤ nE * ‖y‖ := hsF y
  have hcY : -c * ‖y‖ ^ 2 ≥ -cA * ‖y‖ ^ 2 ∧ -c * ‖y‖ ^ 2 ≥ -cB * ‖y‖ ^ 2 ∧
      -c * ‖y‖ ^ 2 ≥ -cC * ‖y‖ ^ 2 := by
    obtain ⟨h1', h2', h3'⟩ := hcle
    have hY2 := sq_nonneg ‖y‖
    exact ⟨by linarith [mul_le_mul_of_nonneg_right h1' hY2],
      by linarith [mul_le_mul_of_nonneg_right h2' hY2],
      by linarith [mul_le_mul_of_nonneg_right h3' hY2]⟩
  have hK0 : K0B ≤ |K0B| + |K0C| ∧ K0C ≤ |K0B| + |K0C| ∧ 0 ≤ |K0B| + |K0C| := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [le_abs_self K0B, le_abs_self K0C, abs_nonneg K0B,
      abs_nonneg K0C]
  have hK1 : K1A * ‖y‖ ≤ (|K1A| + |K1B| + |K1C|) * ‖y‖ ∧
      K1B * ‖y‖ ≤ (|K1A| + |K1B| + |K1C|) * ‖y‖ ∧ K1C * ‖y‖ ≤ (|K1A| + |K1B| + |K1C|) * ‖y‖ := by
    refine ⟨?_, ?_, ?_⟩ <;> apply mul_le_mul_of_nonneg_right _ hY <;>
      linarith only [le_abs_self K1A, le_abs_self K1B, le_abs_self K1C, abs_nonneg K1A,
        abs_nonneg K1B, abs_nonneg K1C]
  rcases le_or_gt 0 s with hs0 | hs0
  · -- case 1
    rw [G_case1 M Q κ hQ y hs0]
    set u := uF M y
    have hu : u = y - s • pV M := by simp [u, uF, cutoff_of_nonneg hs0, s]
    have hsu : sF u = 0 := by rw [hu, sF_sub, sF_smul, sF_pV]; ring
    have hyu : ‖y‖ ≤ ‖u‖ + nP * |s| := by
      have : y = u + s • pV M := by rw [hu]; abel
      calc ‖y‖ = ‖u + s • pV M‖ := by rw [← this]
        _ ≤ ‖u‖ + ‖s • pV M‖ := norm_add_le _ _
        _ = ‖u‖ + nP * |s| := by rw [norm_smul, Real.norm_eq_abs, mul_comm, hnPdef]
    have hqu : a2 * ‖u‖ ^ 2 ≤ q2 M Q u := by
      have := hq2 u; rw [hsu] at this; linarith
    have := real_case1 (β := M.β) hα (by positivity) hκ.le (norm_nonneg u)
      (mul_nonneg hnE hnR) hnP (hsRL u) hKκ hyu hY hsY hqu
    rw [← hcAdef, ← hK1Adef] at this
    linarith only [this, hcY.1, hK0.2.2, hK1.1]
  · rcases le_or_gt s (-1) with hs1 | hs1
    · -- case 2
      rw [G_case2 M Q κ hQ y hs1]
      have hP1 : |⟪QL Q y, pV M⟫| ≤ nQ * nP * ‖y‖ := by
        have := hQi y (pV M); rw [hnPdef] at this
        calc _ ≤ nQ * ‖y‖ * nP := this
          _ = _ := by ring
      have hP0 : |⟪QL Q (pV M), pV M⟫| ≤ nQ * nP ^ 2 := by
        have := hQi (pV M) (pV M); rw [hnPdef] at this
        calc _ ≤ nQ * nP * nP := this
          _ = _ := by ring
      have hP2 : |⟪QL Q (pV M), RL M y⟫| ≤ nQ * nP * nR * ‖y‖ := by
        have := hQi (pV M) (RL M y); rw [hnPdef] at this
        have h' := hRL y
        calc _ ≤ nQ * nP * ‖RL M y‖ := this
          _ ≤ nQ * nP * (nR * ‖y‖) := by gcongr
          _ = _ := by ring
      have := real_case2 (β := M.β) hκ.le hY hsY (hsRL y) (hq1 y) hκc hP1 hP0 hP2
      rw [← hcBdef, ← hK0Bdef, ← hK1Bdef] at this
      linarith only [this, hcY.2.1, hK0.1, hK1.2.1]
    · -- case 3
      rw [G_case3 M Q κ hQ y hs0]
      have hs : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hφ : |cutoff s| ≤ 2 := by linarith [abs_cutoff_le s]
      have hq2' : a2 * ‖y‖ ^ 2 - b2 ≤ q2 M Q y := by
        have h3 : a2 * ‖y‖ ^ 2 - b2 * s ^ 2 ≤ q2 M Q y := hq2 y
        have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg s) hs
        have h4 : b2 * s ^ 2 ≤ b2 := mul_le_of_le_one_right hb2 hs2
        linarith only [h3, h4]
      have hu : ‖uF M y‖ ≤ ‖y‖ + 2 * nP := by
        calc ‖uF M y‖ ≤ ‖y‖ + ‖cutoff s • pV M‖ := norm_sub_le _ _
          _ = ‖y‖ + |cutoff s| * nP := by rw [norm_smul, Real.norm_eq_abs, hnPdef]
          _ ≤ ‖y‖ + 2 * nP := by gcongr
      have hP1 : |⟪QL Q (uF M y), pV M⟫| ≤ nQ * nP * ‖y‖ + 2 * nQ * nP ^ 2 := by
        have := hQi (uF M y) (pV M); rw [hnPdef] at this
        calc _ ≤ nQ * ‖uF M y‖ * nP := this
          _ ≤ nQ * (‖y‖ + 2 * nP) * nP := by gcongr
          _ = _ := by ring
      have hP2 : |⟪QL Q (pV M), RL M y⟫| ≤ nQ * nP * nR * ‖y‖ := by
        have := hQi (pV M) (RL M y); rw [hnPdef] at this
        have h' := hRL y
        calc _ ≤ nQ * nP * ‖RL M y‖ := this
          _ ≤ nQ * nP * (nR * ‖y‖) := by gcongr
          _ = _ := by ring
      have hP3 : |⟪QL Q (pV M), Pi_ M (RL M y)⟫| ≤ nQ * nP * ((1 + nE * nP) * nR) * ‖y‖ := by
        have := hQi (pV M) (Pi_ M (RL M y)); rw [hnPdef] at this
        have h' := hPi (RL M y)
        have h'' := hRL y
        calc _ ≤ nQ * nP * ‖Pi_ M (RL M y)‖ := this
          _ ≤ nQ * nP * ((1 + nE * nP) * ‖RL M y‖) := by gcongr
          _ ≤ nQ * nP * ((1 + nE * nP) * (nR * ‖y‖)) := by gcongr
          _ = _ := by ring
      have := real_case3 (β := M.β) hκ.le hY hs (hsRL y) (cut1_nonneg s) (cut1_le_one s)
        hφ (hq1 y) hq2' hb2 hP1 hP2 hP3
      rw [← hcCdef, ← hK0Cdef, ← hK1Cdef] at this
      linarith only [this, hcY.2.2, hK0.2.1, hK1.2.2]

end LyapB


-- ===== I_Final =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ)

lemma norm_uF_le (y : E d) : ‖uF M y‖ ≤ ‖pV M‖ + (1 + ‖eV d‖ * ‖pV M‖) * ‖y‖ := by
  calc ‖uF M y‖ ≤ ‖y‖ + ‖cutoff (sF y) • pV M‖ := norm_sub_le _ _
    _ = ‖y‖ + |cutoff (sF y)| * ‖pV M‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖y‖ + (‖eV d‖ * ‖y‖ + 1) * ‖pV M‖ := by
        gcongr; exact (abs_cutoff_le _).trans (by linarith [abs_sF_le y])
    _ = _ := by ring

lemma norm_duF_le (y v : E d) : ‖duF M y v‖ ≤ (1 + ‖eV d‖ * ‖pV M‖) * ‖v‖ := by
  calc ‖duF M y v‖ ≤ ‖v‖ + ‖(cut1 (sF y) * sF v) • pV M‖ := norm_sub_le _ _
    _ = ‖v‖ + |cut1 (sF y)| * |sF v| * ‖pV M‖ := by rw [norm_smul, Real.norm_eq_abs, abs_mul]
    _ ≤ ‖v‖ + 1 * (‖eV d‖ * ‖v‖) * ‖pV M‖ := by
        gcongr
        · rw [abs_of_nonneg (cut1_nonneg _)]; exact cut1_le_one _
        · exact abs_sF_le v
    _ = _ := by ring

lemma norm_dduF_le (y w v : E d) :
    ‖dduF M y w v‖ ≤ 2 * (‖eV d‖ * ‖w‖) * (‖eV d‖ * ‖v‖) * ‖pV M‖ := by
  rw [dduF, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul]
  gcongr
  · rw [abs_of_nonneg (cut2_nonneg _)]; exact cut2_le _
  · exact abs_sF_le w
  · exact abs_sF_le v

lemma abs_inner_QL' (a b : E d) : |⟪a, QL Q b⟫| ≤ ‖QL Q‖ * ‖a‖ * ‖b‖ := by
  rw [real_inner_comm]
  calc |⟪QL Q b, a⟫| ≤ ‖QL Q‖ * ‖b‖ * ‖a‖ := abs_inner_QL Q b a
    _ = _ := by ring

variable (κ c2 : ℝ)

lemma D2_bound : ∃ CD : ℝ, ∀ (y w v : E d), ‖w‖ ≤ 1 → ‖v‖ ≤ 1 →
    |D2form M Q κ y w v| ≤ CD * (1 + ‖y‖) := by
  set nE := ‖eV d‖; set nP := ‖pV M‖; set nQ := ‖QL Q‖
  have hnE : 0 ≤ nE := norm_nonneg _
  have hnP : 0 ≤ nP := norm_nonneg _
  have hnQ : 0 ≤ nQ := norm_nonneg _
  set k := 1 + nE * nP
  have hk : 0 ≤ k := by positivity
  set Cu := nP + k
  refine ⟨2 * nE ^ 2 + |κ| * (2 * (nQ * k * k) + 2 * (nQ * (2 * nE * nE * nP) * Cu)), ?_⟩
  intro y w v hw hv
  have hY : 0 ≤ ‖y‖ := norm_nonneg _
  have hdv : ‖duF M y v‖ ≤ k := (norm_duF_le M y v).trans (by nlinarith [norm_nonneg v])
  have hdw : ‖duF M y w‖ ≤ k := (norm_duF_le M y w).trans (by nlinarith [norm_nonneg w])
  have hdd : ‖dduF M y w v‖ ≤ 2 * nE * nE * nP := by
    have := norm_dduF_le M y w v
    have h1 : nE * ‖w‖ ≤ nE := by nlinarith [norm_nonneg w]
    have h2 : nE * ‖v‖ ≤ nE := by nlinarith [norm_nonneg v]
    calc _ ≤ 2 * (nE * ‖w‖) * (nE * ‖v‖) * nP := this
      _ ≤ 2 * nE * nE * nP := by
        have := mul_le_mul h1 h2 (by positivity) hnE
        nlinarith
  have hu : ‖uF M y‖ ≤ Cu * (1 + ‖y‖) := by
    have := norm_uF_le M y
    calc _ ≤ nP + k * ‖y‖ := this
      _ ≤ Cu * (1 + ‖y‖) := by nlinarith
  have hsw : |sF w| ≤ nE := (abs_sF_le w).trans (by nlinarith [norm_nonneg w])
  have hsv : |sF v| ≤ nE := (abs_sF_le v).trans (by nlinarith [norm_nonneg v])
  have t1 : |2 * sF w * sF v| ≤ 2 * nE ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hsw hsv (abs_nonneg _) hnE
    nlinarith
  have t2 : |⟪duF M y v, QL Q (duF M y w)⟫| ≤ nQ * k * k := by
    have := abs_inner_QL' Q (duF M y v) (duF M y w)
    calc _ ≤ nQ * ‖duF M y v‖ * ‖duF M y w‖ := this
      _ ≤ nQ * k * k := by gcongr
  have t3 : |⟪duF M y w, QL Q (duF M y v)⟫| ≤ nQ * k * k := by
    have := abs_inner_QL' Q (duF M y w) (duF M y v)
    calc _ ≤ nQ * ‖duF M y w‖ * ‖duF M y v‖ := this
      _ ≤ nQ * k * k := by gcongr
  have t4 : |⟪dduF M y w v, QL Q (uF M y)⟫| ≤ nQ * (2 * nE * nE * nP) * (Cu * (1 + ‖y‖)) := by
    have := abs_inner_QL' Q (dduF M y w v) (uF M y)
    calc _ ≤ nQ * ‖dduF M y w v‖ * ‖uF M y‖ := this
      _ ≤ _ := by gcongr
  have t5 : |⟪uF M y, QL Q (dduF M y w v)⟫| ≤ nQ * (2 * nE * nE * nP) * (Cu * (1 + ‖y‖)) := by
    have := abs_inner_QL' Q (uF M y) (dduF M y w v)
    calc _ ≤ nQ * ‖uF M y‖ * ‖dduF M y w v‖ := this
      _ ≤ nQ * (Cu * (1 + ‖y‖)) * (2 * nE * nE * nP) := by gcongr
      _ = _ := by ring
  have hsum : |⟪duF M y v, QL Q (duF M y w)⟫ + ⟪dduF M y w v, QL Q (uF M y)⟫ +
      (⟪uF M y, QL Q (dduF M y w v)⟫ + ⟪duF M y w, QL Q (duF M y v)⟫)| ≤
      2 * (nQ * k * k) + 2 * (nQ * (2 * nE * nE * nP) * Cu) * (1 + ‖y‖) := by
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_
    nlinarith
  unfold D2form
  have hk2 : 0 ≤ nQ * k * k := by positivity
  have hk3 : 0 ≤ nQ * (2 * nE * nE * nP) * Cu := by positivity
  have := mul_le_mul_of_nonneg_left hsum (abs_nonneg κ)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul κ]
  have hfin := add_le_add t1 this
  refine hfin.trans ?_
  nlinarith [mul_nonneg (sq_nonneg nE) hY, mul_nonneg (mul_nonneg (abs_nonneg κ) hk2) hY]

lemma Dform_bound : ∃ CG > 0, ∀ (y v : E d), |Dform M Q κ y v| ≤ CG * (1 + ‖y‖) * ‖v‖ := by
  set nE := ‖eV d‖; set nP := ‖pV M‖; set nQ := ‖QL Q‖
  have hnE : 0 ≤ nE := norm_nonneg _
  have hnP : 0 ≤ nP := norm_nonneg _
  have hnQ : 0 ≤ nQ := norm_nonneg _
  set k := 1 + nE * nP
  have hk : 0 ≤ k := by positivity
  set Cu := nP + k
  refine ⟨2 * nE ^ 2 + 2 * |κ| * nQ * k * Cu + 1, by positivity, fun y v => ?_⟩
  have hY : 0 ≤ ‖y‖ := norm_nonneg _
  have hV : 0 ≤ ‖v‖ := norm_nonneg _
  have hu : ‖uF M y‖ ≤ Cu * (1 + ‖y‖) := by
    have := norm_uF_le M y
    calc _ ≤ nP + k * ‖y‖ := this
      _ ≤ Cu * (1 + ‖y‖) := by nlinarith
  have hd : ‖duF M y v‖ ≤ k * ‖v‖ := norm_duF_le M y v
  have t1 : |2 * sF y * sF v| ≤ 2 * nE ^ 2 * (1 + ‖y‖) * ‖v‖ := by
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul (abs_sF_le y) (abs_sF_le v) (abs_nonneg _) (by positivity)
    nlinarith
  have t2 : |⟪duF M y v, QL Q (uF M y)⟫| ≤ nQ * (k * ‖v‖) * (Cu * (1 + ‖y‖)) := by
    have := abs_inner_QL' Q (duF M y v) (uF M y)
    calc _ ≤ nQ * ‖duF M y v‖ * ‖uF M y‖ := this
      _ ≤ _ := by gcongr
  have t3 : |⟪uF M y, QL Q (duF M y v)⟫| ≤ nQ * (k * ‖v‖) * (Cu * (1 + ‖y‖)) := by
    have := abs_inner_QL' Q (uF M y) (duF M y v)
    calc _ ≤ nQ * ‖uF M y‖ * ‖duF M y v‖ := this
      _ ≤ nQ * (Cu * (1 + ‖y‖)) * (k * ‖v‖) := by gcongr
      _ = _ := by ring
  unfold Dform
  have h23 := (abs_add_le (⟪duF M y v, QL Q (uF M y)⟫) (⟪uF M y, QL Q (duF M y v)⟫)).trans
    (add_le_add t2 t3)
  have := mul_le_mul_of_nonneg_left h23 (abs_nonneg κ)
  have hpos : 0 ≤ (1 + ‖y‖) * ‖v‖ := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul κ]
  refine (add_le_add t1 this).trans ?_
  have e : |κ| * (nQ * (k * ‖v‖) * (Cu * (1 + ‖y‖)) + nQ * (k * ‖v‖) * (Cu * (1 + ‖y‖))) =
      (2 * |κ| * nQ * k * Cu) * ((1 + ‖y‖) * ‖v‖) := by ring
  rw [e]
  nlinarith

end LyapB


-- ===== J_Main =====

open GPhNGIDiffusion.EMError Filter Topology Matrix
open scoped RealInnerProductSpace

namespace LyapB

variable {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ)

lemma V_bounds (hQ : Q.PosDef) (κ : ℝ) (hκ : 0 < κ) :
    ∃ c2 > 0, ∃ a > 0, ∃ A > 0, ∃ B > 0, ∀ y : E d,
      a * ‖y‖ ^ 2 + 1 ≤ Vf M Q κ c2 y ∧ Vf M Q κ c2 y ≤ A * ‖y‖ ^ 2 + B := by
  obtain ⟨lam, hlam, hQc⟩ := posDef_coercive Q hQ
  set nE := ‖eV d‖; set nP := ‖pV M‖; set nQ := ‖QL Q‖
  have hnE : 0 ≤ nE := norm_nonneg _
  have hnP : 0 ≤ nP := norm_nonneg _
  have hnQ : 0 ≤ nQ := norm_nonneg _
  set k := 1 + nE * nP
  have hk : 0 ≤ k := by positivity
  set m := min 1 (κ * lam)
  have hm : 0 < m := lt_min one_pos (by positivity)
  set a := m / (3 * (1 + nP ^ 2))
  have ha : 0 < a := by positivity
  set c2 := 3 * a * nP ^ 2 + 1
  refine ⟨c2, by positivity, a, ha, nE ^ 2 + 2 * κ * nQ * k ^ 2 + 1, by positivity,
    2 * κ * nQ * nP ^ 2 + c2 + 1, by positivity, fun y => ⟨?_, ?_⟩⟩
  · -- lower bound
    set s := sF y
    set u := uF M y
    have hQu : lam * ‖u‖ ^ 2 ≤ ⟪u, QL Q u⟫ := hQc u
    have hyu : ‖y‖ ≤ ‖u‖ + (|s| + 1) * nP := by
      have : y = u + cutoff s • pV M := by simp [u, uF, s]
      calc ‖y‖ = ‖u + cutoff s • pV M‖ := by rw [← this]
        _ ≤ ‖u‖ + |cutoff s| * nP := by
          refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u‖ + (|s| + 1) * nP := by gcongr; exact abs_cutoff_le s
    have hy2 : ‖y‖ ^ 2 ≤ 3 * (1 + nP ^ 2) * (‖u‖ ^ 2 + s ^ 2) + 3 * nP ^ 2 := by
      have h0 : ‖y‖ ^ 2 ≤ (‖u‖ + (|s| + 1) * nP) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyu 2
      have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
      nlinarith [sq_nonneg (‖u‖ - |s| * nP), sq_nonneg (‖u‖ - nP), sq_nonneg (|s| * nP - nP),
        sq_nonneg nP, mul_nonneg (sq_nonneg nP) (sq_nonneg s)]
    have hm1 : m ≤ 1 := min_le_left _ _
    have hm2 : m ≤ κ * lam := min_le_right _ _
    have hmu : m * (‖u‖ ^ 2 + s ^ 2) ≤ s ^ 2 + κ * ⟪u, QL Q u⟫ := by
      have := mul_le_mul_of_nonneg_left hQu hκ.le
      nlinarith [mul_le_mul_of_nonneg_right hm1 (sq_nonneg s),
        mul_le_mul_of_nonneg_right hm2 (sq_nonneg ‖u‖)]
    have hay : a * ‖y‖ ^ 2 ≤ m * (‖u‖ ^ 2 + s ^ 2) + 3 * a * nP ^ 2 := by
      have hpos : 0 < 3 * (1 + nP ^ 2) := by positivity
      have : a * (3 * (1 + nP ^ 2)) = m := by simp only [a]; field_simp
      nlinarith [mul_le_mul_of_nonneg_left hy2 ha.le]
    show a * ‖y‖ ^ 2 + 1 ≤ s ^ 2 + κ * ⟪u, QL Q u⟫ + c2
    linarith
  · -- upper bound
    set s := sF y
    set u := uF M y
    have hs : s ^ 2 ≤ nE ^ 2 * ‖y‖ ^ 2 := by
      have := abs_sF_le y
      have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs, mul_pow] at h2; exact h2
    have hu : ‖u‖ ≤ nP + k * ‖y‖ := norm_uF_le M y
    have hu2 : ‖u‖ ^ 2 ≤ 2 * nP ^ 2 + 2 * k ^ 2 * ‖y‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hu 2
      nlinarith [sq_nonneg (nP - k * ‖y‖)]
    have hQu : ⟪u, QL Q u⟫ ≤ nQ * ‖u‖ ^ 2 := by
      have := abs_inner_QL' Q u u
      have h' := le_abs_self ⟪u, QL Q u⟫
      nlinarith
    have : κ * ⟪u, QL Q u⟫ ≤ κ * (nQ * (2 * nP ^ 2 + 2 * k ^ 2 * ‖y‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hκ.le
      exact hQu.trans (mul_le_mul_of_nonneg_left hu2 hnQ)
    show s ^ 2 + κ * ⟪u, QL Q u⟫ + c2 ≤ _
    nlinarith

lemma gradient_bound (κ c2 : ℝ) : ∃ C > 0, ∀ y : E d,
    ‖gradient (Vf M Q κ c2) y‖ ≤ C * (1 + ‖y‖) := by
  obtain ⟨CG, hCG, hD⟩ := Dform_bound M Q κ
  refine ⟨CG, hCG, fun y => ?_⟩
  unfold gradient
  rw [LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [fderiv_Vf, Real.norm_eq_abs]
  exact hD y v

theorem main (hQ : Q.PosDef)
    (h1 : (Q * M.R + M.Rᵀ * Q).PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) :
    ∃ κ c2 c₁ c₁' : ℝ, 0 < κ ∧ 0 < c2 ∧ IsLyapunovFn M (lyapunovA4 M Q κ c2) c₁ c₁' := by
  obtain ⟨κ, hκ, c, hc, K0, K1, hG⟩ := G_bound M Q hQ h1 h2
  obtain ⟨CD, hCD⟩ := D2_bound M Q κ
  obtain ⟨c2, hc2, a, ha, A, hA, B, hB, hV⟩ := V_bounds M Q hQ κ hκ
  obtain ⟨CG, hCG, hgrad⟩ := gradient_bound M Q κ c2
  set S := M.σ * M.σᵀ
  set SS := ∑ i, ∑ j, |S i j|
  have hSS : 0 ≤ SS := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set K0' := K0 + (1/2) * SS * CD
  set K1' := K1 + (1/2) * SS * CD
  set c₁ := c / (2 * A)
  set c₁' := |K0' + K1' ^ 2 / (2 * c) + c * B / (2 * A)| + 1
  refine ⟨κ, c2, c₁, c₁', hκ, hc2, ?_⟩
  rw [lyapunovA4_eq]
  refine ⟨contDiff_Vf M Q κ c2, fun y => ?_, ⟨a, A, B, ha, hA, hB, fun y => ?_⟩,
    ⟨CG, hCG, hgrad⟩, by positivity, by positivity, fun y => ?_⟩
  · have := (hV y).1; nlinarith [sq_nonneg ‖y‖]
  · exact ⟨by linarith [(hV y).1], (hV y).2⟩
  · -- the drift condition (A.7)
    have hY : 0 ≤ ‖y‖ := norm_nonneg _
    have hsum : (1 / 2) * ∑ i, ∑ j, S i j * partial2 (Vf M Q κ c2) i j y ≤
        (1/2) * SS * CD * (1 + ‖y‖) := by
      have hterm : ∀ i j, S i j * partial2 (Vf M Q κ c2) i j y ≤ |S i j| * (CD * (1 + ‖y‖)) := by
        intro i j
        rw [partial2_Vf]
        have hb := hCD y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          (by simp) (by simp)
        exact abs_mul_le_of (le_refl _) hb
      have : ∑ i, ∑ j, S i j * partial2 (Vf M Q κ c2) i j y ≤
          ∑ i, ∑ j, |S i j| * (CD * (1 + ‖y‖)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      have e : ∑ i, ∑ j, |S i j| * (CD * (1 + ‖y‖)) = SS * (CD * (1 + ‖y‖)) := by
        simp only [SS, Finset.sum_mul]
      rw [e] at this
      linarith
    have hgen : generator M.drift M.σ (Vf M Q κ c2) y ≤ -c * ‖y‖ ^ 2 + K0' + K1' * ‖y‖ := by
      unfold generator
      rw [inner_gradient_Vf]
      have := hG y
      simp only [K0', K1']
      nlinarith
    have hK1 : K1' * ‖y‖ ≤ c / 2 * ‖y‖ ^ 2 + K1' ^ 2 / (2 * c) := by
      have h0 : 0 ≤ (c * ‖y‖ - K1') ^ 2 := sq_nonneg _
      have : K1' * ‖y‖ * (2 * c) ≤ (c / 2 * ‖y‖ ^ 2 + K1' ^ 2 / (2 * c)) * (2 * c) := by
        have e : (c / 2 * ‖y‖ ^ 2 + K1' ^ 2 / (2 * c)) * (2 * c) = c ^ 2 * ‖y‖ ^ 2 + K1' ^ 2 := by
          field_simp
        rw [e]; nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hVy := (hV y).2
    have hyV : c / 2 * ‖y‖ ^ 2 ≥ c₁ * Vf M Q κ c2 y - c * B / (2 * A) := by
      have : c₁ * Vf M Q κ c2 y ≤ c₁ * (A * ‖y‖ ^ 2 + B) :=
        mul_le_mul_of_nonneg_left hVy (by positivity)
      have e : c₁ * (A * ‖y‖ ^ 2 + B) = c / 2 * ‖y‖ ^ 2 + c * B / (2 * A) := by
        simp only [c₁]; field_simp
      linarith
    have habs := le_abs_self (K0' + K1' ^ 2 / (2 * c) + c * B / (2 * A))
    linarith

end LyapB


open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d) (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosDef)
    (h1 : (Q * M.R + M.Rᵀ * Q).PosDef)
    (h2 : (Q * ((1 - Matrix.of (fun i (_ : Fin d) => M.p i)) * M.R)
        + (M.Rᵀ * (1 - Matrix.of (fun (_ : Fin d) j => M.p j))) * Q).PosSemidef) :
    ∃ κ c2 c₁ c₁' : ℝ, 0 < κ ∧ 0 < c2 ∧ IsLyapunovFn M (lyapunovA4 M Q κ c2) c₁ c₁' :=
  LyapB.main M Q hQ h1 h2
