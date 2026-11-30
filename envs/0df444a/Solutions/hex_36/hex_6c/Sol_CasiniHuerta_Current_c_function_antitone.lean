-- Prove2me | solution 1 for CasiniHuerta.Current.c_function_antitone
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:09.801476+00:00
-- url     : https://prove2.me/submissions/a9c95966-8f39-42a2-8454-359cb92d5eb7

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

section  -- helper module CHGoalHelpers
namespace CHGoalHelpers
open CasiniHuerta.Current

theorem minkowski_diff {D : ℕ} :
    Differentiable ℝ (fun s : Fin D → ℝ => minkowski s s) := by
  unfold minkowski; fun_prop

theorem biCurrent_diff {D : ℕ} (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (s : Fin D → ℝ) (hs : IsSpacelike s) (μ ν : Fin D) :
    DifferentiableAt ℝ (fun s' => biCurrent D F G s' μ ν) s := by
  have hq := (minkowski_diff (D := D)) s
  have hqs : (0:ℝ) < minkowski s s := hs
  have hsq : DifferentiableAt ℝ (fun s' : Fin D → ℝ => lorentzLength s') s := by
    unfold lorentzLength; exact hq.sqrt hqs.ne'
  have hl : 0 < lorentzLength s := Real.sqrt_pos.mpr hqs
  have hGc : DifferentiableAt ℝ (fun s' : Fin D → ℝ => G (lorentzLength s')) s :=
    (hG _ hl).comp s hsq
  have hFc : DifferentiableAt ℝ (fun s' : Fin D → ℝ => F (lorentzLength s')) s :=
    (hF _ hl).comp s hsq
  have h1 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => minkowski s' s' ^ D) s := by fun_prop
  have h2 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => minkowski s' s' ^ (D-1)) s := by fun_prop
  have h3 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => s' μ * s' ν) s := by fun_prop
  have h4 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => s' μ * s' ν / minkowski s' s' ^ D) s := by
    fun_prop (disch := exact pow_ne_zero _ hqs.ne')
  have h5 : DifferentiableAt ℝ (fun s' : Fin D → ℝ => metric μ ν / minkowski s' s' ^ (D-1)) s := by
    fun_prop (disch := exact pow_ne_zero _ hqs.ne')
  exact (h4.mul hGc).sub (h5.mul hFc)

end CHGoalHelpers

namespace CHGoalHelpers
open CasiniHuerta.Current Filter

theorem fderiv_line {D : ℕ} (f : (Fin D → ℝ) → ℝ) (s v : Fin D → ℝ) (hf : DifferentiableAt ℝ f s)
    (c : ℝ) (h : HasDerivAt (fun t : ℝ => f (s + t • v)) c 0) : fderiv ℝ f s v = c := by
  have hl : HasDerivAt (fun t : ℝ => s + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add s
  have h2 : HasDerivAt (fun t : ℝ => f (s + t • v)) (fderiv ℝ f s v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  exact h2.unique h

theorem metricSign_one {D : ℕ} (i1 : Fin D) (h : i1.val = 1) : metricSign i1 = 1 := by
  simp [metricSign, h]

theorem mink_single {D : ℕ} (i1 : Fin D) (h : i1.val = 1) (x : ℝ) :
    minkowski (Pi.single i1 x) (Pi.single i1 x) = x ^ 2 := by
  unfold minkowski
  rw [Fintype.sum_eq_single i1]
  · simp [metricSign_one i1 h]; ring
  · intro μ hμ; simp [Pi.single_apply, hμ]

theorem len_single {D : ℕ} (i1 : Fin D) (h : i1.val = 1) (x : ℝ) (hx : 0 < x) :
    lorentzLength (Pi.single i1 x) = x := by
  unfold lorentzLength; rw [mink_single i1 h, Real.sqrt_sq hx.le]

theorem pos_imp {D : ℕ} [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ) (l : ℝ) (hl : 0 < l)
    (hpos : IsLightConePositiveAt D F G (Pi.single (⟨1, by omega⟩ : Fin D) l)) :
    G l ≤ 2 * F l := by
  set i1 : Fin D := ⟨1, by omega⟩ with hi1
  have h1 : i1.val = 1 := rfl
  have h0ne : (0 : Fin D) ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i1] at this
  have hs0 : metricSign (0 : Fin D) = -1 := by simp [metricSign]
  have hs1 : metricSign i1 = 1 := metricSign_one i1 h1
  set η₁ : Fin D → ℝ := Pi.single 0 1 + Pi.single i1 1
  set η₂ : Fin D → ℝ := Pi.single 0 1 - Pi.single i1 1
  have hm1 : η₁ ∈ futureLightCone D := by
    refine ⟨by simp [η₁, Pi.single_apply, h0ne], ?_⟩
    unfold minkowski
    rw [Fintype.sum_eq_add 0 i1 h0ne]
    · simp [η₁, hs0, hs1, h0ne, h0ne.symm]
    · rintro x ⟨hx0, hx1⟩; simp [η₁, Pi.single_apply, hx0, hx1]
  have hm2 : η₂ ∈ futureLightCone D := by
    refine ⟨by simp [η₂, Pi.single_apply, h0ne], ?_⟩
    unfold minkowski
    rw [Fintype.sum_eq_add 0 i1 h0ne]
    · simp [η₂, hs0, hs1, h0ne, h0ne.symm]
    · rintro x ⟨hx0, hx1⟩; simp [η₂, Pi.single_apply, hx0, hx1]
  have H := hpos η₁ hm1 η₂ hm2
  have hz : ∀ x : Fin D, x ≠ 0 ∧ x ≠ i1 → lower η₁ x = 0 := by
    rintro x ⟨hx0, hx1⟩; simp [lower, η₁, Pi.single_apply, hx0, hx1]
  have hz2 : ∀ x : Fin D, x ≠ 0 ∧ x ≠ i1 → lower η₂ x = 0 := by
    rintro x ⟨hx0, hx1⟩; simp [lower, η₂, Pi.single_apply, hx0, hx1]
  rw [Fintype.sum_eq_add 0 i1 h0ne] at H
  swap
  · intro x hx; simp [hz x hx]
  rw [Fintype.sum_eq_add 0 i1 h0ne, Fintype.sum_eq_add 0 i1 h0ne] at H
  rotate_left
  · intro x hx; simp [hz2 x hx]
  · intro x hx; simp [hz2 x hx]
  have hm : minkowski (Pi.single i1 l) (Pi.single i1 l) = l ^ 2 := mink_single i1 h1 l
  have hL : lorentzLength (Pi.single i1 l) = l := len_single i1 h1 l hl
  simp only [biCurrent, hm, hL] at H
  have a1 : lower η₁ 0 = -1 := by simp [lower, η₁, hs0, h0ne]
  have a2 : lower η₁ i1 = 1 := by simp [lower, η₁, hs1, h0ne.symm]
  have a3 : lower η₂ 0 = -1 := by simp [lower, η₂, hs0, h0ne]
  have a4 : lower η₂ i1 = -1 := by simp [lower, η₂, hs1, h0ne.symm]
  have b1 : metric (0 : Fin D) 0 = -1 := by simp [metric, hs0]
  have b2 : metric (0 : Fin D) i1 = 0 := by simp [metric, h0ne]
  have b3 : metric i1 (0 : Fin D) = 0 := by simp [metric, h0ne.symm]
  have b4 : metric i1 i1 = 1 := by simp [metric, hs1]
  have c1 : (Pi.single i1 l : Fin D → ℝ) 0 = 0 := by simp [h0ne]
  have c2 : (Pi.single i1 l : Fin D → ℝ) i1 = l := by simp
  rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2] at H
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl] at H
  have hP : (0:ℝ) < (l^2)^(n+1) := by positivity
  have : l * l / (l ^ 2) ^ (n + 2) = 1 / (l^2)^(n+1) := by
    field_simp; ring
  rw [this] at H
  have H2 : 0 ≤ (2 * F l - G l) / (l^2)^(n+1) := by
    convert H using 1; field_simp; ring
  have := (div_nonneg_iff.mp H2)
  rcases this with ⟨h, _⟩ | ⟨_, h⟩
  · linarith
  · linarith


end CHGoalHelpers

namespace CHGoalHelpers
open CasiniHuerta.Current Filter Topology

theorem single_add_self {D : ℕ} (i1 : Fin D) (l t : ℝ) :
    (Pi.single i1 l : Fin D → ℝ) + t • Pi.single i1 1 = Pi.single i1 (l + t) := by
  funext x; by_cases h : x = i1 <;> simp [Pi.single_apply, h]

theorem mink_two {D : ℕ} (i1 μ : Fin D) (h : i1.val = 1) (hμ : μ ≠ i1) (l t : ℝ) :
    minkowski ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1)
      ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1) = l ^ 2 + metricSign μ * t ^ 2 := by
  unfold minkowski
  rw [Fintype.sum_eq_add i1 μ hμ.symm]
  · simp [metricSign_one i1 h, hμ, hμ.symm]; ring
  · rintro x ⟨h1, h2⟩; simp [Pi.single_apply, h1, h2]

/-- The diagonal term. -/
theorem deriv_diag {D : ℕ} (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (i1 : Fin D) (h1 : i1.val = 1) (l : ℝ) (hl : 0 < l) :
    HasDerivAt (fun t : ℝ => biCurrent D F G ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single i1 1) i1 i1)
      ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l) 0 := by
  have hC : DifferentiableAt ℝ (cFunction F G) l := (hG l hl).sub (hF l hl)
  have hP : HasDerivAt (fun x : ℝ => (x ^ 2) ^ (D - 1))
      (((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) l := by
    have := (hasDerivAt_pow (D - 1) (l ^ 2)).comp l ((hasDerivAt_pow 2 l))
    simpa [Function.comp_def] using this
  have hP0 : (l ^ 2) ^ (D - 1) ≠ 0 := by positivity
  have hφ : HasDerivAt (fun x : ℝ => ((x ^ 2) ^ (D - 1))⁻¹ * cFunction F G x)
      ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l) l :=
    (hP.inv hP0).mul hC.hasDerivAt
  have hφ' : HasDerivAt (fun t : ℝ => (((l + t) ^ 2) ^ (D - 1))⁻¹ * cFunction F G (l + t))
      ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l) 0 := by
    have := HasDerivAt.comp_const_add l 0 (by simpa using hφ)
    simpa using this
  apply hφ'.congr_of_eventuallyEq
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), 0 < l + t := by
    have : Set.Ioi (-l) ∈ 𝓝 (0:ℝ) := Ioi_mem_nhds (by linarith)
    filter_upwards [this] with t ht; simp at ht; linarith
  filter_upwards [hev] with t ht
  rw [single_add_self]
  simp only [biCurrent, mink_single i1 h1, len_single i1 h1 _ ht, cFunction]
  have hs1 : metric i1 i1 = 1 := by simp [metric, metricSign_one i1 h1]
  simp only [Pi.single_eq_same, hs1]
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl]
  have : (0:ℝ) < l + t := ht
  field_simp
  ring

theorem deriv_off {D : ℕ} (F G : ℝ → ℝ)
    (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (i1 μ : Fin D) (h1 : i1.val = 1) (hμ : μ ≠ i1) (l : ℝ) (hl : 0 < l) :
    HasDerivAt (fun t : ℝ => biCurrent D F G ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1) μ i1)
      (l / (l ^ 2) ^ D * G l) 0 := by
  set σ := metricSign μ
  set k : ℝ → ℝ := fun t => l / (l ^ 2 + σ * t ^ 2) ^ D * G (Real.sqrt (l ^ 2 + σ * t ^ 2)) with hk
  have heq : (fun t : ℝ => biCurrent D F G ((Pi.single i1 l : Fin D → ℝ) + t • Pi.single μ 1) μ i1)
      = fun t => t * k t := by
    funext t
    simp only [biCurrent, lorentzLength, mink_two i1 μ h1 hμ l t, hk]
    have hm : metric μ i1 = 0 := by simp [metric, hμ]
    simp [hm, hμ, hμ.symm]
    ring
  have hq : DifferentiableAt ℝ (fun t : ℝ => l ^ 2 + σ * t ^ 2) 0 := by fun_prop
  have hq0 : (0:ℝ) < l ^ 2 + σ * 0 ^ 2 := by simp; positivity
  have hsq : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (l ^ 2 + σ * t ^ 2)) 0 := hq.sqrt hq0.ne'
  have hsq0 : Real.sqrt (l ^ 2 + σ * 0 ^ 2) = l := by simp [Real.sqrt_sq hl.le]
  have hGc : DifferentiableAt ℝ (fun t : ℝ => G (Real.sqrt (l ^ 2 + σ * t ^ 2))) 0 := by
    apply DifferentiableAt.comp (g := G) 0 _ hsq
    rw [hsq0]; exact hG l hl
  have hk1 : DifferentiableAt ℝ (fun t : ℝ => l / (l ^ 2 + σ * t ^ 2) ^ D) 0 := by
    fun_prop (disch := exact pow_ne_zero _ hq0.ne')
  have hkd : DifferentiableAt ℝ k 0 := hk1.mul hGc
  rw [heq]
  have : HasDerivAt (fun t : ℝ => t * k t) (1 * k 0 + 0 * deriv k 0) 0 :=
    (hasDerivAt_id' (0:ℝ)).mul hkd.hasDerivAt
  convert this using 1
  simp [hk, Real.sqrt_sq hl.le]

theorem cons_imp {D : ℕ} (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hcons : IsConserved D F G) : ConservationODE D F G := by
  intro l hl
  set i1 : Fin D := ⟨1, by omega⟩
  have h1 : i1.val = 1 := rfl
  set s : Fin D → ℝ := Pi.single i1 l
  have hs : IsSpacelike s := by
    show 0 < minkowski s s
    rw [mink_single i1 h1]; positivity
  have H := hcons s hs i1
  have hterm : ∀ μ : Fin D, partialDeriv (fun s' => biCurrent D F G s' μ i1) μ s =
      if μ = i1 then
        ((-(((D - 1 : ℕ) : ℝ) * (l ^ 2) ^ (D - 1 - 1) * (2 * l)) / ((l ^ 2) ^ (D - 1)) ^ 2) * cFunction F G l
        + ((l ^ 2) ^ (D - 1))⁻¹ * deriv (cFunction F G) l)
      else l / (l ^ 2) ^ D * G l := by
    intro μ
    unfold partialDeriv
    split_ifs with hμ
    · subst hμ
      exact fderiv_line _ _ _ (biCurrent_diff F G hF hG s hs _ _) _ (deriv_diag hD F G hF hG _ h1 l hl)
    · exact fderiv_line _ _ _ (biCurrent_diff F G hF hG s hs _ _) _ (deriv_off F G hG i1 μ h1 hμ l hl)
  simp only [hterm] at H
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1)] at H
  rw [Finset.sum_congr rfl (g := fun _ => l / (l ^ 2) ^ D * G l)] at H
  swap
  · intro x hx; simp [Finset.ne_of_mem_erase hx]
  simp only [if_pos rfl, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 from rfl, show n + 1 - 1 = n from rfl] at H
  simp only [cFunction] at H ⊢
  push_cast at H ⊢
  have hl2 : (0:ℝ) < l ^ 2 := by positivity
  field_simp at H
  set C' := deriv (cFunction F G) l
  set X := (l ^ 2) ^ n with hX
  have hX0 : 0 < X := by positivity
  have e1 : (l ^ 2) ^ (n + 1) = X * l ^ 2 := by rw [pow_succ]
  have e2 : (l ^ 2) ^ (n + 2) = X * l ^ 4 := by rw [pow_succ, pow_succ, hX]; ring
  rw [e1, e2] at H
  have e : (X ^ 2 * l ^ 5) * (l * C' + ((n:ℝ) + 1) * (2 * F l - G l)) = 0 := by
    linear_combination H
  have hne : X ^ 2 * l ^ 5 ≠ 0 := by positivity
  have br := (mul_eq_zero.mp e).resolve_left hne
  rw [eq_div_iff hl.ne']
  linear_combination br

end CHGoalHelpers
end

open CasiniHuerta.Current

theorem solution (D : ℕ) [NeZero D] (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hcons : IsConserved D F G) (hpos : IsLightConePositive D F G) :
    (∀ l : ℝ, 0 < l → deriv (cFunction F G) l ≤ 0) ∧ AntitoneOn (cFunction F G) (Set.Ioi 0) := by
  have hode := CHGoalHelpers.cons_imp hD F G hF hG hcons
  have hd : ∀ l : ℝ, 0 < l → deriv (cFunction F G) l ≤ 0 := by
    intro l hl
    have hs : IsSpacelike (Pi.single (⟨1, by omega⟩ : Fin D) l) := by
      show 0 < minkowski _ _
      rw [CHGoalHelpers.mink_single _ rfl]; positivity
    have h2 := CHGoalHelpers.pos_imp hD F G l hl (hpos _ hs)
    rw [hode l hl]
    have hD1 : (1:ℝ) ≤ (D:ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
    apply div_nonpos_of_nonpos_of_nonneg _ hl.le
    nlinarith
  refine ⟨hd, ?_⟩
  have hdiff : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ (cFunction F G) l :=
    fun l hl => (hG l hl).sub (hF l hl)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hdiff x hx).differentiableWithinAt
  · rw [interior_Ioi]; exact hd
