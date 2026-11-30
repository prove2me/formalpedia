-- Prove2me | solution 1 for CasiniHuerta.Current.h_potential_form
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:21.139569+00:00
-- url     : https://prove2.me/submissions/735f8159-f45b-4d1a-a9be-256bd77bf18a

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction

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

section  -- helper module CHRev
namespace CHRev
open CasiniHuerta.Current CHGoalHelpers

theorem mink_line {D : ℕ} (s v : Fin D → ℝ) (t : ℝ) :
    minkowski (s + t • v) (s + t • v) = minkowski s s + 2 * t * minkowski s v + t ^ 2 * minkowski v v := by
  simp only [minkowski, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem line_deriv (n : ℕ) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (s v : Fin (n+2) → ℝ) (hs : IsSpacelike s) (μ ν : Fin (n+2)) :
    HasDerivAt (fun t : ℝ => biCurrent (n+2) F G (s + t • v) μ ν)
      ((G (lorentzLength s) / (minkowski s s) ^ (n+2)) * (v μ * s ν + s μ * v ν)
       + (-2 * ((n:ℝ)+2) * G (lorentzLength s) / (minkowski s s) ^ (n+3)
          + deriv G (lorentzLength s) / (lorentzLength s * (minkowski s s) ^ (n+2))) * (s μ * s ν * minkowski s v)
       + (2 * ((n:ℝ)+1) * F (lorentzLength s) / (minkowski s s) ^ (n+2)
          - deriv F (lorentzLength s) / (lorentzLength s * (minkowski s s) ^ (n+1))) * (metric μ ν * minkowski s v)) 0 := by
  have hQ : (0:ℝ) < minkowski s s := hs
  set Q := minkowski s s with hQdef
  set m := minkowski s v
  set w := minkowski v v
  set P : ℝ → ℝ := fun t => Q + 2 * t * m + t ^ 2 * w with hP
  have hfun : (fun t : ℝ => biCurrent (n+2) F G (s + t • v) μ ν) =
      fun t => (s μ + t * v μ) * (s ν + t * v ν) / P t ^ (n+2) * G (Real.sqrt (P t))
        - metric μ ν / P t ^ (n+1) * F (Real.sqrt (P t)) := by
    funext t
    simp only [biCurrent, lorentzLength, mink_line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, P]
    rfl
  rw [hfun]
  have hP0 : P 0 = Q := by simp [P]
  have hPd : HasDerivAt P (2 * m) 0 := by
    have := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const m).const_add Q).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const w)
    apply this.congr_deriv
    simp
  have hl : 0 < Real.sqrt (P 0) := by rw [hP0]; exact Real.sqrt_pos.mpr hQ
  have hsq : HasDerivAt (fun t => Real.sqrt (P t)) (2 * m / (2 * Real.sqrt (P 0))) 0 :=
    hPd.sqrt (by rw [hP0]; exact hQ.ne')
  have hGc := (hG _ hl).hasDerivAt.comp (0:ℝ) hsq
  have hFc := (hF _ hl).hasDerivAt.comp (0:ℝ) hsq
  have hnum : HasDerivAt (fun t : ℝ => (s μ + t * v μ) * (s ν + t * v ν))
      ((1 * v μ) * (s ν + 0 * v ν) + (s μ + 0 * v μ) * (1 * v ν)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s μ + t * v μ) (1 * v μ) 0 :=
      ((hasDerivAt_id' (0:ℝ)).mul_const (v μ)).const_add _
    have h2 : HasDerivAt (fun t : ℝ => s ν + t * v ν) (1 * v ν) 0 :=
      ((hasDerivAt_id' (0:ℝ)).mul_const (v ν)).const_add _
    exact h1.mul h2
  have hPn2 := hPd.pow (n+2)
  have hPn1 := hPd.pow (n+1)
  have hne2 : P 0 ^ (n+2) ≠ 0 := by rw [hP0]; positivity
  have hne1 : P 0 ^ (n+1) ≠ 0 := by rw [hP0]; positivity
  have T1 := (hnum.div hPn2 hne2).mul hGc
  have T2 := ((hasDerivAt_const (0:ℝ) (metric μ ν)).div hPn1 hne1).mul hFc
  have T := T1.sub T2
  apply T.congr_deriv
  · simp only [Pi.pow_apply, Pi.div_apply, Pi.mul_apply, Function.comp_apply, hP0, zero_mul, add_zero]
    simp only [lorentzLength, ← hQdef]
    have hl' : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
    push_cast
    field_simp
    ring

theorem mink_e {D : ℕ} (s : Fin D → ℝ) (μ : Fin D) :
    minkowski s (Pi.single μ 1) = metricSign μ * s μ := by
  unfold minkowski
  rw [Fintype.sum_eq_single μ]
  · simp
  · intro x hx; simp [hx]

theorem ode_imp (n : ℕ) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hode : ConservationODE (n+2) F G) : IsConserved (n+2) F G := by
  intro s hs ν
  have hQ : (0:ℝ) < minkowski s s := hs
  set Q := minkowski s s with hQdef
  set l := lorentzLength s with hldef
  have hl : 0 < l := Real.sqrt_pos.mpr hQ
  have hQl : Q = l ^ 2 := by rw [hldef, lorentzLength, Real.sq_sqrt hQ.le]
  set α := G l / Q ^ (n+2)
  set β := -2 * ((n:ℝ)+2) * G l / Q ^ (n+3) + deriv G l / (l * Q ^ (n+2))
  set γ := 2 * ((n:ℝ)+1) * F l / Q ^ (n+2) - deriv F l / (l * Q ^ (n+1))
  have key : ∀ μ, partialDeriv (fun s' => biCurrent (n+2) F G s' μ ν) μ s =
      α * s ν + α * (s μ * (Pi.single μ (1:ℝ) : Fin (n+2) → ℝ) ν) + β * s ν * (metricSign μ * s μ * s μ)
        + γ * (metric μ ν * (metricSign μ * s μ)) := by
    intro μ
    unfold partialDeriv
    rw [fderiv_line _ _ _ (biCurrent_diff F G hF hG s hs _ _) _ (line_deriv n F G hF hG s _ hs μ ν)]
    rw [mink_e]
    simp only [Pi.single_eq_same]
    ring
  rw [Finset.sum_congr rfl (fun μ _ => key μ)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have e1 : ∑ μ : Fin (n+2), s μ * (Pi.single μ (1:ℝ) : Fin (n+2) → ℝ) ν = s ν := by
    rw [Fintype.sum_eq_single ν]
    · simp
    · intro x hx; simp [Pi.single_apply, Ne.symm hx]
  have e2 : ∑ μ : Fin (n+2), metricSign μ * s μ * s μ = Q := rfl
  have e3 : ∑ μ : Fin (n+2), metric μ ν * (metricSign μ * s μ) = s ν := by
    rw [Fintype.sum_eq_single ν]
    · simp only [metric, if_true]
      have : metricSign ν * metricSign ν = 1 := by unfold metricSign; split_ifs <;> norm_num
      linear_combination s ν * this
    · intro x hx; simp [metric, hx]
  have e4 : ∑ μ : Fin (n+2), β * s ν * (metricSign μ * s μ * s μ) = β * s ν * Q := by
    rw [← Finset.mul_sum, e2]
  rw [e1, e3, e2]
  have hd := hode l hl
  have hdiff : deriv (cFunction F G) l = deriv G l - deriv F l := by
    have : cFunction F G = fun x => G x - F x := rfl
    rw [this]; exact deriv_sub (hG l hl) (hF l hl)
  rw [hdiff] at hd
  push_cast at hd
  simp only [α, β, γ]
  rw [hQl]
  field_simp at hd ⊢
  push_cast at hd ⊢
  linear_combination (s ν * l ^ 9 * l ^ (n * 4)) * hd

end CHRev
end

section  -- helper module CHPot
namespace CHPot
open CasiniHuerta.Current CHGoalHelpers CHRev Filter Topology

theorem sq_sign {D : ℕ} (μ : Fin D) : metricSign μ = 1 ∨ metricSign μ = -1 := by
  unfold metricSign; split_ifs <;> simp

theorem spacelike_open {D : ℕ} : IsOpen {s : Fin D → ℝ | IsSpacelike s} :=
  isOpen_lt continuous_const (minkowski_diff (D := D)).continuous

/-- First derivative of `h = H ∘ lorentzLength`. -/
theorem pd_h {D : ℕ} (H : ℝ → ℝ) (hH : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l)
    (s : Fin D → ℝ) (hs : IsSpacelike s) (ν : Fin D) :
    partialDeriv (fun s' => H (lorentzLength s')) ν s =
      deriv H (lorentzLength s) * (metricSign ν * s ν) / lorentzLength s := by
  have hQ : (0:ℝ) < minkowski s s := hs
  have hl : 0 < lorentzLength s := Real.sqrt_pos.mpr hQ
  have hdiff : DifferentiableAt ℝ (fun s' : Fin D → ℝ => H (lorentzLength s')) s := by
    have hsq : DifferentiableAt ℝ (fun s' : Fin D → ℝ => lorentzLength s') s := by
      unfold lorentzLength; exact ((minkowski_diff (D := D)) s).sqrt hQ.ne'
    exact (hH _ hl).comp s hsq
  unfold partialDeriv
  apply fderiv_line _ _ _ hdiff
  set Q := minkowski s s
  set m := minkowski s (Pi.single ν 1)
  set w := minkowski (Pi.single ν (1:ℝ)) (Pi.single ν 1)
  set P : ℝ → ℝ := fun t => Q + 2 * t * m + t ^ 2 * w
  have hfun : (fun t : ℝ => H (lorentzLength (s + t • Pi.single ν 1))) = fun t => H (Real.sqrt (P t)) := by
    funext t; simp only [lorentzLength, mink_line]; rfl
  rw [hfun]
  have hP0 : P 0 = Q := by simp [P]
  have hPd : HasDerivAt P (2 * m) 0 := by
    have := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const m).const_add Q).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const w)
    apply this.congr_deriv
    simp
  have hl' : 0 < Real.sqrt (P 0) := by rw [hP0]; exact Real.sqrt_pos.mpr hQ
  have hsq : HasDerivAt (fun t => Real.sqrt (P t)) (2 * m / (2 * Real.sqrt (P 0))) 0 :=
    hPd.sqrt (by rw [hP0]; exact hQ.ne')
  have := (hH _ hl').hasDerivAt.comp (0:ℝ) hsq
  apply this.congr_deriv
  rw [hP0]
  simp only [m, mink_e, lorentzLength]
  rw [show minkowski s s = Q from rfl]
  have : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  field_simp

theorem pd2 {D : ℕ} (H H2 : ℝ → ℝ) (hH : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l)
    (hH2 : ∀ l : ℝ, 0 < l → HasDerivAt (deriv H) (H2 l) l)
    (s : Fin D → ℝ) (hs : IsSpacelike s) (μ ν : Fin D) :
    partialDeriv (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') μ s =
      metricSign ν * metricSign ν * (H2 (lorentzLength s) * (metricSign μ * s μ) * s ν / lorentzLength s ^ 2
        + deriv H (lorentzLength s) * (Pi.single μ (1:ℝ) : Fin D → ℝ) ν / lorentzLength s
        - deriv H (lorentzLength s) * s ν * (metricSign μ * s μ) / lorentzLength s ^ 3) := by
  have hQ : (0:ℝ) < minkowski s s := hs
  have hl : 0 < lorentzLength s := Real.sqrt_pos.mpr hQ
  set φ : (Fin D → ℝ) → ℝ := fun s' =>
    metricSign ν * (deriv H (lorentzLength s') * (metricSign ν * s' ν) / lorentzLength s')
  have hev : (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') =ᶠ[𝓝 s] φ := by
    filter_upwards [spacelike_open.mem_nhds hs] with s' hs'
    simp only [partialUp, φ, pd_h H hH s' hs' ν]
  unfold partialDeriv
  rw [hev.fderiv_eq]
  have hLd : DifferentiableAt ℝ (fun s' : Fin D → ℝ => lorentzLength s') s := by
    unfold lorentzLength; exact ((minkowski_diff (D := D)) s).sqrt hQ.ne'
  have hdHc : DifferentiableAt ℝ (fun s' : Fin D → ℝ => deriv H (lorentzLength s')) s :=
    (hH2 _ hl).differentiableAt.comp s hLd
  have hφd : DifferentiableAt ℝ φ s := by
    simp only [φ]
    fun_prop (disch := exact hl.ne')
  apply fderiv_line _ _ _ hφd
  set Q := minkowski s s
  set m := minkowski s (Pi.single μ 1)
  set w := minkowski (Pi.single μ (1:ℝ)) (Pi.single μ 1)
  set P : ℝ → ℝ := fun t => Q + 2 * t * m + t ^ 2 * w
  set δ := (Pi.single μ (1:ℝ) : Fin D → ℝ) ν
  have hfun : (fun t : ℝ => φ (s + t • Pi.single μ 1)) = fun t =>
      metricSign ν * (deriv H (Real.sqrt (P t)) * (metricSign ν * (s ν + t * δ)) / Real.sqrt (P t)) := by
    funext t; simp only [φ, lorentzLength, mink_line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl
  rw [hfun]
  have hP0 : P 0 = Q := by simp [P]
  have hPd : HasDerivAt P (2 * m) 0 := by
    have := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const m).const_add Q).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const w)
    apply this.congr_deriv
    simp
  have hl' : 0 < Real.sqrt (P 0) := by rw [hP0]; exact Real.sqrt_pos.mpr hQ
  have hsq : HasDerivAt (fun t => Real.sqrt (P t)) (2 * m / (2 * Real.sqrt (P 0))) 0 :=
    hPd.sqrt (by rw [hP0]; exact hQ.ne')
  have hd1 := (hH2 _ hl').comp (0:ℝ) hsq
  have hu : HasDerivAt (fun t : ℝ => metricSign ν * (s ν + t * δ)) (metricSign ν * (1 * δ)) 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const δ).const_add (s ν)).const_mul _
  have T := ((hd1.mul hu).div hsq hl'.ne').const_mul (metricSign ν)
  apply T.congr_deriv
  simp only [Pi.mul_apply, Function.comp_apply, hP0, m, mink_e, lorentzLength, zero_mul, add_zero,
    mul_zero]
  rw [show minkowski s s = Q from rfl]
  have hsQ : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsq2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  field_simp

theorem main (n : ℕ) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hode : ConservationODE (n+2) F G) :
    (∃ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) ∧ IsHFor (n+2) (cFunction F G) H) ∧
    (∀ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) → IsHFor (n+2) (cFunction F G) H →
      ∀ s : Fin (n+2) → ℝ, IsSpacelike s → ∀ μ ν : Fin (n+2),
        biCurrent (n+2) F G s μ ν =
          -partialUp (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') μ s
            + metric μ ν *
              ∑ α, partialDeriv (fun s' => partialUp (fun s'' => H (lorentzLength s'')) α s') α s) := by
  have hexp : 2 * (n + 2) - 3 = 2 * n + 1 := by omega
  set C := cFunction F G with hCdef
  have hCd : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ C l := fun l hl => (hG l hl).sub (hF l hl)
  set k : ℝ → ℝ := fun t => C t / (((n:ℝ) + 1) * t ^ (2 * n + 1)) with hkdef
  have hn1 : ((n:ℝ) + 1) ≠ 0 := by positivity
  have hkd : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ k l := by
    intro l hl
    have h1 := hCd l hl
    simp only [k]
    have : ((n:ℝ) + 1) * l ^ (2 * n + 1) ≠ 0 := by positivity
    fun_prop (disch := exact this)
  have hCast : ((n + 2 : ℕ) : ℝ) - 1 = (n:ℝ) + 1 := by push_cast; ring
  refine ⟨?_, ?_⟩
  · refine ⟨fun l => ∫ t in (1:ℝ)..l, k t, ?_, ?_⟩
    · have hcont : ContinuousOn k (Set.Ioi 0) := fun x hx => (hkd x hx).continuousAt.continuousWithinAt
      have hder : ∀ l : ℝ, 0 < l → HasDerivAt (fun l => ∫ t in (1:ℝ)..l, k t) (k l) l := by
        intro l hl
        apply intervalIntegral.integral_hasDerivAt_right
        · apply ContinuousOn.intervalIntegrable
          apply hcont.mono
          intro x hx
          simp only [Set.mem_uIcc] at hx
          simp only [Set.mem_Ioi]
          rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · exact hcont.stronglyMeasurableAtFilter isOpen_Ioi l hl
        · exact (hkd l hl).continuousAt
      exact fun l hl => (hder l hl).differentiableAt
    · intro l hl
      have hcont : ContinuousOn k (Set.Ioi 0) := fun x hx => (hkd x hx).continuousAt.continuousWithinAt
      have hd : HasDerivAt (fun l => ∫ t in (1:ℝ)..l, k t) (k l) l := by
        apply intervalIntegral.integral_hasDerivAt_right
        · apply ContinuousOn.intervalIntegrable
          apply hcont.mono
          intro x hx
          simp only [Set.mem_uIcc] at hx
          simp only [Set.mem_Ioi]
          rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        · exact hcont.stronglyMeasurableAtFilter isOpen_Ioi l hl
        · exact (hkd l hl).continuousAt
      rw [hd.deriv, hexp, hCast]
      simp only [k]
      field_simp
  · intro H hH hHC s hs μ ν
    have hdH : ∀ x : ℝ, 0 < x → deriv H x = k x := by
      intro x hx
      have := hHC x hx
      rw [hexp, hCast] at this
      simp only [k]
      rw [this]; field_simp
    have hH2 : ∀ x : ℝ, 0 < x → HasDerivAt (deriv H) (deriv k x) x := by
      intro x hx
      apply (hkd x hx).hasDerivAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy using hdH y hy
    have hQ : (0:ℝ) < minkowski s s := hs
    set l := lorentzLength s with hldef
    have hl : 0 < l := Real.sqrt_pos.mpr hQ
    have hQl : minkowski s s = l ^ 2 := by rw [hldef, lorentzLength, Real.sq_sqrt hQ.le]
    have hkD : HasDerivAt k ((deriv C l * (((n:ℝ) + 1) * l ^ (2 * n + 1))
        - C l * (((n:ℝ) + 1) * (((2 * n + 1 : ℕ) : ℝ) * l ^ (2 * n + 1 - 1))))
        / (((n:ℝ) + 1) * l ^ (2 * n + 1)) ^ 2) l := by
      have h1 := (hCd l hl).hasDerivAt
      have h2 := (hasDerivAt_pow (2 * n + 1) l).const_mul ((n:ℝ) + 1)
      exact h1.div h2 (by positivity)
    have hk2 := hkD.deriv
    have hH1 := hdH l hl
    have hsign : ∀ α : Fin (n+2), metricSign α * metricSign α = 1 := by
      intro α; rcases sq_sign α with h | h <;> rw [h] <;> norm_num
    have hout : partialUp (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') μ s =
        metricSign μ * partialDeriv (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') μ s := rfl
    rw [hout]
    simp only [pd2 H (deriv k) hH hH2 s hs]
    have hsum : ∑ α : Fin (n+2), metricSign α * metricSign α * (deriv k l * (metricSign α * s α) * s α / l ^ 2
        + deriv H l * (Pi.single α (1:ℝ) : Fin (n+2) → ℝ) α / l
        - deriv H l * s α * (metricSign α * s α) / l ^ 3)
        = deriv k l * minkowski s s / l ^ 2 + ((n:ℝ) + 2) * (deriv H l / l) - deriv H l * minkowski s s / l ^ 3 := by
      have : ∀ α : Fin (n+2), metricSign α * metricSign α * (deriv k l * (metricSign α * s α) * s α / l ^ 2
          + deriv H l * (Pi.single α (1:ℝ) : Fin (n+2) → ℝ) α / l
          - deriv H l * s α * (metricSign α * s α) / l ^ 3)
          = (deriv k l / l ^ 2 - deriv H l / l ^ 3) * (metricSign α * s α * s α) + deriv H l / l := by
        intro α; rw [hsign α, Pi.single_eq_same]; ring
      rw [Finset.sum_congr rfl (fun α _ => this α), Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [show ∑ α : Fin (n+2), metricSign α * s α * s α = minkowski s s from rfl]
      push_cast; ring
    rw [hsum, hk2, hH1]
    have hd := hode l hl
    rw [hCast] at hd
    simp only [biCurrent, ← hldef, hQl, k]
    have hCl : C l = G l - F l := rfl
    rw [hCl]
    rw [show 2 * n + 1 - 1 = 2 * n from by omega]
    push_cast
    by_cases hμν : μ = ν
    · subst hμν
      simp only [Pi.single_eq_same, metric, if_true]
      rcases sq_sign μ with h | h <;> rw [h] <;> rw [hd] <;> field_simp <;> ring
    · have hm : metric μ ν = 0 := by simp [metric, hμν]
      have hδ : (Pi.single μ (1:ℝ) : Fin (n+2) → ℝ) ν = 0 := by simp [Pi.single_apply, Ne.symm hμν]
      rw [hm, hδ]
      rcases sq_sign μ with h | h <;> rcases sq_sign ν with h' | h' <;> rw [h, h'] <;> rw [hd] <;>
        field_simp <;> ring

end CHPot
end

open CasiniHuerta.Current

theorem solution (D : ℕ) (hD : 2 ≤ D) (F G : ℝ → ℝ)
    (hF : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) (hG : ∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l)
    (hode : ConservationODE D F G) :
    (∃ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) ∧ IsHFor D (cFunction F G) H) ∧
    (∀ H : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) → IsHFor D (cFunction F G) H →
      ∀ s : Fin D → ℝ, IsSpacelike s → ∀ μ ν : Fin D,
        biCurrent D F G s μ ν =
          -partialUp (fun s' => partialUp (fun s'' => H (lorentzLength s'')) ν s') μ s
            + metric μ ν *
              ∑ α, partialDeriv (fun s' => partialUp (fun s'' => H (lorentzLength s'')) α s') α s) := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 2 := ⟨D - 2, by omega⟩
  exact CHPot.main n F G hF hG hode
