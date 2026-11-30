-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_adaboost_mo_margin_bound_uniform_edge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:42:12.090333+00:00
-- url     : https://prove2.me/submissions/db7b579d-8321-4b69-9afd-04aeec5ace15

import Mathlib
import Theorems.hex_f2.hex_56.Thm_FoundationsML_MultiClass_ecoc_adaboost_mo_margin_bound

open FoundationsML.Boosting FoundationsML.MultiClass

namespace MOEAux


/-- F(u) = log(1+u) - log(1-u) - 2u/(1-u^2) < 0 on (0,1) -/
lemma F_neg (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log (1 + u) - Real.log (1 - u) - 2 * u / (1 - u ^ 2) < 0 := by
  let F : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u) - 2 * u / (1 - u ^ 2)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (-(4 * x ^ 2) / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have a1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log (by linarith : (0:ℝ) < 1 + x).ne'
      simpa using this
    have a2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_id x).const_sub 1).log (by linarith : (0:ℝ) < 1 - x).ne'
      simpa using this
    have a3 : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
        ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
      have hn : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul 2
      have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
        have := (hasDerivAt_pow 2 x).const_sub 1
        simpa using this
      have hne : 1 - x ^ 2 ≠ 0 := by nlinarith
      exact hn.div hd hne
    have hne1 : 1 + x ≠ 0 := by linarith
    have hne2 : 1 - x ≠ 0 := by linarith
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have h' : HasDerivAt F _ x := (a1.sub a2).sub a3
    refine h'.congr_deriv ?_
    field_simp
    ring
  have hcont : ContinuousOn F (Set.Ico 0 1) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    apply ContinuousAt.sub
    · exact (continuousAt_const.add continuousAt_id).log (by linarith : (0:ℝ) < 1 + x).ne'
    · exact (continuousAt_const.sub continuousAt_id).log (by linarith : (0:ℝ) < 1 - x).ne'
    · exact (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) hne3
  have hanti : StrictAntiOn F (Set.Ico 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico 0 1) hcont
    intro x hx
    rw [interior_Ico] at hx
    rw [(hderiv x hx).deriv]
    obtain ⟨h0, h1⟩ := hx
    have h2 : 0 < 1 - x ^ 2 := by nlinarith
    have : 0 < (1 - x ^ 2) ^ 2 := pow_pos h2 2
    exact div_neg_of_neg_of_pos (by nlinarith) this
  have := hanti ⟨le_refl 0, by norm_num⟩ ⟨hu0.le, hu1⟩ hu0
  simpa [F] using this

/-- Φ(u) = (1+u/2) log(1+u) + (1-u/2) log(1-u) < 0 on (0,1) -/
lemma Phi_neg (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    (1 + u / 2) * Real.log (1 + u) + (1 - u / 2) * Real.log (1 - u) < 0 := by
  let P : ℝ → ℝ := fun u => (1 + u / 2) * Real.log (1 + u) + (1 - u / 2) * Real.log (1 - u)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt P
      ((Real.log (1 + x) - Real.log (1 - x) - 2 * x / (1 - x ^ 2)) / 2) x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have a1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x := by
      have := ((hasDerivAt_id x).const_add 1).log (by linarith : (0:ℝ) < 1 + x).ne'
      simpa using this
    have a2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - x)) x := by
      have := ((hasDerivAt_id x).const_sub 1).log (by linarith : (0:ℝ) < 1 - x).ne'
      simpa using this
    have b1 : HasDerivAt (fun x : ℝ => 1 + x / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).div_const 2).const_add 1
    have b2 : HasDerivAt (fun x : ℝ => 1 - x / 2) (-(1 / 2)) x := by
      simpa using ((hasDerivAt_id x).div_const 2).const_sub 1
    have hne1 : 1 + x ≠ 0 := by linarith
    have hne2 : 1 - x ≠ 0 := by linarith
    have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have h' : HasDerivAt P _ x := (b1.mul a1).add (b2.mul a2)
    refine h'.congr_deriv ?_
    field_simp
    ring
  have hcont : ContinuousOn P (Set.Ico 0 1) := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.add
    · exact (continuousAt_const.add (continuousAt_id.div_const 2)).mul
        ((continuousAt_const.add continuousAt_id).log (by linarith : (0:ℝ) < 1 + x).ne')
    · exact (continuousAt_const.sub (continuousAt_id.div_const 2)).mul
        ((continuousAt_const.sub continuousAt_id).log (by linarith : (0:ℝ) < 1 - x).ne')
  have hanti : StrictAntiOn P (Set.Ico 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico 0 1) hcont
    intro x hx
    rw [interior_Ico] at hx
    rw [(hderiv x hx).deriv]
    have := F_neg x hx.1 hx.2
    linarith
  have := hanti ⟨le_refl 0, by norm_num⟩ ⟨hu0.le, hu1⟩ hu0
  simpa [P] using this



/-- per-round factor: 2√(ε^{1-θ}(1-ε)^{1+θ}) ≤ √((1-2γ)^{1-θ}(1+2γ)^{1+θ}) -/
lemma factor_le (ε γ θ : ℝ) (hε0 : 0 < ε) (hεγ : ε ≤ 1 / 2 - γ) (hγ1 : γ < 1 / 2)
    (hθ0 : 0 ≤ θ) (hθγ : θ ≤ 2 * γ) :
    2 * Real.sqrt (ε ^ (1 - θ) * (1 - ε) ^ (1 + θ)) ≤
      Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) := by
  have hθ1 : θ < 1 := by linarith
  set e0 := 1 / 2 - γ with he0
  have he0pos : 0 < e0 := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have h1e0 : 0 < 1 - e0 := by linarith
  -- log comparison h(ε) ≤ h(e0)
  have hlog : (1 - θ) * Real.log ε + (1 + θ) * Real.log (1 - ε) ≤
      (1 - θ) * Real.log e0 + (1 + θ) * Real.log (1 - e0) := by
    have k1 : (e0 - ε) / e0 ≤ Real.log e0 - Real.log ε := by
      rw [← Real.log_div he0pos.ne' hε0.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos he0pos hε0)
      rw [inv_div] at this
      calc (e0 - ε) / e0 = 1 - ε / e0 := by field_simp
        _ ≤ _ := this
    have k2 : Real.log (1 - ε) - Real.log (1 - e0) ≤ (e0 - ε) / (1 - e0) := by
      rw [← Real.log_div h1e.ne' h1e0.ne']
      have := Real.log_le_sub_one_of_pos (div_pos h1e h1e0)
      calc _ ≤ (1 - ε) / (1 - e0) - 1 := this
        _ = (e0 - ε) / (1 - e0) := by field_simp; ring
    have hcoef : (1 + θ) / (1 - e0) ≤ (1 - θ) / e0 := by
      rw [div_le_div_iff₀ h1e0 he0pos]; nlinarith
    have hd : 0 ≤ e0 - ε := by linarith
    have m1 : (1 - θ) * ((e0 - ε) / e0) ≤ (1 - θ) * (Real.log e0 - Real.log ε) :=
      mul_le_mul_of_nonneg_left k1 (by linarith)
    have m2 : (1 + θ) * (Real.log (1 - ε) - Real.log (1 - e0)) ≤
        (1 + θ) * ((e0 - ε) / (1 - e0)) := mul_le_mul_of_nonneg_left k2 (by linarith)
    have m3 : (1 + θ) * ((e0 - ε) / (1 - e0)) ≤ (1 - θ) * ((e0 - ε) / e0) := by
      have := mul_le_mul_of_nonneg_left hcoef hd
      calc (1 + θ) * ((e0 - ε) / (1 - e0)) = (e0 - ε) * ((1 + θ) / (1 - e0)) := by ring
        _ ≤ (e0 - ε) * ((1 - θ) / e0) := this
        _ = (1 - θ) * ((e0 - ε) / e0) := by ring
    linarith
  have hA : 0 < ε ^ (1 - θ) * (1 - ε) ^ (1 + θ) := by positivity
  have hB : 0 < e0 ^ (1 - θ) * (1 - e0) ^ (1 + θ) := by positivity
  have hAB : ε ^ (1 - θ) * (1 - ε) ^ (1 + θ) ≤ e0 ^ (1 - θ) * (1 - e0) ^ (1 + θ) := by
    rw [← Real.log_le_log_iff hA hB, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hε0, Real.log_rpow h1e,
      Real.log_rpow he0pos, Real.log_rpow h1e0]
    exact hlog
  have h4 : 4 * (e0 ^ (1 - θ) * (1 - e0) ^ (1 + θ)) =
      (1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ) := by
    have q1 : (1 - 2 * γ) = 2 * e0 := by rw [he0]; ring
    have q2 : (1 + 2 * γ) = 2 * (1 - e0) := by rw [he0]; ring
    rw [q1, q2, Real.mul_rpow (by norm_num) he0pos.le, Real.mul_rpow (by norm_num) h1e0.le]
    have : (2 : ℝ) ^ (1 - θ) * 2 ^ (1 + θ) = 4 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    calc 4 * (e0 ^ (1 - θ) * (1 - e0) ^ (1 + θ))
        = ((2 : ℝ) ^ (1 - θ) * 2 ^ (1 + θ)) * (e0 ^ (1 - θ) * (1 - e0) ^ (1 + θ)) := by rw [this]
      _ = _ := by ring
  have hs4 : Real.sqrt (4 * (ε ^ (1 - θ) * (1 - ε) ^ (1 + θ))) =
      2 * Real.sqrt (ε ^ (1 - θ) * (1 - ε) ^ (1 + θ)) := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [← h4, ← hs4]
  exact Real.sqrt_le_sqrt (by linarith)

lemma base_lt_one (γ θ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (hθ : θ < γ) :
    Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) < 1 := by
  have ha : 0 < 1 - 2 * γ := by linarith
  have hb : 0 < 1 + 2 * γ := by linarith
  rw [Real.sqrt_lt' one_pos, one_pow]
  have hP := Phi_neg (2 * γ) (by linarith) (by linarith)
  have hlb : Real.log (1 - 2 * γ) < Real.log (1 + 2 * γ) := Real.log_lt_log ha (by linarith)
  have hg : (1 - θ) * Real.log (1 - 2 * γ) + (1 + θ) * Real.log (1 + 2 * γ) < 0 := by
    have e : (1 + 2 * γ / 2) = 1 + γ := by ring
    have e' : (1 - 2 * γ / 2) = 1 - γ := by ring
    rw [e, e'] at hP
    nlinarith
  have hpos : 0 < (1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ) := by positivity
  rw [← Real.log_lt_log_iff hpos one_pos, Real.log_one, Real.log_mul (by positivity)
    (by positivity), Real.log_rpow ha, Real.log_rpow hb]
  linarith

end MOEAux

open MOEAux in
theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m ℓ : ℕ}
    (hm : 0 < m) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, M r s = 1 ∨ M r s = -1)
    (ρ : ℝ) (hρpos : 0 < ρ) (hρ : ∀ r r', r ≠ r' → ρ ≤ ∑ s, (1 - M r s * M r' s) / 2)
    (S : Fin m → X) (y : Fin m → Y)
    (T : ℕ) (hT : 0 < T) (h : ℕ → X × Fin ℓ → ℝ) (hh : ∀ t < T, ∀ z, h t z = 1 ∨ h t z = -1)
    (hweak : ∀ t < T, 0 < MHEpsilon S (fun i s => M (y i) s) h t ∧
      MHEpsilon S (fun i s => M (y i) s) h t < 1 / 2)
    (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    (hedge : ∀ t < T, MHEpsilon S (fun i s => M (y i) s) h t ≤ 1 / 2 - γ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθγ : θ ≤ 2 * γ) :
    ((Finset.univ.filter fun i : Fin m =>
        (1 / 2) * (-(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
            (MHEpsilon S (fun i s => M (y i) s) h t)) *
          Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M (y i) s *
            MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))) -
          (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / ∑ t ∈ Finset.range T, AdaBoostAlpha
                (MHEpsilon S (fun i s => M (y i) s) h t)) *
              Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(M r s *
                MHEnsemble S (fun i s => M (y i) s) h T (S i, s)))))) ≤ θ).card : ℝ) / m ≤
      ((ℓ : ℝ) / ρ) * Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) ^ T ∧
    (θ < γ → Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) < 1) := by
  refine ⟨?_, fun hθ => base_lt_one γ θ hγ0 hγ1 hθ⟩
  have hMO := ecoc_adaboost_mo_margin_bound hm hℓ M hM ρ hρpos hρ S y T hT h hh hweak θ
  refine hMO.trans ?_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) hρpos.le)
  rw [← Finset.card_range T, ← Finset.prod_const, ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro t _; positivity
  · intro t ht
    have ht' := Finset.mem_range.1 ht
    exact factor_le _ γ θ (hweak t ht').1 (hedge t ht') hγ1 hθ0 hθγ
