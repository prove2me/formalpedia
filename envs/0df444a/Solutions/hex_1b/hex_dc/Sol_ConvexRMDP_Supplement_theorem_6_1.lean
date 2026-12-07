-- Prove2me | solution 1 for ConvexRMDP.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:59:32.863357+00:00
-- url     : https://prove2.me/submissions/688cc0df-5dd9-48fd-ab58-1013cd4c4a0f

import Mathlib
import Definitions.hex_c1.hex_c6.Def_ConvexRMDP_Supplement_SRMDP_regOp
import Definitions.hex_6d.hex_da.Def_ConvexRMDP_Supplement_SRMDP_tOp

open ConvexRMDP
open ConvexRMDP.Supplement

/-- **Theorem 6.1** (Grand-Clément & Petrik, arXiv:2209.10187v2, p.20; proofs in App. F). Let
`ṽ⋆ ∈ ℝ^S` be the unique fixed point of the s-rectangular regularized robust Bellman operator `T̃` in
(6.1). Then `ṽ⋆ = log_b(x̃⋆)`, with `x̃⋆ ∈ ℝ^S` the unique optimal solution to the convex program
`(6.3)  max {∑_s x_s | 1 ≤ x_s ≤ t̃(x)_s, ∀ s}`, with `t̃` as in (6.2). Additionally, let `ε > 0` and
`b ≥ log(|A|)/(ε(1−γ))`, and let `v⋆` be the optimal value function of the s-rectangular RMDP. Then
`ṽ⋆_s ≤ v⋆_s ≤ ṽ⋆_s + ε` for each `s ∈ S`.

**Formalization Note.** The first clause is the existence and uniqueness of the fixed point that the
theorem presupposes; the rest holds for every fixed point. "Unique optimal solution" is: feasible,
objective-maximal, and every feasible point with the same objective value equals it. "Convex
program" is: the feasible set of (6.3) is convex and closed (its objective is linear). The optimal
value function `v⋆` is read as the fixed point of the s-rectangular robust Bellman operator `T`
printed on p.20 (`SRMDP.robustOp`); its identification with the max–min discounted return is
Wiesemann et al. (2013), cited and not proved in the paper. The `𝒰_s` are nonempty convex compact
(fields of `SRMDP`), `A` is nonempty and `b > 0`. -/
theorem solution {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : SRMDP S A) (b : ℝ) (hb : 0 < b) :
    (∃! v : S → ℝ, M.regOp b v = v) ∧
      ∀ vt : S → ℝ, M.regOp b vt = vt →
        (∃ xt : S → ℝ, (∀ s, 1 ≤ xt s ∧ xt s ≤ M.tOp b xt s) ∧
          (∀ x : S → ℝ, (∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s) → ∑ s, x s ≤ ∑ s, xt s) ∧
          (∀ x : S → ℝ, (∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s) → ∑ s, x s = ∑ s, xt s → x = xt) ∧
          vt = fun s => logB b (xt s)) ∧
        Convex ℝ {x : S → ℝ | ∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s} ∧
        IsClosed {x : S → ℝ | ∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s} ∧
        ∀ ε : ℝ, 0 < ε → Real.log (Fintype.card A) / (ε * (1 - M.γ)) ≤ b →
          ∀ vs : S → ℝ, M.robustOp vs = vs → ∀ s, vt s ≤ vs s ∧ vs s ≤ vt s + ε := by
            set_option maxHeartbeats 4000000 in
            · classical
              have hγ0 := M.γ_pos
              have hγ1 := M.γ_lt_one
              have hn : (0:ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
              have hν : (fun _ : A => 1 / (Fintype.card A : ℝ)) ∈ stdSimplex ℝ A := by
                refine ⟨fun _ => (one_div_pos.mpr hn).le, ?_⟩
                simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                field_simp
              have hne : (stdSimplex ℝ A).Nonempty := ⟨_, hν⟩
              obtain ⟨Qf, hQf⟩ : ∃ Qf : (S → ℝ) → S → (A → S → ℝ) → A → ℝ, ∀ v s P a,
                  Qf v s P a = M.r s a + M.γ * ∑ s', P a s' * v s' := ⟨_, fun _ _ _ _ => rfl⟩
              have hstepQ : ∀ v s π P, M.stepVal v s π P = ∑ a, π a * Qf v s P a := by
                intro v s π P; simp only [SRMDP.stepVal, hQf]
              obtain ⟨φ, hφ⟩ : ∃ φ : (S → ℝ) → S → (A → S → ℝ) → ℝ, ∀ v s P,
                  φ v s P = ∑ a, Real.exp (b * Qf v s P a) / (Fintype.card A : ℝ) := ⟨_, fun _ _ _ => rfl⟩
              have hφpos : ∀ v s P, 0 < φ v s P := by
                intro v s P; rw [hφ]
                exact Finset.sum_pos (fun a _ => div_pos (Real.exp_pos _) hn) Finset.univ_nonempty
              have hφcont : ∀ v s, Continuous (fun P => φ v s P) := by
                intro v s
                have : (fun P => φ v s P) = fun P => ∑ a, Real.exp (b * (M.r s a + M.γ * ∑ s', P a s' * v s'))
                    / (Fintype.card A : ℝ) := by
                  funext P; rw [hφ]; simp only [hQf]
                rw [this]; fun_prop
              have hcontP : ∀ v s π, Continuous (fun P : A → S → ℝ => M.stepVal v s π P) := by
                intro v s π; unfold SRMDP.stepVal; fun_prop
              have hcontπ : ∀ v s P, Continuous (fun π : A → ℝ => M.stepVal v s π P) := by
                intro v s P; unfold SRMDP.stepVal; fun_prop
              have hbddP : ∀ v s π, BddBelow (M.stepVal v s π '' M.U s) := fun v s π =>
                ((M.U_compact s).image (hcontP v s π)).bddBelow
              have hinf_le : ∀ v s π P, P ∈ M.U s → sInf (M.stepVal v s π '' M.U s) ≤ M.stepVal v s π P :=
                fun v s π P hP => csInf_le (hbddP v s π) ⟨P, hP, rfl⟩
              have hle_inf : ∀ v s π (c : ℝ), (∀ P ∈ M.U s, c ≤ M.stepVal v s π P) →
                  c ≤ sInf (M.stepVal v s π '' M.U s) := by
                intro v s π c h
                apply le_csInf ((M.U_nonempty s).image _)
                rintro _ ⟨P, hP, rfl⟩; exact h P hP
              have hstep_mono : ∀ v w : S → ℝ, ∀ c : ℝ, (∀ s', v s' ≤ w s' + c) → ∀ s π P,
                  π ∈ stdSimplex ℝ A → P ∈ M.U s →
                  M.stepVal v s π P ≤ M.stepVal w s π P + M.γ * c := by
                intro v w c hvw s π P hπ hP
                have hPs := M.U_subset s hP
                rw [hstepQ, hstepQ]
                have key : ∀ a, Qf v s P a ≤ Qf w s P a + M.γ * c := by
                  intro a
                  have h1 : ∑ s', P a s' * v s' ≤ ∑ s', P a s' * (w s' + c) :=
                    Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hvw s') ((hPs a).1 s')
                  have h2 : ∑ s', P a s' * (w s' + c) = ∑ s', P a s' * w s' + c := by
                    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hPs a).2, one_mul]
                  rw [hQf, hQf]
                  nlinarith
                calc ∑ a, π a * Qf v s P a ≤ ∑ a, π a * (Qf w s P a + M.γ * c) :=
                      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (key a) (hπ.1 a)
                  _ = ∑ a, π a * Qf w s P a + M.γ * c := by
                      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hπ.2, one_mul]
              have hbddG : ∀ (κ : (A → ℝ) → ℝ), (∀ π ∈ stdSimplex ℝ A, 0 ≤ κ π) → ∀ v s,
                  BddAbove ((fun π => sInf (M.stepVal v s π '' M.U s) - κ π) '' stdSimplex ℝ A) := by
                intro κ hκ v s
                obtain ⟨P0, hP0⟩ := M.U_nonempty s
                obtain ⟨B, hB⟩ := ((isCompact_stdSimplex ℝ A).image (hcontπ v s P0)).bddAbove
                refine ⟨B, ?_⟩
                rintro _ ⟨π, hπ, rfl⟩
                have h1 := hB ⟨π, hπ, rfl⟩
                have h2 := hinf_le v s π P0 hP0
                have h3 := hκ π hπ
                simp only at h1 h2 h3 ⊢
                linarith
              have hmonoG : ∀ (κ : (A → ℝ) → ℝ), (∀ π ∈ stdSimplex ℝ A, 0 ≤ κ π) → ∀ v w : S → ℝ, ∀ c : ℝ,
                  (∀ s', v s' ≤ w s' + c) → ∀ s,
                  sSup ((fun π => sInf (M.stepVal v s π '' M.U s) - κ π) '' stdSimplex ℝ A) ≤
                  sSup ((fun π => sInf (M.stepVal w s π '' M.U s) - κ π) '' stdSimplex ℝ A) + M.γ * c := by
                intro κ hκ v w c hvw s
                apply csSup_le (hne.image _)
                rintro _ ⟨π, hπ, rfl⟩
                have h1 : sInf (M.stepVal v s π '' M.U s) - M.γ * c ≤ sInf (M.stepVal w s π '' M.U s) := by
                  apply hle_inf; intro P hP
                  have := hinf_le v s π P hP
                  have := hstep_mono v w c hvw s π P hπ hP
                  linarith
                have h2 := le_csSup (hbddG κ hκ w s) ⟨π, hπ, rfl⟩
                simp only at h2 ⊢
                linarith
              have hgibbs : ∀ (Q : A → ℝ) (π : A → ℝ), π ∈ stdSimplex ℝ A →
                  ∑ a, π a * Q a - kl π (fun _ => 1 / (Fintype.card A : ℝ)) / b ≤
                    Real.log (∑ a, Real.exp (b * Q a) / (Fintype.card A : ℝ)) / b := by
                intro Q π hπ
                have hZpos : 0 < ∑ a, Real.exp (b * Q a) :=
                  Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
                have hterm : ∀ a, π a * (b * Q a) - π a * Real.log (π a / (1 / (Fintype.card A : ℝ)))
                    - π a * Real.log ((∑ a, Real.exp (b * Q a)) / (Fintype.card A : ℝ)) ≤
                    Real.exp (b * Q a) / (∑ a, Real.exp (b * Q a)) - π a := by
                  intro a
                  rcases (hπ.1 a).eq_or_lt with h0 | hpos
                  · rw [← h0]; simp only [zero_mul, sub_zero]; exact (div_pos (Real.exp_pos _) hZpos).le
                  · have hw : 0 < Real.exp (b * Q a) / (∑ a, Real.exp (b * Q a)) / π a :=
                      div_pos (div_pos (Real.exp_pos _) hZpos) hpos
                    have hl := Real.log_le_sub_one_of_pos hw
                    have e1 : Real.log (Real.exp (b * Q a) / (∑ a, Real.exp (b * Q a)) / π a) =
                        b * Q a - Real.log (∑ a, Real.exp (b * Q a)) - Real.log (π a) := by
                      rw [Real.log_div (div_pos (Real.exp_pos _) hZpos).ne' hpos.ne',
                        Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
                    have e2 : Real.log (π a / (1 / (Fintype.card A : ℝ))) =
                        Real.log (π a) + Real.log (Fintype.card A : ℝ) := by
                      rw [div_div_eq_mul_div, div_one, Real.log_mul hpos.ne' hn.ne']
                    have e3 : Real.log ((∑ a, Real.exp (b * Q a)) / (Fintype.card A : ℝ)) =
                        Real.log (∑ a, Real.exp (b * Q a)) - Real.log (Fintype.card A : ℝ) :=
                      Real.log_div hZpos.ne' hn.ne'
                    have e4 : π a * (Real.exp (b * Q a) / (∑ a, Real.exp (b * Q a)) / π a - 1) =
                        Real.exp (b * Q a) / (∑ a, Real.exp (b * Q a)) - π a := by
                      rw [mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one]
                    rw [e1] at hl
                    rw [e2, e3, ← e4]
                    have := mul_le_mul_of_nonneg_left hl hpos.le
                    calc π a * (b * Q a) - π a * (Real.log (π a) + Real.log (Fintype.card A : ℝ)) -
                          π a * (Real.log (∑ a, Real.exp (b * Q a)) - Real.log (Fintype.card A : ℝ))
                        = π a * (b * Q a - Real.log (∑ a, Real.exp (b * Q a)) - Real.log (π a)) := by ring
                      _ ≤ _ := this
                have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
                have hw1 : ∑ a, Real.exp (b * Q a) / (∑ a, Real.exp (b * Q a)) = 1 := by
                  rw [← Finset.sum_div]; exact div_self hZpos.ne'
                simp only [Finset.sum_sub_distrib, hw1, hπ.2, ← Finset.sum_mul, one_mul] at hsum
                have hsd : ∑ a, Real.exp (b * Q a) / (Fintype.card A : ℝ) =
                    (∑ a, Real.exp (b * Q a)) / (Fintype.card A : ℝ) := by rw [Finset.sum_div]
                rw [hsd]
                have hkl : kl π (fun _ => 1 / (Fintype.card A : ℝ)) =
                    ∑ a, π a * Real.log (π a / (1 / (Fintype.card A : ℝ))) := rfl
                rw [hkl]
                have : ∑ a, π a * Q a - (∑ a, π a * Real.log (π a / (1 / (Fintype.card A : ℝ)))) / b =
                    (b * ∑ a, π a * Q a - ∑ a, π a * Real.log (π a / (1 / (Fintype.card A : ℝ)))) / b := by
                  rw [sub_div, mul_div_cancel_left₀ _ hb.ne']
                rw [this]
                apply div_le_div_of_nonneg_right _ hb.le
                have hm : b * ∑ a, π a * Q a = ∑ a, π a * (b * Q a) := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
                linarith
              have hgibbs_eq : ∀ (Q : A → ℝ),
                  (fun a => Real.exp (b * Q a) / ∑ a', Real.exp (b * Q a')) ∈ stdSimplex ℝ A ∧
                  ∑ a, Real.exp (b * Q a) / (∑ a', Real.exp (b * Q a')) * Q a -
                    kl (fun a => Real.exp (b * Q a) / ∑ a', Real.exp (b * Q a'))
                      (fun _ => 1 / (Fintype.card A : ℝ)) / b =
                    Real.log (∑ a, Real.exp (b * Q a) / (Fintype.card A : ℝ)) / b := by
                intro Q
                have hZpos : 0 < ∑ a, Real.exp (b * Q a) :=
                  Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
                have hsum1 : ∑ a, Real.exp (b * Q a) / ∑ a', Real.exp (b * Q a') = 1 := by
                  rw [← Finset.sum_div]; exact div_self hZpos.ne'
                refine ⟨⟨fun a => (div_pos (Real.exp_pos _) hZpos).le, hsum1⟩, ?_⟩
                have hkl : kl (fun a => Real.exp (b * Q a) / ∑ a', Real.exp (b * Q a'))
                      (fun _ => 1 / (Fintype.card A : ℝ)) =
                    ∑ a, Real.exp (b * Q a) / (∑ a', Real.exp (b * Q a')) *
                      (b * Q a - Real.log (∑ a', Real.exp (b * Q a')) + Real.log (Fintype.card A : ℝ)) := by
                  simp only [kl]
                  apply Finset.sum_congr rfl; intro a _
                  congr 1
                  rw [div_div_eq_mul_div, div_one, Real.log_mul (div_pos (Real.exp_pos _) hZpos).ne' hn.ne',
                    Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
                rw [hkl]
                simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.sum_mul, hsum1, one_mul]
                have hsd : ∑ a, Real.exp (b * Q a) / (Fintype.card A : ℝ) =
                    (∑ a, Real.exp (b * Q a)) / (Fintype.card A : ℝ) := by rw [Finset.sum_div]
                rw [hsd, Real.log_div hZpos.ne' hn.ne']
                have hm : ∑ a, Real.exp (b * Q a) / (∑ a', Real.exp (b * Q a')) * (b * Q a) =
                    b * ∑ a, Real.exp (b * Q a) / (∑ a', Real.exp (b * Q a')) * Q a := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
                rw [hm, eq_div_iff hb.ne', sub_mul, div_mul_cancel₀ _ hb.ne']
                ring
              have hklnn : ∀ π ∈ stdSimplex ℝ A,
                  0 ≤ (fun π => kl π (fun _ => 1 / (Fintype.card A : ℝ)) / b) π := by
                intro π hπ
                have h := hgibbs (fun _ => 0) π hπ
                have h1 : ∑ a : A, Real.exp (b * (fun _ => (0:ℝ)) a) / (Fintype.card A : ℝ) = 1 := by
                  simp only [mul_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  exact mul_div_cancel₀ _ hn.ne'
                rw [h1, Real.log_one, zero_div] at h
                simp only [mul_zero, Finset.sum_const_zero, zero_sub] at h
                simp only
                linarith
              have hklle : ∀ π ∈ stdSimplex ℝ A,
                  kl π (fun _ => 1 / (Fintype.card A : ℝ)) ≤ Real.log (Fintype.card A : ℝ) := by
                intro π hπ
                simp only [kl]
                calc ∑ a, π a * Real.log (π a / (1 / (Fintype.card A : ℝ)))
                    ≤ ∑ a, π a * Real.log (Fintype.card A : ℝ) := Finset.sum_le_sum fun a _ => by
                      rcases (hπ.1 a).eq_or_lt with h0 | hpos
                      · rw [← h0]; simp
                      · apply mul_le_mul_of_nonneg_left _ hpos.le
                        have h1 : π a ≤ 1 := by
                          have := Finset.single_le_sum (fun i _ => hπ.1 i) (Finset.mem_univ a)
                          rw [hπ.2] at this; exact this
                        apply Real.log_le_log (div_pos hpos (one_div_pos.mpr hn))
                        rw [div_div_eq_mul_div, div_one]
                        nlinarith
                  _ = Real.log (Fintype.card A : ℝ) := by rw [← Finset.sum_mul, hπ.2, one_mul]
              have hTEQ : ∀ v s, M.tOp b (fun s => Real.exp (b * v s)) s = sInf ((fun P => φ v s P) '' M.U s) := by
                intro v s
                simp only [SRMDP.tOp]
                congr 1
                apply Set.image_congr
                intro P _
                rw [hφ]
                apply Finset.sum_congr rfl; intro a _
                simp only [SRMDP.omega, expB]
                have hprod : ∏ s', Real.exp (b * v s') ^ (M.γ * P a s') =
                    Real.exp (∑ s', b * v s' * (M.γ * P a s')) := by
                  rw [Real.exp_sum]; apply Finset.prod_congr rfl; intro s' _; rw [← Real.exp_mul]
                rw [hprod, div_mul_eq_mul_div, ← Real.exp_add, hQf]
                congr 2
                rw [mul_add, Finset.mul_sum, Finset.mul_sum]
                congr 1
                apply Finset.sum_congr rfl; intro s' _; ring
              have hφbdd : ∀ v s, BddBelow ((fun P => φ v s P) '' M.U s) := by
                intro v s; refine ⟨0, ?_⟩; rintro _ ⟨P, _, rfl⟩; exact (hφpos v s P).le
              have hkey1 : ∀ v s, Real.exp (b * M.regOp b v s) ≤ M.tOp b (fun s => Real.exp (b * v s)) s := by
                intro v s
                rw [hTEQ]
                apply le_csInf ((M.U_nonempty s).image _)
                rintro _ ⟨P, hP, rfl⟩
                have h : M.regOp b v s ≤ Real.log (φ v s P) / b := by
                  apply csSup_le (hne.image _)
                  rintro _ ⟨π, hπ, rfl⟩
                  have h1 := hinf_le v s π P hP
                  have h2 := hgibbs (Qf v s P) π hπ
                  rw [hstepQ] at h1
                  rw [hφ]
                  simp only
                  linarith
                calc Real.exp (b * M.regOp b v s) ≤ Real.exp (b * (Real.log (φ v s P) / b)) :=
                      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hb.le)
                  _ = φ v s P := by rw [mul_div_cancel₀ _ hb.ne', Real.exp_log (hφpos v s P)]
              have hfocAbs : ∀ (w e : A → ℝ), (∀ a, 0 ≤ w a) →
                  (∀ t : ℝ, 0 < t → t ≤ 1 → ∑ a, w a ≤ ∑ a, w a * Real.exp (t * e a)) →
                  0 ≤ ∑ a, w a * e a := by
                intro w e hw h
                by_contra hneg
                push_neg at hneg
                have hK : 0 ≤ ∑ a, w a * e a ^ 2 := Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)
                have hE : 0 ≤ ∑ a, |e a| := Finset.sum_nonneg fun a _ => abs_nonneg _
                have hD : 0 < -∑ a, w a * e a := by linarith
                obtain ⟨t, ht⟩ : ∃ t : ℝ, t = min (1 / (∑ a, |e a| + 1))
                    ((-∑ a, w a * e a) / (2 * (∑ a, w a * e a ^ 2 + 1))) := ⟨_, rfl⟩
                have hX : (0:ℝ) < 1 / (∑ a, |e a| + 1) := by
                  apply div_pos one_pos; linarith
                have hY : (0:ℝ) < (-∑ a, w a * e a) / (2 * (∑ a, w a * e a ^ 2 + 1)) := by
                  apply div_pos hD; linarith
                have ht0 : 0 < t := by rw [ht]; exact lt_min hX hY
                have ht1 : t ≤ 1 / (∑ a, |e a| + 1) := by rw [ht]; exact min_le_left _ _
                have ht2 : t ≤ (-∑ a, w a * e a) / (2 * (∑ a, w a * e a ^ 2 + 1)) := by
                  rw [ht]; exact min_le_right _ _
                have htle1 : t ≤ 1 := ht1.trans (by rw [div_le_one (by linarith)]; linarith)
                have hbound : ∀ a, Real.exp (t * e a) ≤ 1 + t * e a + (t * e a) ^ 2 := by
                  intro a
                  have hea : |e a| ≤ ∑ a, |e a| :=
                    Finset.single_le_sum (f := fun a => |e a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)
                  have h1 : |t * e a| ≤ 1 := by
                    rw [abs_mul, abs_of_pos ht0]
                    calc t * |e a| ≤ (1 / (∑ a, |e a| + 1)) * (∑ a, |e a| + 1) :=
                          mul_le_mul ht1 (by linarith) (abs_nonneg _) hX.le
                      _ = 1 := by field_simp
                  have h2 := Real.abs_exp_sub_one_sub_id_le h1
                  have h3 := (abs_le.mp h2).2
                  linarith
                have hsum : ∑ a, w a * Real.exp (t * e a) ≤
                    ∑ a, w a + t * ∑ a, w a * e a + t ^ 2 * ∑ a, w a * e a ^ 2 := by
                  calc ∑ a, w a * Real.exp (t * e a) ≤ ∑ a, w a * (1 + t * e a + (t * e a) ^ 2) :=
                        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hbound a) (hw a)
                    _ = ∑ a, w a + t * ∑ a, w a * e a + t ^ 2 * ∑ a, w a * e a ^ 2 := by
                        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                        apply Finset.sum_congr rfl; intro a _; ring
                have htK : t * ∑ a, w a * e a ^ 2 ≤ (-∑ a, w a * e a) / 2 := by
                  calc t * ∑ a, w a * e a ^ 2 ≤ ((-∑ a, w a * e a) / (2 * (∑ a, w a * e a ^ 2 + 1))) *
                        ∑ a, w a * e a ^ 2 := mul_le_mul_of_nonneg_right ht2 hK
                    _ ≤ (-∑ a, w a * e a) / 2 := by
                        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
                        nlinarith
                have h4 := mul_le_mul_of_nonneg_left htK ht0.le
                have h5 := h t ht0 htle1
                nlinarith
              have hkey2 : ∀ v s, M.tOp b (fun s => Real.exp (b * v s)) s ≤ Real.exp (b * M.regOp b v s) := by
                intro v s
                rw [hTEQ]
                obtain ⟨Ps, hPs, hmin⟩ :=
                  (M.U_compact s).exists_isMinOn (M.U_nonempty s) (hφcont v s).continuousOn
                have hZpos : 0 < ∑ a, Real.exp (b * Qf v s Ps a) :=
                  Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
                obtain ⟨hπs, hGeq⟩ := hgibbs_eq (Qf v s Ps)
                have hfoc : ∀ P ∈ M.U s, M.stepVal v s (fun a => Real.exp (b * Qf v s Ps a) /
                    ∑ a', Real.exp (b * Qf v s Ps a')) Ps ≤ M.stepVal v s (fun a => Real.exp (b * Qf v s Ps a) /
                    ∑ a', Real.exp (b * Qf v s Ps a')) P := by
                  intro P hP
                  rw [hstepQ, hstepQ]
                  have hlin : ∀ t : ℝ, ∀ a, Qf v s ((1 - t) • Ps + t • P) a =
                      Qf v s Ps a + t * (Qf v s P a - Qf v s Ps a) := by
                    intro t a
                    rw [hQf, hQf, hQf]
                    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    have : ∑ s', ((1 - t) * Ps a s' + t * P a s') * v s' =
                        (1 - t) * ∑ s', Ps a s' * v s' + t * ∑ s', P a s' * v s' := by
                      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                      apply Finset.sum_congr rfl; intro s' _; ring
                    rw [this]; ring
                  have hF := hfocAbs (fun a => Real.exp (b * Qf v s Ps a))
                    (fun a => b * (Qf v s P a - Qf v s Ps a)) (fun a => (Real.exp_pos _).le) (by
                      intro t ht0 ht1
                      have hmem : (1 - t) • Ps + t • P ∈ M.U s :=
                        M.U_convex s hPs hP (by linarith) ht0.le (by ring)
                      have hle := hmin hmem
                      simp only [Set.mem_setOf_eq] at hle
                      rw [hφ, hφ, ← Finset.sum_div, ← Finset.sum_div,
                        div_le_div_iff_of_pos_right hn] at hle
                      refine hle.trans (le_of_eq ?_)
                      apply Finset.sum_congr rfl; intro a _
                      rw [hlin, ← Real.exp_add]; congr 1; ring)
                  have hF2 : 0 ≤ ∑ a, Real.exp (b * Qf v s Ps a) / (∑ a', Real.exp (b * Qf v s Ps a')) *
                      (Qf v s P a - Qf v s Ps a) := by
                    have : ∑ a, Real.exp (b * Qf v s Ps a) / (∑ a', Real.exp (b * Qf v s Ps a')) *
                        (Qf v s P a - Qf v s Ps a) = (∑ a, Real.exp (b * Qf v s Ps a) *
                        (b * (Qf v s P a - Qf v s Ps a))) / (b * ∑ a', Real.exp (b * Qf v s Ps a')) := by
                      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
                      field_simp
                    rw [this]; exact div_nonneg hF (mul_pos hb hZpos).le
                  have : ∑ a, Real.exp (b * Qf v s Ps a) / (∑ a', Real.exp (b * Qf v s Ps a')) *
                      (Qf v s P a - Qf v s Ps a) = ∑ a, Real.exp (b * Qf v s Ps a) /
                      (∑ a', Real.exp (b * Qf v s Ps a')) * Qf v s P a - ∑ a, Real.exp (b * Qf v s Ps a) /
                      (∑ a', Real.exp (b * Qf v s Ps a')) * Qf v s Ps a := by
                    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; ring
                  linarith
                have hinner := hle_inf v s _ _ hfoc
                have hreg : Real.log (φ v s Ps) / b ≤ M.regOp b v s := by
                  have h := le_csSup (hbddG _ hklnn v s) ⟨_, hπs, rfl⟩
                  simp only at h
                  rw [hstepQ] at hinner
                  rw [hφ]
                  have : M.regOp b v s = sSup ((fun π => sInf (M.stepVal v s π '' M.U s) -
                      (fun π => kl π (fun _ => 1 / (Fintype.card A : ℝ)) / b) π) '' stdSimplex ℝ A) := rfl
                  rw [this]
                  linarith
                calc sInf ((fun P => φ v s P) '' M.U s) ≤ φ v s Ps := csInf_le (hφbdd v s) ⟨Ps, hPs, rfl⟩
                  _ = Real.exp (b * (Real.log (φ v s Ps) / b)) := by
                      rw [mul_div_cancel₀ _ hb.ne', Real.exp_log (hφpos v s Ps)]
                  _ ≤ Real.exp (b * M.regOp b v s) :=
                      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hreg hb.le)
              have hregEq : ∀ v s, M.regOp b v s = sSup ((fun π => sInf (M.stepVal v s π '' M.U s) -
                  (fun π => kl π (fun _ => 1 / (Fintype.card A : ℝ)) / b) π) '' stdSimplex ℝ A) :=
                fun v s => rfl
              have hrobEq : ∀ v s, M.robustOp v s = sSup ((fun π => sInf (M.stepVal v s π '' M.U s) -
                  (fun _ => (0:ℝ)) π) '' stdSimplex ℝ A) := by
                intro v s; simp only [SRMDP.robustOp, sub_zero]
              have h0nn : ∀ π ∈ stdSimplex ℝ A, 0 ≤ (fun _ : A → ℝ => (0:ℝ)) π := fun _ _ => le_refl _
              have hMTreg : ∀ v w : S → ℝ, ∀ c : ℝ, (∀ s', v s' ≤ w s' + c) → ∀ s,
                  M.regOp b v s ≤ M.regOp b w s + M.γ * c := by
                intro v w c h s; rw [hregEq, hregEq]; exact hmonoG _ hklnn v w c h s
              have hMTrob : ∀ v w : S → ℝ, ∀ c : ℝ, (∀ s', v s' ≤ w s' + c) → ∀ s,
                  M.robustOp v s ≤ M.robustOp w s + M.γ * c := by
                intro v w c h s; rw [hrobEq, hrobEq]; exact hmonoG _ h0nn v w c h s
              have hreg_le_rob : ∀ v s, M.regOp b v s ≤ M.robustOp v s := by
                intro v s
                rw [hregEq, hrobEq]
                apply csSup_le (hne.image _)
                rintro _ ⟨π, hπ, rfl⟩
                have h1 := le_csSup (hbddG _ h0nn v s) ⟨π, hπ, rfl⟩
                have h2 := hklnn π hπ
                simp only at h1 h2 ⊢
                linarith
              have hrob_le_reg : ∀ v s, M.robustOp v s ≤ M.regOp b v s + Real.log (Fintype.card A : ℝ) / b := by
                intro v s
                rw [hregEq, hrobEq]
                apply csSup_le (hne.image _)
                rintro _ ⟨π, hπ, rfl⟩
                have h1 := le_csSup (hbddG _ hklnn v s) ⟨π, hπ, rfl⟩
                have h2 := hklle π hπ
                have h3 : kl π (fun _ => 1 / (Fintype.card A : ℝ)) / b ≤ Real.log (Fintype.card A : ℝ) / b :=
                  div_le_div_of_nonneg_right h2 hb.le
                simp only at h1 ⊢
                linarith
              have hcmp : ∀ F : (S → ℝ) → (S → ℝ), (∀ v w : S → ℝ, ∀ c : ℝ, (∀ s', v s' ≤ w s' + c) →
                  ∀ s, F v s ≤ F w s + M.γ * c) →
                  ∀ v w : S → ℝ, ∀ δ : ℝ, (∀ s, v s ≤ F v s + δ) → (∀ s, F w s ≤ w s) →
                  ∀ s, (1 - M.γ) * (v s - w s) ≤ δ := by
                intro F hF v w δ hv hw s
                haveI : Nonempty S := ⟨s⟩
                obtain ⟨s0, hs0⟩ := Finite.exists_max (fun s => v s - w s)
                have hle : ∀ s', v s' ≤ w s' + (v s0 - w s0) := fun s' => by have : v s' - w s' ≤ v s0 - w s0 := hs0 s'; linarith
                have h1 := hv s0
                have h2 := hF v w _ hle s0
                have h3 := hw s0
                have h4 : v s - w s ≤ v s0 - w s0 := hs0 s
                have h5 : (1 - M.γ) * (v s0 - w s0) ≤ δ := by nlinarith
                nlinarith
              have hlip : LipschitzWith ⟨M.γ, hγ0.le⟩ (M.regOp b) := by
                apply LipschitzWith.of_dist_le_mul
                intro v w
                show dist (M.regOp b v) (M.regOp b w) ≤ M.γ * dist v w
                rw [dist_pi_le_iff (mul_nonneg hγ0.le dist_nonneg)]
                intro s
                rw [Real.dist_eq, abs_sub_le_iff]
                have hvw : ∀ s', v s' ≤ w s' + dist v w := fun s' => by
                  have := dist_le_pi_dist v w s'; rw [Real.dist_eq] at this
                  linarith [le_abs_self (v s' - w s')]
                have hwv : ∀ s', w s' ≤ v s' + dist v w := fun s' => by
                  have := dist_le_pi_dist w v s'; rw [Real.dist_eq, dist_comm] at this
                  linarith [le_abs_self (w s' - v s')]
                constructor
                · have := hMTreg v w _ hvw s; linarith
                · have := hMTreg w v _ hwv s; linarith
              have hcon : ContractingWith ⟨M.γ, hγ0.le⟩ (M.regOp b) := by
                refine ⟨?_, hlip⟩
                exact NNReal.coe_lt_coe.mp hγ1
              have huniq : ∀ v w, M.regOp b v = v → M.regOp b w = w → v = w := by
                intro v w hv hw; funext s
                have h1 := hcmp _ hMTreg v w 0 (fun s => by rw [hv]; linarith) (fun s => by rw [hw]) s
                have h2 := hcmp _ hMTreg w v 0 (fun s => by rw [hw]; linarith) (fun s => by rw [hv]) s
                have : 0 < 1 - M.γ := by linarith
                nlinarith
              have hamgm : ∀ (wt t : S → ℝ), (∀ i, 0 ≤ wt i) → ∑ i, wt i ≤ 1 → (∀ i, 0 ≤ t i) →
                  ∏ i, t i ^ wt i ≤ ∑ i, wt i * t i + (1 - ∑ i, wt i) := by
                intro wt t hw hW ht
                have h := Real.geom_mean_le_arith_mean_weighted (s := (Finset.univ : Finset (Option S)))
                  (fun o => o.elim (1 - ∑ i, wt i) wt) (fun o => o.elim 1 t)
                  (by intro o _; cases o with
                    | none => simp only [Option.elim]; linarith
                    | some i => simp only [Option.elim]; exact hw i)
                  (by rw [Fintype.sum_option]; simp only [Option.elim]; ring)
                  (by intro o _; cases o with
                    | none => simp only [Option.elim]; norm_num
                    | some i => simp only [Option.elim]; exact ht i)
                rw [Fintype.prod_option, Fintype.sum_option] at h
                simp only [Option.elim, Real.one_rpow, one_mul, mul_one] at h
                linarith
              have hgeo : ∀ (wt : S → ℝ), (∀ i, 0 ≤ wt i) → ∑ i, wt i ≤ 1 → ∀ x y : S → ℝ,
                  (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∀ l m : ℝ, 0 ≤ l → 0 ≤ m → l + m = 1 →
                  l * ∏ i, x i ^ wt i + m * ∏ i, y i ^ wt i ≤ ∏ i, (l * x i + m * y i) ^ wt i := by
                intro wt hw hW x y hx hy l m hl hm hlm
                have hz : ∀ i, 0 < l * x i + m * y i := by
                  intro i
                  rcases hl.eq_or_lt with h0 | hlp
                  · rw [← h0] at hlm ⊢; rw [zero_add] at hlm; rw [hlm]; linarith [hy i]
                  · have := mul_pos hlp (hx i); have := mul_nonneg hm (hy i).le; linarith
                have hG : 0 < ∏ i, (l * x i + m * y i) ^ wt i :=
                  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hz i) _
                have hdiv : ∀ u : S → ℝ, (∀ i, 0 < u i) → ∏ i, u i ^ wt i =
                    (∏ i, (u i / (l * x i + m * y i)) ^ wt i) * ∏ i, (l * x i + m * y i) ^ wt i := by
                  intro u hu
                  rw [← Finset.prod_mul_distrib]
                  apply Finset.prod_congr rfl; intro i _
                  rw [← Real.mul_rpow (div_nonneg (hu i).le (hz i).le) (hz i).le, div_mul_cancel₀ _ (hz i).ne']
                have hax := hamgm wt (fun i => x i / (l * x i + m * y i)) hw hW
                  (fun i => div_nonneg (hx i).le (hz i).le)
                have hay := hamgm wt (fun i => y i / (l * x i + m * y i)) hw hW
                  (fun i => div_nonneg (hy i).le (hz i).le)
                have hcomb : l * (∑ i, wt i * (x i / (l * x i + m * y i)) + (1 - ∑ i, wt i)) +
                    m * (∑ i, wt i * (y i / (l * x i + m * y i)) + (1 - ∑ i, wt i)) = 1 := by
                  have : l * ∑ i, wt i * (x i / (l * x i + m * y i)) +
                      m * ∑ i, wt i * (y i / (l * x i + m * y i)) = ∑ i, wt i := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    apply Finset.sum_congr rfl; intro i _
                    field_simp [(hz i).ne']
                  have hm' : m = 1 - l := by linarith
                  subst hm'
                  linear_combination this
                rw [hdiv x hx, hdiv y hy]
                have e1 := mul_le_mul_of_nonneg_left hax hl
                have e2 := mul_le_mul_of_nonneg_left hay hm
                have e3 : l * ∏ i, (x i / (l * x i + m * y i)) ^ wt i +
                    m * ∏ i, (y i / (l * x i + m * y i)) ^ wt i ≤ 1 := by linarith
                have e4 := mul_le_mul_of_nonneg_right e3 hG.le
                calc l * ((∏ i, (x i / (l * x i + m * y i)) ^ wt i) * ∏ i, (l * x i + m * y i) ^ wt i) +
                      m * ((∏ i, (y i / (l * x i + m * y i)) ^ wt i) * ∏ i, (l * x i + m * y i) ^ wt i)
                    = (l * ∏ i, (x i / (l * x i + m * y i)) ^ wt i +
                      m * ∏ i, (y i / (l * x i + m * y i)) ^ wt i) * ∏ i, (l * x i + m * y i) ^ wt i := by ring
                  _ ≤ 1 * ∏ i, (l * x i + m * y i) ^ wt i := e4
                  _ = ∏ i, (l * x i + m * y i) ^ wt i := one_mul _
              have htbdd : ∀ x : S → ℝ, (∀ s, 0 ≤ x s) → ∀ s, BddBelow ((fun P : A → S → ℝ =>
                  ∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')) '' M.U s) := by
                intro x hx s
                refine ⟨0, ?_⟩
                rintro _ ⟨P, _, rfl⟩
                apply Finset.sum_nonneg; intro a _
                apply mul_nonneg
                · exact div_nonneg (Real.exp_pos _).le hn.le
                · exact Finset.prod_nonneg fun s' _ => Real.rpow_nonneg (hx s') _
              have hconvex : Convex ℝ {x : S → ℝ | ∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s} := by
                intro x hx y hy l m hl hm hlm
                have hx1 : ∀ s, 1 ≤ x s := fun s => (hx s).1
                have hy1 : ∀ s, 1 ≤ y s := fun s => (hy s).1
                intro s
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                constructor
                · nlinarith [hx1 s, hy1 s, mul_le_mul_of_nonneg_left (hx1 s) hl, mul_le_mul_of_nonneg_left (hy1 s) hm]
                · apply le_csInf ((M.U_nonempty s).image _)
                  rintro _ ⟨P, hP, rfl⟩
                  have hPs := M.U_subset s hP
                  have hxP : x s ≤ ∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s') :=
                    (hx s).2.trans (csInf_le (htbdd x (fun s => by linarith [hx1 s]) s) ⟨P, hP, rfl⟩)
                  have hyP : y s ≤ ∑ a, M.omega b s a * ∏ s', y s' ^ (M.γ * P a s') :=
                    (hy s).2.trans (csInf_le (htbdd y (fun s => by linarith [hy1 s]) s) ⟨P, hP, rfl⟩)
                  have hterm : ∀ a, l * (M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')) +
                      m * (M.omega b s a * ∏ s', y s' ^ (M.γ * P a s')) ≤
                      M.omega b s a * ∏ s', (l * x s' + m * y s') ^ (M.γ * P a s') := by
                    intro a
                    have hom : 0 ≤ M.omega b s a := div_nonneg (Real.exp_pos _).le hn.le
                    have hW : ∑ i, M.γ * P a i ≤ 1 := by
                      rw [← Finset.mul_sum, (hPs a).2]; linarith
                    have := hgeo (fun i => M.γ * P a i) (fun i => mul_nonneg hγ0.le ((hPs a).1 i)) hW x y
                      (fun i => by linarith [hx1 i]) (fun i => by linarith [hy1 i]) l m hl hm hlm
                    have := mul_le_mul_of_nonneg_left this hom
                    linarith
                  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  linarith [mul_le_mul_of_nonneg_left hxP hl, mul_le_mul_of_nonneg_left hyP hm]
              have hclosed : IsClosed {x : S → ℝ | ∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s} := by
                have heq : {x : S → ℝ | ∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s} =
                    (⋂ s, {x : S → ℝ | 1 ≤ x s}) ∩ ⋂ s, ⋂ P ∈ M.U s,
                      {x : S → ℝ | x s ≤ ∑ a, M.omega b s a * ∏ s', x s' ^ (M.γ * P a s')} := by
                  ext x
                  simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
                  constructor
                  · intro hx
                    refine ⟨fun s => (hx s).1, fun s P hP => (hx s).2.trans
                      (csInf_le (htbdd x (fun s => by linarith [(hx s).1]) s) ⟨P, hP, rfl⟩)⟩
                  · rintro ⟨h1, h2⟩ s
                    refine ⟨h1 s, le_csInf ((M.U_nonempty s).image _) ?_⟩
                    rintro _ ⟨P, hP, rfl⟩; exact h2 s P hP
                rw [heq]
                apply IsClosed.inter
                · exact isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
                · refine isClosed_iInter fun s => isClosed_biInter fun P hP =>
                    isClosed_le (continuous_apply s) ?_
                  apply continuous_finset_sum; intro a _
                  apply Continuous.mul continuous_const
                  apply continuous_finset_prod; intro s' _
                  exact (continuous_apply s').rpow_const
                    (fun _ => Or.inr (mul_nonneg hγ0.le ((M.U_subset s hP a).1 s')))
              have h1γ : 0 < 1 - M.γ := by linarith
              have hreg0 : ∀ s, 0 ≤ M.regOp b 0 s := by
                intro s
                have h := hkey2 0 s
                rw [hTEQ] at h
                have h1 : 1 ≤ sInf ((fun P => φ 0 s P) '' M.U s) := by
                  apply le_csInf ((M.U_nonempty s).image _)
                  rintro _ ⟨P, hP, rfl⟩
                  show 1 ≤ φ 0 s P
                  rw [hφ]
                  calc (1:ℝ) = ∑ a : A, 1 / (Fintype.card A : ℝ) := by
                        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne']
                    _ ≤ _ := Finset.sum_le_sum fun a _ => by
                        apply div_le_div_of_nonneg_right _ hn.le
                        apply Real.one_le_exp
                        rw [hQf]
                        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
                        exact mul_nonneg hb.le (M.r_nonneg s a)
                have h2 : 1 ≤ Real.exp (b * M.regOp b 0 s) := h1.trans h
                have h3 : 0 ≤ b * M.regOp b 0 s := by
                  have := Real.log_le_log one_pos h2
                  rwa [Real.log_one, Real.log_exp] at this
                exact (mul_nonneg_iff_of_pos_left hb).mp h3
              obtain ⟨vfix, hvfix⟩ : ∃ v, M.regOp b v = v := ⟨_, hcon.fixedPoint_isFixedPt⟩
              refine ⟨⟨vfix, hvfix, fun w hw => huniq w vfix hw hvfix⟩, ?_⟩
              intro vt hvt
              have hvt_nn : ∀ s, 0 ≤ vt s := by
                intro s
                have h := hcmp _ hMTreg 0 vt 0 (fun s => by simp only [Pi.zero_apply, add_zero]; exact hreg0 s)
                  (fun s => by rw [hvt]) s
                simp only [Pi.zero_apply, zero_sub] at h
                nlinarith
              have hfeas_le : ∀ x : S → ℝ, (∀ s, 1 ≤ x s ∧ x s ≤ M.tOp b x s) →
                  ∀ s, x s ≤ Real.exp (b * vt s) := by
                intro x hx
                have hxpos : ∀ s, 0 < x s := fun s => by linarith [(hx s).1]
                have hxv : x = fun s => Real.exp (b * (Real.log (x s) / b)) := by
                  funext s; rw [mul_div_cancel₀ _ hb.ne', Real.exp_log (hxpos s)]
                have hv : ∀ s, Real.log (x s) / b ≤ M.regOp b (fun s => Real.log (x s) / b) s + 0 := by
                  intro s
                  have h1 := (hx s).2
                  rw [hxv] at h1
                  have h2 := h1.trans (hkey2 _ s)
                  rw [Real.exp_le_exp] at h2
                  rw [add_zero]
                  exact le_of_mul_le_mul_left h2 hb
                intro s
                have h := hcmp _ hMTreg _ vt 0 hv (fun s => by rw [hvt]) s
                have h' : Real.log (x s) / b ≤ vt s := by
                  by_contra hc; push_neg at hc
                  have := mul_pos h1γ (sub_pos.mpr hc)
                  linarith
                calc x s = Real.exp (b * (Real.log (x s) / b)) := by
                      rw [mul_div_cancel₀ _ hb.ne', Real.exp_log (hxpos s)]
                  _ ≤ Real.exp (b * vt s) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h' hb.le)
              refine ⟨⟨fun s => Real.exp (b * vt s), ?_, ?_, ?_, ?_⟩, hconvex, hclosed, ?_⟩
              · intro s
                refine ⟨Real.one_le_exp (mul_nonneg hb.le (hvt_nn s)), ?_⟩
                have := hkey1 vt s
                rw [hvt] at this
                exact this
              · intro x hx
                exact Finset.sum_le_sum fun s _ => hfeas_le x hx s
              · intro x hx hsum
                have := (Finset.sum_eq_sum_iff_of_le (fun s (_ : s ∈ Finset.univ) => hfeas_le x hx s)).mp hsum
                funext s
                exact this s (Finset.mem_univ s)
              · funext s
                simp only [logB, Real.log_exp]
                rw [mul_div_cancel_left₀ _ hb.ne']
              · intro ε hε hbε vs hvs s
                constructor
                · have h := hcmp M.robustOp hMTrob vt vs 0
                    (fun s => by have := hreg_le_rob vt s; rw [hvt] at this; linarith) (fun s => by rw [hvs]) s
                  by_contra hc; push_neg at hc
                  have := mul_pos h1γ (sub_pos.mpr hc)
                  linarith
                · have h := hcmp (M.regOp b) hMTreg vs vt (Real.log (Fintype.card A : ℝ) / b)
                    (fun s => by have := hrob_le_reg vs s; rw [hvs] at this; exact this)
                    (fun s => by rw [hvt]) s
                  have hb2 : Real.log (Fintype.card A : ℝ) ≤ b * (ε * (1 - M.γ)) :=
                    (div_le_iff₀ (mul_pos hε h1γ)).mp hbε
                  have hb3 : Real.log (Fintype.card A : ℝ) / b ≤ ε * (1 - M.γ) := by
                    rw [div_le_iff₀ hb]; linarith
                  by_contra hc; push_neg at hc
                  have := mul_pos h1γ (show 0 < vs s - vt s - ε by linarith)
                  nlinarith
