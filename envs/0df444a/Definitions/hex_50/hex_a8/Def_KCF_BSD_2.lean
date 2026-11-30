-- Prove2me | Definitions.hex_50.hex_a8.Def_KCF_BSD_2
-- name    : KCF_BSD_2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:27:31.615769+00:00
-- url     : https://prove2.me/theorems/50a808b8-4719-4f40-bd7e-8a5071e0aa5f
-- title:
--   List bootstrap (Theorem 5.1), continuation part 2
-- statement:
--   Continuation part 2 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2), following `KCF_BSB_1`–`KCF_BSB_4`. This part contains the lower bound on the success probability of a single trial in both cases (seed colouring found, or constellation used).
--
--   Together with the earlier parts, these files prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_06.hex_53.Def_KCF_BSD_1

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem avg_nonneg (D : ℕ) (P : ℕ → Prop) :
    0 ≤ (∑ y ∈ Finset.range (4 ^ D), (if P y then (1 : ℝ) else 0)) / 4 ^ D := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg (fun y _ => by split_ifs <;> norm_num)

theorem gSeed_nonneg (P : Program) (I : ListInstance) (By : ℕ) (V : ℝ) (hV0 : 0 ≤ V) (hV : V ≤ 1) :
    0 ≤ gSeed P I By V := hV0.trans (gSeed_ge P I By V hV)

section
variable {I : ListInstance} {W : ℕ}

set_option maxHeartbeats 1000000 in
theorem trial_q (k Dl R0 r m ℓ : ℕ) (PSd PL PT : Program) (qS pL qL pT qT : Polynomial ℕ) (C : ℝ)
    (TT : ListQInstance → ℝ) (BS Bx Bt ES EL ET STEP cur : ℕ) (σ0 : ℕ → ℤ) (hT : TC I W m ℓ r STEP cur σ0)
    (h44 : σ0 44 = 0) (hn : 1 ≤ I.n)
    (hRS : AllRunsBounded PSd qS (encList I) BS) (hqS : qS.eval (bitSize (encList I)) ≤ ES)
    (hSTS : 2 ^ ES + zL I + CPof PSd + 1 ≤ STEP) (hroomS : 4 * (2 ^ ES + cur + CPof PSd) + 4 < 2 ^ W)
    (hroomS2 : cur + STEP + zL I + 20 < 2 ^ W)
    (hE : StepEnv I W k Dl R0 r (m * (r + 1)) PL pL qL C Bx EL STEP (cur + STEP)) (hmW : m + 2 < 2 ^ W)
    (hF : FE I W PT pT qT TT (r * ℓ) Bt ET STEP (cur + STEP)) (hℓW : ℓ + 2 < 2 ^ W) (hm : 1 ≤ m)
    (hrm : r * ℓ ≤ m)
    (Δ₁ : ℕ) (β₀ cS : ℝ)
    (hseed : ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
      1 - expErr cS I.n ≤ coinFrac PSd (encList I) BS (IsColoringOutput I))
    (q0 : ℝ) (hq00 : 0 ≤ q0) (hq01 : q0 ≤ 1 / 4)
    (hA : q0 ^ (ℓ + 1) ≤ 1 - expErr cS I.n)
    (hβ0 : 0 < β₀) (hr : 1 ≤ r) (hR0 : 1 ≤ R0)
    (hq0d : q0 = (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (min β₀ 1 / 8) / 8)
    (hMn : ((m * (r + 1) : ℕ) : ℝ) + I.n / R0 ≤ min β₀ 1 * I.n / 2)
    (hDl : r * (1 + 4 * (k * Δ₁)) ≤ Dl) (hrl2 : (r : ℝ) * ℓ ≤ 2 * q0 * m) :
    PSHT W (TRIAL k Dl R0 r PSd PL PT) (· = σ0)
      (TPost I W m ℓ r STEP cur (STEP + k ^ (m * (r + 1)) * STEP + STEP) σ0) f44
      (fun _ => if ListColorable I then q0 ^ (ℓ + 1) else 0) (KTRIAL I k r m ℓ BS Bx Bt)
      (CTRIAL I k Dl R0 r m ℓ PSd PL PT BS Bx Bt) := by
  have hK1 : (1 / 4 : ℝ) ≤ 1 - expErr 1 I.n := by
    unfold expErr
    have h1 : Real.exp (-(1 * (I.n : ℝ))) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by
      have : (1 : ℝ) ≤ I.n := by exact_mod_cast hn
      linarith)
    have h2 : Real.exp (-1 : ℝ) < 3 / 4 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hqp : 0 ≤ q0 ^ ℓ := pow_nonneg hq00 ℓ
  have hq1 : q0 ≤ 1 := by linarith
  have hqℓ1 : q0 ^ ℓ ≤ 1 := pow_le_one₀ hq00 hq1
  have hqs1 : q0 ^ (ℓ + 1) ≤ 1 := pow_le_one₀ hq00 hq1

  have gA := trial_gen k Dl R0 r m ℓ PSd PL PT qS pL qL pT qT C TT BS Bx Bt ES EL ET STEP cur σ0 hT hn hRS hqS
    hSTS hroomS hroomS2 hE hmW hF hℓW hm hrm (1 / 4) q0 (by norm_num) hK1 hq00 PhiA GAc
    (phiA_math I k Dl R0 r (m * (r + 1)))
    (fun b s l hb _ => by simp [PhiA, hb])
    (fun b Wl hb _ _ _ => by
      simp only [PhiA, if_neg hb]
      exact mul_nonneg (mul_nonneg (by norm_num) hqp) (avg_nonneg _ _))
  rw [h44] at gA
  have eA : gSeed PSd I BS (PhiA 0 0 []) = coinFrac PSd (encList I) BS (IsColoringOutput I) :=
    gSeed_A PSd I BS 0 (by norm_num)
  by_cases hcol : ListColorable I
  · obtain ⟨w, hw⟩ := hcol
    by_cases hbad : (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n
    · refine gA.mono (fun _ h => h) (fun _ h => h) f44_inv f44_inv (Inv16.const _) (Inv16.const _)
        (fun _ _ => le_rfl) (fun σ _ => ?_) le_rfl le_rfl
      rw [if_pos ⟨w, hw⟩, eA]
      exact hA.trans (hseed w hw hbad)
    ·
      set β : ℝ := min β₀ 1 with hβ
      set π : ℝ := (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r with hπ
      set ρ : ℝ := β / 8 with hρ
      set γ : ℝ := 4 * q0 with hγ
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      set κ : ℝ := (1 / 4) * q0 ^ ℓ / m with hκ
      have hβ0' : 0 < β := lt_min hβ0 one_pos
      have hβ1 : β ≤ 1 := min_le_right _ _
      have hπ0 : 0 ≤ π := by positivity
      have hπ1 : π ≤ 1 := by
        rw [hπ]
        exact mul_le_one₀ (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num))
      have hγπρ : π * ρ = 2 * γ := by rw [hγ, hq0d, hρ, hπ]; ring
      have hκ0 : 0 ≤ κ := by positivity
      have hκm : κ * m = (1 / 4) * q0 ^ ℓ := by rw [hκ]; field_simp
      have hCB : CaseB I k Δ₁ w Dl R0 r m β κ π ρ γ := by
        refine ⟨hw, ?_, hR0, hMn, hDl, hr, hκ0, ?_, hπ0, hπ1, by positivity, by rw [hρ]; linarith,
          by rw [hρ]; linarith, by positivity⟩
        · have : β * I.n ≤ β₀ * I.n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          linarith [not_le.mp hbad]
        · rw [hκm]; nlinarith
      have gB := trial_gen k Dl R0 r m ℓ PSd PL PT qS pL qL pT qT C TT BS Bx Bt ES EL ET STEP cur σ0 hT hn hRS hqS
        hSTS hroomS hroomS2 hE hmW hF hℓW hm hrm (1 / 4) q0 (by norm_num) hK1 hq00
        (PhiB I k Δ₁ w r m κ π ρ γ) (GBc I k Δ₁ w r m κ π ρ γ) (caseB_math hCB)
        (fun b s l hb hs => by simp [PhiB, hb, hs])
        (fun b Wl hb hnd hlt hlen => by
          have hfm := fin_math I k Δ₁ w hw hE.hML Wl r m ℓ hm hlen hlt q0 hq00
          have hdiv : Wl.length / (r + 1) = m := by rw [hlen]; exact Nat.mul_div_cancel _ (by omega)
          simp only [PhiB, if_neg hb, if_true, hdiv, sub_self, mul_zero, add_zero]
          set av := (∑ y ∈ Finset.range (4 ^ DC I),
            (if goodR I Wl r m ℓ q0 (palR (DC I) y) then (1 : ℝ) else 0)) / 4 ^ DC I
          have h1 : π * (sC I k Δ₁ w r Wl : ℝ) - γ * m ≤ m * av := by
            have : 2 * m * q0 + r * ℓ ≤ γ * m := by rw [hγ]; nlinarith
            linarith
          calc κ * (π * (sC I k Δ₁ w r Wl : ℝ) - γ * m) ≤ κ * (m * av) := mul_le_mul_of_nonneg_left h1 hκ0
            _ = 1 / 4 * q0 ^ ℓ * av := by rw [← mul_assoc, hκm])
      rw [h44] at gB
      refine gB.mono (fun _ h => h) (fun _ h => h) f44_inv f44_inv (Inv16.const _) (Inv16.const _)
        (fun _ _ => le_rfl) (fun σ _ => ?_) le_rfl le_rfl
      rw [if_pos ⟨w, hw⟩]
      have hv : PhiB I k Δ₁ w r m κ π ρ γ 0 0 [] = q0 ^ (ℓ + 1) := by
        have hs0 : sC I k Δ₁ w r [] = 0 := by simp [sC]
        simp only [PhiB, show ((0 : ℤ) = 1) = False from by norm_num, if_false, if_true, hs0, List.length_nil,
          Nat.zero_div, Nat.cast_zero, zero_add, sub_zero]
        have : κ * (π * (ρ * m) - γ * m) = κ * m * (π * ρ - γ) := by ring
        rw [this, hκm, hγπρ, hγ]; ring
      rw [← hv]
      exact gSeed_ge PSd I BS _ (by rw [hv]; exact hqs1)
  · refine gA.mono (fun _ h => h) (fun _ h => h) f44_inv f44_inv (Inv16.const _) (Inv16.const _)
      (fun _ _ => le_rfl) (fun σ _ => ?_) le_rfl le_rfl
    rw [if_neg hcol]
    exact gSeed_nonneg PSd I BS _ (by simp [PhiA]) (by simp [PhiA])

end

end KColoringFaster.ListBootstrap.BS
end


