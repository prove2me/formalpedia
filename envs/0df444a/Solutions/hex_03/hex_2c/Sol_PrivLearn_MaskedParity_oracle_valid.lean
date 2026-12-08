-- Prove2me | solution 1 for PrivLearn.MaskedParity.oracle_valid
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T20:45:54.524632+00:00
-- url     : https://prove2.me/submissions/3f37f3c3-7a9b-43d7-8bcd-f4d4a6d188ae

import Mathlib
import Definitions.hex_f5.hex_78.Def_PrivLearn_MaskedParity_Model
import Definitions.hex_38.hex_68.Def_PrivLearn_MaskedParity_Oracle
import Theorems.hex_ba.hex_fc.Thm_PrivLearn_MaskedParity_eq_7

open PrivLearn PrivLearn.MaskedParity

namespace P2MHole01_f0ba794f
theorem solution {d : ℕ} (r : Fin d → ZMod (2 : ℕ)) :
  half (1 : ZMod (2 : ℕ)) (cMP r (1 : ZMod (2 : ℕ))) = half (1 : ZMod (2 : ℕ)) (cMP r (0 : ZMod (2 : ℕ))) := by
  funext u
  have hb : u.2.2 = 0 ∨ u.2.2 = 1 := by
    generalize u.2.2 = b
    revert b; decide
  rcases hb with hb | hb
  · simp [half, hb]
  · simp [half, cMP, hb]
end P2MHole01_f0ba794f

/-- When the b=1 half of `c_{r,a}` is taken, the value `(-1)^{r_i}` does not involve `a`, so the
two targets `c_{r,0}` and `c_{r,1}` have the same b=1 half. -/
lemma mp_h1_same {d : ℕ} (r : Fin d → ZMod 2) : half 1 (cMP r 1) = half 1 (cMP r 0) := by (first | exact P2MHole01_f0ba794f.solution r | (apply P2MHole01_f0ba794f.solution <;> assumption))

namespace P2MHole02_0acc0bb7
theorem solution {d : ℕ} (r : Fin d → ZMod (2 : ℕ)) (g : Dom d → ℝ → ℝ) :
  ip (half (0 : ZMod (2 : ℕ)) (fg g)) (half (0 : ZMod (2 : ℕ)) (cMP r (1 : ZMod (2 : ℕ)))) =
    -ip (half (0 : ZMod (2 : ℕ)) (fg g)) (half (0 : ZMod (2 : ℕ)) (cMP r (0 : ZMod (2 : ℕ)))) := by
  have hkey : ∀ u : Dom d, half 0 (cMP r 1) u = -(half 0 (cMP r 0) u) := by
    intro u
    by_cases h0 : u.2.2 = 0
    · have h1 : half 0 (cMP r 1) u = cMP r 1 u := by
        unfold half
        simp [h0]
      have h2 : half 0 (cMP r 0) u = cMP r 0 u := by
        unfold half
        simp [h0]
      rw [h1, h2]
      have hc1 : cMP r 1 u = (-1 : ℝ) ^ ((r ⬝ᵥ u.1 + 1).val) := by
        unfold cMP
        simp [h0]
      have hc0 : cMP r 0 u = (-1 : ℝ) ^ ((r ⬝ᵥ u.1).val) := by
        unfold cMP
        simp [h0, add_zero]
      rw [hc1, hc0]
      have hv : ∀ v : ZMod 2, (-1 : ℝ) ^ ((v + 1 : ZMod 2).val) = -((-1 : ℝ) ^ (v.val)) := by
        intro v
        have hz : v = 0 ∨ v = 1 := by revert v; decide
        rcases hz with rfl | rfl
        · have h1 : ((0 : ZMod 2) + 1).val = 1 := by decide
          have h2 : (0 : ZMod 2).val = 0 := by decide
          rw [h1, h2]
          norm_num
        · have h1 : ((1 : ZMod 2) + 1).val = 0 := by decide
          have h2 : (1 : ZMod 2).val = 1 := by decide
          rw [h1, h2]
          norm_num
      exact hv (r ⬝ᵥ u.1)
    · have h1 : half 0 (cMP r 1) u = 0 := by
        unfold half
        simp [h0]
      have h2 : half 0 (cMP r 0) u = 0 := by
        unfold half
        simp [h0]
      rw [h1, h2]
      simp
  unfold ip
  have hsum : (∑ u : Dom d, half 0 (fg g) u * half 0 (cMP r 1) u : ℝ) =
      -∑ u : Dom d, half 0 (fg g) u * half 0 (cMP r 0) u := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u _
    rw [hkey u]
    ring
  rw [hsum]
  ring
end P2MHole02_0acc0bb7

-- riskiest
/-- For b=0, `c_{r,1}(u) = (-1)^{r⊙x+1} = -(-1)^{r⊙x} = -c_{r,0}(u)`, so the b=0 correlation with
`f^0_g` flips sign when `a` flips. -/
lemma mp_h0_flip {d : ℕ} (r : Fin d → ZMod 2) (g : Dom d → ℝ → ℝ) :
    ip (half 0 (fg g)) (half 0 (cMP r 1)) = -ip (half 0 (fg g)) (half 0 (cMP r 0)) := by (first | exact P2MHole02_0acc0bb7.solution r g | (apply P2MHole02_0acc0bb7.solution <;> assumption))

/-- Validity, large branch: if `|⟨f^0_g, c^0_{r,a}⟩| ≥ τ` then `oracleO` takes the exact value
`qval (cMP r a) g`, so its error is `0 ≤ τ`. -/
lemma mp_valid_large {d : ℕ} (r : Fin d → ZMod 2) (a : ZMod 2) (g : Dom d → ℝ → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hb : |ip (half 0 (fg g)) (half 0 (cMP r a))| ≥ τ) :
    |oracleO r a g τ - qval (cMP r a) g| ≤ τ := by
  have ho : oracleO r a g τ = qval (cMP r a) g := by simp [oracleO, hb]
  rw [ho, sub_self, abs_zero]
  exact le_of_lt hτ

namespace P2MHole03_b6661b2c
theorem solution {d : ℕ} (r : Fin d → ZMod (2 : ℕ)) (a : ZMod (2 : ℕ)) (g : Dom d → ℝ → ℝ) (τ : ℝ)
  (hτ : (0 : ℝ) < τ) (hb : |ip (half (0 : ZMod (2 : ℕ)) (fg g)) (half (0 : ZMod (2 : ℕ)) (cMP r a))| < τ) :
  |oracleO r a g τ - qval (cMP r a) g| ≤ τ := by
  have ho : oracleO r a g τ = Cg g + ip (half 1 (fg g)) (half 1 (cMP r a)) := by
    simp [oracleO, hb]
  have hq : qval (cMP r a) g =
      Cg g + ip (half 0 (fg g)) (half 0 (cMP r a)) + ip (half 1 (fg g)) (half 1 (cMP r a)) :=
    eq_7 r a g
  rw [ho, hq]
  have hd : Cg g + ip (half 1 (fg g)) (half 1 (cMP r a)) -
      (Cg g + ip (half 0 (fg g)) (half 0 (cMP r a)) + ip (half 1 (fg g)) (half 1 (cMP r a))) =
      -ip (half 0 (fg g)) (half 0 (cMP r a)) := by ring
  rw [hd]
  simp [abs_neg]
  exact hb.le
end P2MHole03_b6661b2c

/-- Validity, small branch: if `|⟨f^0_g, c^0_{r,a}⟩| < τ` then `oracleO = C_g + ⟨f^1_g, c^1⟩` and
by equation (7) `qval = C_g + ⟨f^0_g, c^0⟩ + ⟨f^1_g, c^1⟩`, so the error is `|⟨f^0_g, c^0⟩| < τ ≤ τ`. -/
lemma mp_valid_small {d : ℕ} (r : Fin d → ZMod 2) (a : ZMod 2) (g : Dom d → ℝ → ℝ) (τ : ℝ)
    (hτ : 0 < τ) (hb : |ip (half 0 (fg g)) (half 0 (cMP r a))| < τ) :
    |oracleO r a g τ - qval (cMP r a) g| ≤ τ := by (first | exact P2MHole03_b6661b2c.solution r a g τ hτ hb | (apply P2MHole03_b6661b2c.solution <;> assumption))

/-- **The oracle `𝒪` is a valid SQ oracle that does not reveal `ā` on small correlations**
(proof of Theorem 5.16(2), pp. 30–31). For every target `c_{r,a}`, every real-valued query `g` and
every tolerance `τ > 0`, the answer `𝒪(g, τ)` is within `τ` of `E[g(u, c_{r,a}(u))]`; and whenever
`|⟨f^0_g, c^0_{r,0}⟩| < τ`, the oracle gives the same answer on `c_{r,0}` and on `c_{r,1}`. -/
theorem solution {d : ℕ} :
    (∀ (r : Fin d → ZMod 2) (a : ZMod 2) (g : Dom d → ℝ → ℝ) (τ : ℝ), 0 < τ →
      IsLabeledSQAnswer (cMP r a) g τ (oracleO r a g τ)) ∧
    (∀ (r : Fin d → ZMod 2) (g : Dom d → ℝ → ℝ) (τ : ℝ),
      |ip (half 0 (fg g)) (half 0 (cMP r 0))| < τ → oracleO r 0 g τ = oracleO r 1 g τ) := by
  constructor
  · intro r a g τ hτ
    unfold IsLabeledSQAnswer
    by_cases h : |ip (half 0 (fg g)) (half 0 (cMP r a))| < τ
    · exact mp_valid_small r a g τ hτ h
    · have hge : τ ≤ |ip (half 0 (fg g)) (half 0 (cMP r a))| :=
        (lt_or_ge (|ip (half 0 (fg g)) (half 0 (cMP r a))|) τ).resolve_left h
      exact mp_valid_large r a g τ hτ hge
  · intro r g τ hB0
    have hB1 : |ip (half 0 (fg g)) (half 0 (cMP r 1))| < τ := by
      rw [mp_h0_flip r g, abs_neg]
      exact hB0
    simp [oracleO, hB0, hB1]
    rw [mp_h1_same r]
