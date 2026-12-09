-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_9_3_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T19:59:02.470255+00:00
-- url     : https://prove2.me/submissions/155d73c5-4d79-4dfe-9b74-23bf1394fcb3

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_c8.hex_1f.Def_RNotes_P2M_PartI_entry_1_9_3_p01_aux
import Definitions.hex_4b.hex_d0.Def_RNotes_P2M_PartI_entry_1_7_1_aux
import Theorems.hex_38.hex_83.Thm_RamanujanLostNotebook_PartI_entry_1_7_1_p03
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Definitions.hex_40.hex_a0.Def_RNotes_P2M_PartI_entry_1_7_1_p04_aux
import Theorems.hex_d2.hex_35.Thm_RamanujanLostNotebook_PartI_entry_1_7_1_p04
import Definitions.hex_52.hex_b2.Def_RNotes_P2M_PartI_entry_1_7_1_p03_aux
import Definitions.hex_40.hex_a0.Def_RNotes_P2M_PartI_entry_1_7_1_p04_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_9_3_p01`

Title: Psi dissection with two R arguments.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.9.3, p. 43, unnumbered.
Follows from: the five-dissection of `thetaPsi`, the theta refinements
`entry_1_7_1_p03` and `entry_1_7_1_p04`, and the product form of `ch1R`.
-/
namespace RamanujanLostNotebook.PartI

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (t : ℂ) (ht : t.re < 0) :
    ((thetaPsi ((Complex.exp ((t / 5))))) / (((Complex.exp ((t / 5))) ^ 3) * (thetaPsi (((Complex.exp (t)) ^ 5))))) = ((((1 - ((ch1R (t)) * ((ch1R ((2 * t))) ^ 2))) / ((ch1R (t)) * (ch1R ((2 * t))))) + ((1 + ((ch1R (t)) * ((ch1R ((2 * t))) ^ 2))) / (ch1R ((2 * t))))) + 1) := by
  let x : ℂ := Complex.exp (t / 5)
  let q : ℂ := Complex.exp t
  let u : ℂ := ch1R t
  let v : ℂ := ch1R (2 * t)
  have hx0 : x ≠ 0 := by dsimp [x]; exact Complex.exp_ne_zero _
  have hq0 : q ≠ 0 := by dsimp [q]; exact Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr ht
  have hx5 : x ^ 5 = q := by
    dsimp [x, q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hx3 : x ^ 3 = Complex.exp (3 * t / 5) := by
    dsimp [x]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hx2 : x ^ 2 = Complex.exp (2 * t / 5) := by
    dsimp [x]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hr : ‖x‖ < 1 := by
    dsimp [x]
    rw [Complex.norm_exp]
    apply Real.exp_lt_one_iff.mpr
    have hre : (t / 5).re = t.re / 5 := by simp
    rw [hre]
    linarith
  have hx5' : x ^ 5 = q := by
    dsimp [x, q]
    rw [← p71_exp_nat (t / 5) 5]
    congr 1
    ring
  have hx10 : x ^ 10 = q ^ 2 := by
    dsimp [x, q]
    rw [← p71_exp_nat (t / 5) 10, ← p71_exp_nat t 2]
    congr 1
    ring
  have hx15 : x ^ 15 = q ^ 3 := by
    dsimp [x, q]
    rw [← p71_exp_nat (t / 5) 15, ← p71_exp_nat t 3]
    congr 1
    ring
  have hx20 : x ^ 20 = q ^ 4 := by
    dsimp [x, q]
    rw [← p71_exp_nat (t / 5) 20, ← p71_exp_nat t 4]
    congr 1
    ring
  have hx25 : x ^ 25 = q ^ 5 := by
    dsimp [x, q]
    rw [← p71_exp_nat (t / 5) 25, ← p71_exp_nat t 5]
    congr 1
    ring
  have hpsi5 : thetaPsi (q ^ 5) ≠ 0 := by
    rw [e192_psi_platform]
    exact RNotes.PartII.Chapter04.Entry_4_2_6.psi_ne_zero _ (by
      change ‖(q : ℂ) ^ 5‖ < 1
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num))
  -- The five-dissection of `thetaPsi x`.
  have hdis : thetaPsi x / (x ^ 3 * thetaPsi (q ^ 5)) =
      1 + ramanujanTheta (q ^ 2) (q ^ 3) / (x ^ 3 * thetaPsi (q ^ 5)) +
        ramanujanTheta q (q ^ 4) / (x ^ 2 * thetaPsi (q ^ 5)) := by
    have hc := e192_core x hr
    rw [hx25, hx15, hx10, hx20, hx5'] at hc
    rw [RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (q ^ 3) (q ^ 2),
        RNotes.Entry_1_2_2_Probe.ramanujanTheta_swap (q ^ 4) q] at hc
    rw [← e192_platform_theta (q ^ 2) (q ^ 3), ← e192_platform_theta q (q ^ 4)] at hc
    have hD : x ^ 3 * thetaPsi (q ^ 5) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hx0) hpsi5
    have hE : x ^ 2 * thetaPsi (q ^ 5) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx0) hpsi5
    have hB : ramanujanTheta q (q ^ 4) / (x ^ 2 * thetaPsi (q ^ 5)) *
        (x ^ 3 * thetaPsi (q ^ 5)) = x * ramanujanTheta q (q ^ 4) := by
      rw [div_mul_eq_mul_div, div_eq_iff hE]
      ring
    rw [hc, div_eq_iff hD, add_mul, add_mul, div_mul_cancel₀ _ hD, hB]
    ring
  -- The base-10 products `p k = (q^k; q^10)_∞`, and the product forms of `u`, `v`.
  let p : ℕ → ℂ := fun k => RNotes.qPochhammerInfinity (q ^ k) (q ^ 10)
  have hu : u = x * (p 1 * p 4 * p 6 * p 9) / (p 2 * p 3 * p 7 * p 8) := by
    dsimp [u]
    rw [p71_ch1R_prod t ht]
    rw [show Complex.exp t = q by rfl]
    rw [show Complex.exp (t / 5) = x by rfl]
    have hs1 : RNotes.qPochhammerInfinity q (q ^ 5) =
        RNotes.qPochhammerInfinity q (q ^ 10) * RNotes.qPochhammerInfinity (q ^ 6) (q ^ 10) := by
      simpa only [pow_one, Nat.reduceAdd] using p93_split5 q hq 1
    have hs2 := p93_split5 q hq 2
    have hs3 := p93_split5 q hq 3
    have hs4 := p93_split5 q hq 4
    simp only [Nat.reduceAdd] at hs2 hs3 hs4
    rw [hs1, hs2, hs3, hs4]
    dsimp [p]
    ring
  have hv : v = x ^ 2 * (p 2 * p 8) / (p 4 * p 6) := by
    have ht2 : (2 * t).re < 0 := by
      have : (2 * t).re = 2 * t.re := by simp
      rw [this]; linarith
    dsimp [v]
    rw [p71_ch1R_prod (2 * t) ht2]
    have hq2 : Complex.exp (2 * t) = q ^ 2 := by simpa [q] using p71_exp_nat t 2
    rw [hq2]
    rw [show Complex.exp (2 * t / 5) = x ^ 2 by
      rw [show 2 * t / 5 = 2 * (t / 5) by ring, ← Complex.exp_nat_mul]
      rfl]
    dsimp [p]
    ring
  have hp : ∀ k : ℕ, 0 < k → p k ≠ 0 := by
    intro k hk
    dsimp [p]
    exact p71_qPoch_ne q hq0 hq k 10 hk (by norm_num)
  have huv : u * v = x ^ 3 * (p 1 * p 9) / (p 3 * p 7) := by
    rw [hu, hv]
    field_simp [hp 2 (by norm_num), hp 3 (by norm_num), hp 4 (by norm_num),
      hp 6 (by norm_num), hp 7 (by norm_num), hp 8 (by norm_num)]
  have huv2 : u * v ^ 2 = q * (p 1 * p 2 * p 8 * p 9) / (p 3 * p 4 * p 6 * p 7) := by
    rw [show u * v ^ 2 = (u * v) * v by ring, huv, hv]
    field_simp [hp 3 (by norm_num), hp 4 (by norm_num), hp 6 (by norm_num), hp 7 (by norm_num)]
    rw [hx5']
    ring
  -- The two ratio identities.
  have h1 := hp 1 (by norm_num)
  have h2 := hp 2 (by norm_num)
  have h3 := hp 3 (by norm_num)
  have h4 := hp 4 (by norm_num)
  have h5 := hp 5 (by norm_num)
  have h6 := hp 6 (by norm_num)
  have h7 := hp 7 (by norm_num)
  have h8 := hp 8 (by norm_num)
  have h9 := hp 9 (by norm_num)
  have h10 := hp 10 (by norm_num)
  have hpsi : thetaPsi (q ^ 5) = p 10 / p 5 := by
    dsimp only [p]
    exact p93_psi5 q hq0 hq
  have hU2 : ramanujanTheta (q ^ 2) (q ^ 3) / (x ^ 3 * thetaPsi (q ^ 5)) =
      (1 - u * v ^ 2) / (u * v) := by
    have hA := p93_A q hq0 hq
    rw [← e192_platform_theta (-(q ^ 3)) (-(q ^ 7)),
      ← e192_platform_theta (-(q ^ 4)) (-(q ^ 6)),
      ← e192_platform_theta (-q) (-(q ^ 9)),
      ← e192_platform_theta (-(q ^ 2)) (-(q ^ 8)),
      ← e192_platform_theta (-q) (-(q ^ 4)),
      ← e192_platform_theta (q ^ 2) (q ^ 3),
      p93_theta_negq3_negq7 q hq0 hq, p93_theta_negq4_negq6 q hq0 hq,
      p93_theta_negq_negq9 q hq0 hq, p93_theta_negq2_negq8 q hq0 hq,
      p93_theta_negq_negq4 q hq0 hq] at hA
    have hden : p 1 * p 6 * p 4 * p 9 * p 5 * p 10 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h6) h4) h9) h5) h10
    have hθ : ramanujanTheta (q ^ 2) (q ^ 3) =
        (p 3 * p 7 * p 10 * (p 4 * p 6 * p 10) -
            q * (p 1 * p 9 * p 10) * (p 2 * p 8 * p 10)) /
          (p 1 * p 6 * p 4 * p 9 * p 5 * p 10) := by
      rw [eq_div_iff hden]
      dsimp only [p]
      linear_combination hA.symm
    rw [hθ, hpsi, huv2, huv]
    field_simp
  have hV2 : ramanujanTheta q (q ^ 4) / (x ^ 2 * thetaPsi (q ^ 5)) =
      (1 + u * v ^ 2) / v := by
    have hB := p93_B q hq0 hq
    rw [← e192_platform_theta (-(q ^ 3)) (-(q ^ 7)),
      ← e192_platform_theta (-(q ^ 4)) (-(q ^ 6)),
      ← e192_platform_theta (-q) (-(q ^ 9)),
      ← e192_platform_theta (-(q ^ 2)) (-(q ^ 8)),
      ← e192_platform_theta (-(q ^ 2)) (-(q ^ 3)),
      ← e192_platform_theta q (q ^ 4),
      p93_theta_negq3_negq7 q hq0 hq, p93_theta_negq4_negq6 q hq0 hq,
      p93_theta_negq_negq9 q hq0 hq, p93_theta_negq2_negq8 q hq0 hq,
      p93_theta_negq2_negq3 q hq0 hq] at hB
    have hden : p 2 * p 7 * p 3 * p 8 * p 5 * p 10 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h7) h3) h8) h5) h10
    have hθ : ramanujanTheta q (q ^ 4) =
        (p 3 * p 7 * p 10 * (p 4 * p 6 * p 10) +
            q * (p 1 * p 9 * p 10) * (p 2 * p 8 * p 10)) /
          (p 2 * p 7 * p 3 * p 8 * p 5 * p 10) := by
      rw [eq_div_iff hden]
      dsimp only [p]
      linear_combination hB.symm
    rw [hθ, hpsi, huv2, hv]
    field_simp
  rw [show thetaPsi (Complex.exp (t / 5)) = thetaPsi x by rw [show Complex.exp (t / 5) = x by rfl]]
  rw [show (Complex.exp (t / 5)) ^ 3 = x ^ 3 by rw [show Complex.exp (t / 5) = x by rfl]]
  rw [show (Complex.exp t) ^ 5 = q ^ 5 by rw [show Complex.exp t = q by rfl]]
  rw [show ch1R t = u by rfl, show ch1R (2 * t) = v by rfl]
  rw [hdis, hU2, hV2]
  ring

