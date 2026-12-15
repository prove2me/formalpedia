-- Prove2me | Definitions.hex_d5.hex_3c.Def_RNotes_P2M_PartI_theorem_1_6_1_p01
-- name    : RNotes_P2M_PartI_theorem_1_6_1_p01
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T05:45:55.2859+00:00
-- url     : https://prove2.me/theorems/d53c4ade-e75a-5180-b15b-0821867a7e91
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_1_6_1_p01
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_1_6_1_p01` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_1_6_1_p01 of the rnote repository at d8d674d3.

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_dc.hex_64.Def_RNotes_P2M_PartI_entry_1_6_1_p03
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_1_6_1_p01`

Title: Editorial degree-five phi difference.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Theorem 1.6.1, p. 27, eq. (i).
Follows from: only in part, from the degree-five theta/Euler identities in `entry_1_6_1_p03` (`entry163_phi`, `entry163_euler_A/B`) plus `thetaChi q = eulerF (-q) / eulerF (q^2)`.
-/
namespace RamanujanLostNotebook.PartI

open RNotes

/-- `thetaPhi 0 = 1`: only the `n = 0` term survives. -/
private theorem thetaPhi_zero : thetaPhi 0 = 1 := by
  unfold thetaPhi
  rw [tsum_eq_sum (s := ({0} : Finset ℤ))]
  · simp
  · intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    have hnat : n.natAbs ≠ 0 := by simpa using hn0
    exact zero_pow (pow_ne_zero 2 hnat)

/-- `thetaChi 0 = 1`. -/
private theorem thetaChi_zero : thetaChi 0 = 1 := by
  unfold thetaChi qPochInf
  simp

/-- `eulerF 0 = 1`. -/
private theorem eulerF_zero : eulerF 0 = 1 := by
  unfold eulerF qPochInf
  simp

/-- `thetaChi q = eulerF (-q) / eulerF (q^2)`. -/
theorem thetaChi_eq (q : ℂ) (hq : ‖q‖ < 1) :
    thetaChi q = entry163E (-q) / entry163E (q^2) := by
  have hq2 : ‖-q‖ < 1 := by simpa using hq
  have h := qPochhammerInfinity_even_odd (-q) (-q) hq2
  rw [show (-q)^2 = q^2 by ring] at h
  have hne : qPochhammerInfinity (q^2) (q^2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q^2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
  change qPochhammerInfinity (-q) (q^2) =
    qPochhammerInfinity (-q) (-q) / qPochhammerInfinity (q^2) (q^2)
  rw [eq_div_iff hne, h]
  ring

theorem theorem_1_6_1_p01 (q : ℂ) (hq : ‖q‖ < 1) (hden1 : (thetaChi (q)) ≠ 0) :
    (((thetaPhi (q)) ^ 2) - (5 * ((thetaPhi ((q ^ 5))) ^ 2))) = ((((-4) * ((eulerF ((q ^ 2))) ^ 2)) * (thetaChi ((q ^ 5)))) / (thetaChi (q))) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [thetaPhi_zero, thetaChi_zero, eulerF_zero]
    norm_num
  · have hn : ‖-q‖ < 1 := by simpa using hq
    have h2 := entry163_pow_norm_lt (-q) hn 2 (by norm_num)
    have h5 := entry163_pow_norm_lt (-q) hn 5 (by norm_num)
    have h10 := entry163_pow_norm_lt (-q) hn 10 (by norm_num)
    let X := entry163E (-q)
    let Y := entry163E (q^2)
    let Z := entry163E (-(q^5))
    let W := entry163E (q^10)
    have hX : X ≠ 0 := eulerPochhammerInfinity_ne_zero _ hn
    have hY : Y ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h2)
    have hZ : Z ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h5)
    have hW : W ≠ 0 := eulerPochhammerInfinity_ne_zero _ (by simpa using h10)
    have hA := entry163_euler_A (-q) hn (neg_ne_zero.mpr hq0)
    have hB := entry163_euler_B (-q) hn (neg_ne_zero.mpr hq0)
    simp only [show (-q)^2 = q^2 by ring, show (-q)^5 = -(q^5) by ring,
      show (-q)^10 = q^10 by ring] at hA hB
    change Z*(X^4*W^2-Y^2*Z^4) = -4*(-q)*X*Y*W^5 at hA
    change W*(Y^4*Z^2-(-q)*W^4*X^2) = Y*X*Z^5 at hB
    have hphi := entry163_phi (-q) hn (neg_ne_zero.mpr hq0)
    have hphi5 := entry163_phi (-(q^5)) (by simpa using h5)
      (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
    simp only [neg_neg, show (-q)^2 = q^2 by ring] at hphi
    simp only [neg_neg, show (-(q^5))^2 = q^10 by ring] at hphi5
    change thetaPhi q = X^2/Y at hphi
    change thetaPhi (q^5) = Z^2/W at hphi5
    have hchi := thetaChi_eq q hq
    have hchi5 := thetaChi_eq (q^5) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    rw [show (q^5)^2 = q^10 by ring] at hchi5
    change thetaChi q = X/Y at hchi
    change thetaChi (q^5) = Z/W at hchi5
    have hnum : 5*(Z^2/W)^2-(X^2/Y)^2 = 4*Z*Y^3/(X*W) := by
      have hh : Z*(5*Y^2*Z^4-X^4*W^2) = 4*Y^2*Z^5-4*q*X*Y*W^5 := by
        linear_combination -hA
      have hh' : X*(5*Y^2*Z^4-X^4*W^2) = 4*Z*W*Y^5 := by
        have hz : Z*(X*(5*Y^2*Z^4-X^4*W^2)-4*Z*W*Y^5) = 0 := by
          linear_combination X*hh - 4*Y*hB
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hZ)
      field_simp [hX,hY,hW]
      linear_combination hh'
    have hL : (X^2/Y)^2 - 5*(Z^2/W)^2 = -4*Z*Y^3/(X*W) := by
      linear_combination -hnum
    rw [hphi, hphi5, hchi, hchi5]
    change ((X^2/Y)^2 - 5*(Z^2/W)^2) = -4*Y^2*(Z/W)/(X/Y)
    rw [hL]
    field_simp [hX,hY,hZ,hW,hq0] <;> ring

end RamanujanLostNotebook.PartI


