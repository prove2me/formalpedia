-- Prove2me | Definitions.hex_fa.hex_9c.Def_RNotes_P2M_PartI_entry_1_8_5_aux
-- name    : RNotes_P2M_PartI_entry_1_8_5_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T05:44:14.130658+00:00
-- url     : https://prove2.me/theorems/fa9c0980-86a2-5819-8512-594e466363d7
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_1_8_5_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_1_8_5_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_1_8_5_aux of the rnote repository at d8d674d3.

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_f5.hex_f2.Def_RNotes_PartI_Chapter02_Euler251Products
import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_84.hex_45.Def_RNotes_P2M_PartI_entry_1_8_2_p01
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI.Entry185Aux

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic

noncomputable section

/-- All four Euler products are positive. -/
lemma atoms_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < E q ∧ 0 < E (q^2) ∧ 0 < E (q^5) ∧ 0 < E (q^10) := by
  have hq2 : 0 < q^2 := pow_pos h0 2
  have hq21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq5 : 0 < q^5 := pow_pos h0 5
  have hq51 : q^5 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hq10 : 0 < q^10 := pow_pos h0 10
  have hq101 : q^10 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  exact ⟨E_pos q h0 h1, E_pos (q^2) hq2 hq21, E_pos (q^5) hq5 hq51,
    E_pos (q^10) hq10 hq101⟩

/-- The eta identity `euler_A`, in the shared `E` notation. -/
lemma h_eulerA (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    E (q^5)*(E q^4*E (q^10)^2-E (q^2)^2*E (q^5)^4) =
      -4*q*E q*E (q^2)*E (q^10)^5 :=
  RNotes.PartI.Chapter02.Euler251Products.euler_A q h0 h1

/-- Squaring `s₁` and clearing denominators gives the second lattice relation. -/
lemma h_s1sq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (1 - k q^2) * (E q^4 * E (q^10)^2) =
      (1 - 4*k q - k q^2) * (E (q^2)^2 * E (q^5)^4) := by
  have hs : RNotes.PartI.Chapter02.Entry_2_5_1.s1 q =
      E q^2 * E (q^10) / (E (q^2) * E (q^5)^2) :=
    RNotes.PartI.Chapter02.Entry_2_5_1.s_euler251 q h0 h1
  have hr := e182_s_ratio q h0 h1
  rw [hs] at hr
  have hk0 : 0 < k q := k_pos q h0 h1
  have hk1 : k q < 1 := k_lt_one q h0 h1
  have hE2 : E (q^2) ≠ 0 :=
    (E_pos (q^2) (pow_pos h0 2) (pow_lt_one₀ h0.le h1 (by norm_num))).ne'
  have hE5 : E (q^5) ≠ 0 :=
    (E_pos (q^5) (pow_pos h0 5) (pow_lt_one₀ h0.le h1 (by norm_num))).ne'
  have hc : 1 - k q^2 ≠ 0 := by
    have := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k q)
    nlinarith
  field_simp [hE2, hE5, hc] at hr
  linear_combination hr

/-- `1 + k - k² > 0` on the parameter range. -/
lemma h_a_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < 1 + k q - k q^2 := by
  have hk0 : 0 < k q := k_pos q h0 h1
  have hk1 : k q < 1 := k_lt_one q h0 h1
  have hmul : 0 < k q * (1 - k q) := mul_pos hk0 (sub_pos.mpr hk1)
  nlinarith

/-- `1 - 4k - k² > 0` on the parameter range (it is `s₁²(1-k²)`). -/
lemma h_b_pos (q : ℝ) (h0 : 0 < q) (h1 : q < 1) : 0 < 1 - 4*k q - k q^2 := by
  have hs := RNotes.PartI.Chapter02.Entry_2_5_1.s1_pos251 q h0 h1
  have hr := e182_s_ratio q h0 h1
  have hk0 : 0 < k q := k_pos q h0 h1
  have hk1 : k q < 1 := k_lt_one q h0 h1
  have hc : 0 < 1 - k q^2 := by
    have := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k q)
    nlinarith
  have hsq : 0 < (1 - 4*k q - k q^2)/(1 - k q^2) := by
    rw [← hr]
    positivity
  have hmul : 0 < (1 - 4*k q - k q^2)/(1 - k q^2) * (1 - k q^2) :=
    mul_pos hsq hc
  rwa [div_mul_cancel₀ _ hc.ne'] at hmul

/-- The fifth-power identity at `q`, normalized to the `k`-polynomial form. -/
lemma h_fifth1 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k q * (1 - k q^2)^2 * E q^6 =
      q * E (q^5)^6 * (1 + k q - k q^2) * (1 - 4*k q - k q^2)^2 := by
  obtain ⟨hk0, hk1, hu0, _hv0⟩ := k_parameterization q h0 h1
  have hk0 : 0 < k q := by simpa [k] using hk0
  have hk1 : k q < 1 := by simpa [k] using hk1
  have hu : (R q)^5 = k q * ((1 - k q)/(1 + k q))^2 := by simpa [k] using hu0
  have hfr := rr_fifth_real q h0 h1
  have hkne : k q ≠ 0 := hk0.ne'
  have hk1m : 1 - k q ≠ 0 := by linarith
  have hk1p : 1 + k q ≠ 0 := by linarith
  have hc : 1 - k q^2 ≠ 0 := by
    have := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k q)
    nlinarith
  have hc2 : (1 - k q^2)^2 ≠ 0 := pow_ne_zero 2 hc
  have hrat : ((1 - k q)/(1 + k q))^2 ≠ 0 := by
    exact pow_ne_zero 2 (div_ne_zero hk1m hk1p)
  have hkey : E q^6 / (q * E (q^5)^6) =
      (1 + k q - k q^2) * (1 - 4*k q - k q^2)^2 /
        (k q * (1 - k q^2)^2) := by
    rw [← hfr, hu]
    field_simp [hkne, hk1m, hk1p, hc, hc2, hrat]
    ring
  have hqne : q ≠ 0 := h0.ne'
  have hE5 : E (q^5) ≠ 0 :=
    (E_pos (q^5) (pow_pos h0 5) (pow_lt_one₀ h0.le h1 (by norm_num))).ne'
  field_simp [hqne, hE5, hkne, hc, hc2] at hkey
  linear_combination hkey

/-- The fifth-power identity at `q²`, normalized to the `k`-polynomial form. -/
lemma h_fifth2 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k q^2 * (1 - k q^2) * E (q^2)^6 =
      q^2 * E (q^10)^6 * (1 + k q - k q^2)^2 * (1 - 4*k q - k q^2) := by
  have hq20 : 0 < q^2 := pow_pos h0 2
  have hq21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  obtain ⟨hk0, hk1, _hu0, hv0⟩ := k_parameterization q h0 h1
  have hk0 : 0 < k q := by simpa [k] using hk0
  have hk1 : k q < 1 := by simpa [k] using hk1
  have hv : (R (q^2))^5 = k q^2 / ((1 - k q)/(1 + k q)) := by simpa [k] using hv0
  have hfr := rr_fifth_real (q^2) hq20 hq21
  have hq10 : (q^2)^5 = q^10 := by ring
  rw [hq10] at hfr
  have hkne : k q ≠ 0 := hk0.ne'
  have hk1m : 1 - k q ≠ 0 := by linarith
  have hk1p : 1 + k q ≠ 0 := by linarith
  have hc : 1 - k q^2 ≠ 0 := by
    have := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k q)
    nlinarith
  have hrat : ((1 - k q)/(1 + k q)) ≠ 0 := div_ne_zero hk1m hk1p
  have hkey : E (q^2)^6 / (q^2 * E (q^10)^6) =
      (1 + k q - k q^2)^2 * (1 - 4*k q - k q^2) /
        (k q^2 * (1 - k q^2)) := by
    rw [← hfr, hv]
    field_simp [hkne, hk1m, hk1p, hc, hrat]
    ring
  have hq2ne : q^2 ≠ 0 := pow_ne_zero 2 h0.ne'
  have hE10 : E (q^10) ≠ 0 :=
    (E_pos (q^10) (pow_pos h0 10) (pow_lt_one₀ h0.le h1 (by norm_num))).ne'
  field_simp [hq2ne, hE10, hkne, hc] at hkey
  linear_combination hkey

/-- The lattice relation `Q*`: `k y z⁵ = q c x w⁵`. -/
lemma h_Qstar (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k q * E (q^2) * E (q^5)^5 =
      q * (1 - k q^2) * E q * E (q^10)^5 := by
  have hA := h_eulerA q h0 h1
  have hB := h_s1sq q h0 h1
  have hE2 : E (q^2) ≠ 0 :=
    (E_pos (q^2) (pow_pos h0 2) (pow_lt_one₀ h0.le h1 (by norm_num))).ne'
  have key : E (q^2) * (k q * E (q^2) * E (q^5)^5) =
      E (q^2) * (q * (1 - k q^2) * E q * E (q^10)^5) := by
    linear_combination (-1/4) * ((1 - k q^2) * hA - E (q^5) * hB)
  exact mul_left_cancel₀ hE2 key

/-- The `q⁵` discriminant quotient (item p02). -/
lemma h_p02_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k q^5 * (1 + k q - k q^2) * E (q^5)^24 =
      q^5 * (1 - k q^2)^5 * (1 - 4*k q - k q^2) * E (q^10)^24 := by
  have hf1 := h_fifth1 q h0 h1
  have hf2 := h_fifth2 q h0 h1
  have hq := h_Qstar q h0 h1
  have h6 : (k q * E (q^2) * E (q^5)^5)^6 =
      (q * (1 - k q^2) * E q * E (q^10)^5)^6 := by rw [hq]
  have hq2pos : 0 < q^2 := pow_pos h0 2
  have hapos := h_a_pos q h0 h1
  have hbpos := h_b_pos q h0 h1
  have hE5 : 0 < E (q^5) :=
    E_pos (q^5) (pow_pos h0 5) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hE10 : 0 < E (q^10) :=
    E_pos (q^10) (pow_pos h0 10) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hprod : q^2 * (1 + k q - k q^2) * (1 - 4*k q - k q^2) *
      E (q^10)^6 * E (q^5)^6 ≠ 0 := by positivity
  have key : q^2 * (1 + k q - k q^2) * (1 - 4*k q - k q^2) *
        E (q^10)^6 * E (q^5)^6 * (k q^5 * (1 + k q - k q^2) * E (q^5)^24) =
      q^2 * (1 + k q - k q^2) * (1 - 4*k q - k q^2) *
        E (q^10)^6 * E (q^5)^6 *
        (q^5 * (1 - k q^2)^5 * (1 - 4*k q - k q^2) * E (q^10)^24) := by
    linear_combination (k q * (1 - k q^2)) * h6 -
      (k q^5 * E (q^5)^30) * hf2 +
      (q^6 * (1 - k q^2)^5 * E (q^10)^30) * hf1
  exact mul_left_cancel₀ hprod key

/-- The main discriminant quotient (item p01). -/
lemma h_p01_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    k q * (1 + k q - k q^2)^5 * E q^24 =
      q * (1 - k q^2) * (1 - 4*k q - k q^2)^5 * E (q^2)^24 := by
  have hf1 := h_fifth1 q h0 h1
  have hf2 := h_fifth2 q h0 h1
  have hp := h_p02_real q h0 h1
  have h34 : (k q * (1 - k q^2)^2 * E q^6)^4 =
      (q * E (q^5)^6 * (1 + k q - k q^2) * (1 - 4*k q - k q^2)^2)^4 := by
    rw [hf1]
  have h44 : (k q^2 * (1 - k q^2) * E (q^2)^6)^4 =
      (q^2 * E (q^10)^6 * (1 + k q - k q^2)^2 * (1 - 4*k q - k q^2))^4 := by
    rw [hf2]
  have hk0 : 0 < k q := k_pos q h0 h1
  have hk1 : k q < 1 := k_lt_one q h0 h1
  have hc : 0 < 1 - k q^2 := by
    have := mul_pos (sub_pos.mpr hk1) (by linarith : 0 < 1 + k q)
    nlinarith
  have hprod : k q^8 * (1 - k q^2)^8 ≠ 0 := by positivity
  have key : k q^8 * (1 - k q^2)^8 *
        (k q * (1 + k q - k q^2)^5 * E q^24) =
      k q^8 * (1 - k q^2)^8 *
        (q * (1 - k q^2) * (1 - 4*k q - k q^2)^5 * E (q^2)^24) := by
    linear_combination ((1 + k q - k q^2)^8 * (1 - 4*k q - k q^2)^8 * q^4) * hp +
      ((1 + k q - k q^2)^5 * k q^5) * h34 -
      (q * (1 - 4*k q - k q^2)^5 * (1 - k q^2)^5) * h44
  exact mul_left_cancel₀ hprod key

/-- `(-q;q)_∞ = E(q²)/E(q)`, transported to `qPochInf`. -/
lemma negpoch_bridge (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    qPochInf (-(x:ℂ)) (x:ℂ) = ((E (x^2)/E x : ℝ):ℂ) := by
  have hx : |x| < 1 := by simpa [abs_of_pos h0] using h1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (-x) x hx
  have hcast2 : (qPochR (-x) x : ℂ) = RNotes.qPochhammerInfinity (-(x:ℂ)) (x:ℂ) := by
    simpa only [RNotes.PartI.Chapter03.poch, Complex.ofReal_neg] using hcast
  have h1eq : qPochR (-x) x = E (x^2)/E x := by
    have hmul := RNotes.PartI.Chapter02.qPochR_neg_mul_self x hx
    have hEx : E x ≠ 0 := (E_pos x h0 h1).ne'
    change qPochR (-x) x * E x = E (x^2) at hmul
    rw [eq_div_iff hEx]
    exact hmul
  have hqpi : qPochInf (-(x:ℂ)) (x:ℂ) = RNotes.qPochhammerInfinity (-(x:ℂ)) (x:ℂ) := by
    unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
    rfl
  rw [hqpi, ← hcast2, h1eq]

end
end RamanujanLostNotebook.PartI.Entry185Aux


