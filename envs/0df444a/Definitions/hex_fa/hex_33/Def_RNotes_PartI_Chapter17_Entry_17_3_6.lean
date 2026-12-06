-- Prove2me | Definitions.hex_fa.hex_33.Def_RNotes_PartI_Chapter17_Entry_17_3_6
-- name    : RNotes_PartI_Chapter17_Entry_17_3_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:14:56.221679+00:00
-- url     : https://prove2.me/theorems/fa33fa3a-d0d3-5f3c-9f3d-98c84bbd7b44
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_6
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_6 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.6

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.6.
The statement is the proposition `RNotes.PartI.Chapter17.e17306` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_6

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

private theorem equal_of_nonneg_squares {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

private theorem K_bridge (a : ℝ) (ha : 0 ≤ a) :
    K a = completeEllipticK (Real.sqrt a) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt ha]

/-- Uniformization using the chapter's parameter a, rather than the modulus
sqrt a used by the Chapter 5 bridge. -/
private theorem parameter_uniformization (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      Real.sqrt a = thetaModulus (nome a) ∧
      Real.sqrt (1-a) = thetaComplement (nome a) ∧
      K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) = Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hnome : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc, ← K_bridge (1-a) (sub_nonneg.mpr ha1.le),
      ← K_bridge a ha0.le] <;> congr 1 <;> ring
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hnome] at h
  obtain ⟨hq0,hq1,hk,hkc,hK⟩ := h
  exact ⟨hq0,hq1,hk,hc.symm.trans hkc,
    (K_bridge a ha0.le).trans hK⟩

/-- The even-index extraction identity, derived entirely from quadratic
duplication and the quartic identity. -/
private theorem theta_sum_four (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q + thetaFour q = 2 * thetaThree (q^4) := by
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq40 : 0 < q^4 := pow_pos hq0 4
  have hq41 : q^4 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  obtain ⟨_,hp3,hp4⟩ := theta_constants_pos q hq0 hq1
  have hp34 := (theta_constants_pos (q^4) hq40 hq41).2.1
  obtain ⟨h3,h4,_⟩ := theta_duplication q hq0 hq1
  obtain ⟨h3',h4',_⟩ := theta_duplication (q^2) hq20 hq21
  rw [show (q^2)^2 = q^4 by ring] at h3' h4'
  have hquart := theta_quartic (q^2) hq20 hq21
  have hprod : thetaThree q * thetaFour q = thetaFour (q^2)^2 := by
    apply equal_of_nonneg_squares (mul_nonneg hp3.le hp4.le) (sq_nonneg _)
    calc
      (thetaThree q * thetaFour q)^2 =
          (thetaThree (q^2)^2 + thetaTwo (q^2)^2) *
            (thetaThree (q^2)^2 - thetaTwo (q^2)^2) := by
        rw [mul_pow,h3,h4]
      _ = thetaThree (q^2)^4 - thetaTwo (q^2)^4 := by ring
      _ = (thetaFour (q^2)^2)^2 := by rw [hquart]; ring
  apply equal_of_nonneg_squares (add_nonneg hp3.le hp4.le)
    (mul_nonneg (by norm_num) hp34.le)
  calc
    (thetaThree q + thetaFour q)^2 =
        thetaThree q^2 + thetaFour q^2 +
          2*(thetaThree q*thetaFour q) := by ring
    _ = 2*(thetaThree (q^2)^2 + thetaFour (q^2)^2) := by
      rw [h3,h4,hprod]
      ring
    _ = (2*thetaThree (q^4))^2 := by rw [h3',h4']; ring

/-- The decomposition into even and odd indices at the fourth-power nome. -/
private theorem theta_three_fourth (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    thetaThree q = thetaThree (q^4) + thetaTwo (q^4) := by
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hq40 : 0 < q^4 := pow_pos hq0 4
  have hq41 : q^4 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hp3 := (theta_constants_pos q hq0 hq1).2.1
  obtain ⟨hp24,hp34,_⟩ := theta_constants_pos (q^4) hq40 hq41
  obtain ⟨h3,_,_⟩ := theta_duplication q hq0 hq1
  obtain ⟨h3',_,h2'⟩ := theta_duplication (q^2) hq20 hq21
  rw [show (q^2)^2 = q^4 by ring] at h3' h2'
  apply equal_of_nonneg_squares hp3.le (add_nonneg hp34.le hp24.le)
  calc
    thetaThree q^2 = thetaThree (q^2)^2 + thetaTwo (q^2)^2 := h3
    _ = (thetaThree (q^4) + thetaTwo (q^4))^2 := by
      rw [h3',h2']
      ring

private theorem fourth_root_eq (x : ℝ) (hx : 0 ≤ x) :
    rp x (1/4) = Real.sqrt (Real.sqrt x) := by
  unfold rp
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

/-- Entry 17.3.6: `e17306` holds for all parameters. -/
theorem entry_17_3_6 (a b m : ℝ) : RNotes.PartI.Chapter17.e17306 a b m := by
  unfold RNotes.PartI.Chapter17.e17306
  rintro ⟨hdeg,hmult⟩
  rcases (show 0<a ∧ a<1 ∧ 0<b ∧ b<1 ∧ nome b=nome a^16 from hdeg) with
    ⟨ha0,ha1,hb0,hb1,hnome⟩
  obtain ⟨hqa0,hqa1,hka,hca,hKa⟩ := parameter_uniformization a ha0 ha1
  obtain ⟨hqb0,hqb1,hkb,hcb,hKb⟩ := parameter_uniformization b hb0 hb1
  obtain ⟨h2a,h3a,h4a⟩ := theta_constants_pos (nome a) hqa0 hqa1
  obtain ⟨h2b,h3b,h4b⟩ := theta_constants_pos (nome b) hqb0 hqb1
  have hroota : rp (1-a) (1/4) = thetaFour (nome a)/thetaThree (nome a) := by
    rw [fourth_root_eq _ (sub_nonneg.mpr ha1.le),hca]
    unfold thetaComplement
    rw [← div_pow,Real.sqrt_sq (div_nonneg h4a.le h3a.le)]
  have hrootb : rp b (1/4) = thetaTwo (nome b)/thetaThree (nome b) := by
    rw [fourth_root_eq _ hb0.le,hkb]
    unfold thetaModulus
    rw [← div_pow,Real.sqrt_sq (div_nonneg h2b.le h3b.le)]
  have hm : m = K a / K b := hmult
  have hm2 : m = (thetaThree (nome a)/thetaThree (nome b))^2 := by
    rw [hm,hKa,hKb,div_pow]
    field_simp [Real.pi_ne_zero,h3b.ne'] <;> ring
  have hsqrtm : Real.sqrt m = thetaThree (nome a)/thetaThree (nome b) := by
    rw [hm2,Real.sqrt_sq (div_nonneg h3a.le h3b.le)]
  have hq4 := theta_three_fourth (nome a^4) (pow_pos hqa0 4)
    (pow_lt_one₀ hqa0.le hqa1 (by decide))
  rw [show (nome a^4)^4 = nome a^16 by ring,← hnome] at hq4
  have hsum := theta_sum_four (nome a) hqa0 hqa1
  rw [hq4] at hsum
  rw [hsqrtm,hroota,hrootb]
  have hd : 1+thetaFour (nome a)/thetaThree (nome a) ≠ 0 := by positivity
  apply (eq_div_iff hd).2
  calc
    _ = (thetaThree (nome a)+thetaFour (nome a))/(2*thetaThree (nome b)) := by
      field_simp [h3a.ne',h3b.ne'] <;> ring
    _ = _ := by rw [hsum]; field_simp [h3b.ne'] <;> ring

end RNotes.PartI.Chapter17.Entry_17_3_6


