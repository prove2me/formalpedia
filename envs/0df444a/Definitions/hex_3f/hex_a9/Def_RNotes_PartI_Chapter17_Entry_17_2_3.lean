-- Prove2me | Definitions.hex_3f.hex_a9.Def_RNotes_PartI_Chapter17_Entry_17_2_3
-- name    : RNotes_PartI_Chapter17_Entry_17_2_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:34:40.871473+00:00
-- url     : https://prove2.me/theorems/3fa90e26-4356-5d07-8192-d7fb0625715c
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_3
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_3 of the rnote repository at 10f18208.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.2.3

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.3.
The statement is the proposition `RNotes.PartI.Chapter17.e17203` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_3

open RNotes RNotes.PartI.Chapter17

open RNotes.PartI.Chapter02.T1RRAlgebra (G H Z eta_factor cube_unique sq_unique)

local notation "E0" => RNotes.PartI.Chapter02.T1RRAnalytic.E
local notation "RR" => RNotes.PartI.Chapter02.R

private theorem f_eq_E0 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    f q = E0 q := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.E_cast q hq0 hq1
  simpa only [f, RNotes.eulerFunction, Complex.ofReal_re] using
    (congrArg Complex.re h).symm

private theorem eta_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < set1u q := by
  have h5 := pow_lt_one₀ hq0.le hq1 (by decide : (5 : ℕ) ≠ 0)
  unfold set1u rp
  rw [f_eq_E0 q hq0 hq1, f_eq_E0 (q^5) (pow_pos hq0 5) h5]
  exact div_pos (RNotes.PartI.Chapter02.T1RRAnalytic.E_pos q hq0 hq1)
    (mul_pos (Real.rpow_pos_of_pos hq0 _)
      (RNotes.PartI.Chapter02.T1RRAnalytic.E_pos (q^5) (pow_pos hq0 5) h5))

private theorem eta_sixth (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (set1u q)^6 = 1 / (RR q)^5 - (RR q)^5 - 11 := by
  have h5 := pow_lt_one₀ hq0.le hq1 (by decide : (5 : ℕ) ≠ 0)
  have hr : (q ^ (1/6 : ℝ))^6 = q := by
    rw [← Real.rpow_mul_natCast hq0.le]
    norm_num
  change (Real.rpow q (1/6))^6 = q at hr
  rw [RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real q hq0 hq1]
  unfold set1u rp
  rw [div_pow, mul_pow, hr, f_eq_E0 q hq0 hq1,
    f_eq_E0 (q^5) (pow_pos hq0 5) h5]

-- A cleared degree-two eta equation, together with its strict branch.
-- Both conclusions follow from the already established RR factorization.
private theorem eta_double (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let a := set1u q
    let b := set1u (q^2)
    (a^2)^2*(b^2)^2 + 5*a^2*b^2 - (a^2)^3 - (b^2)^3 = 0 ∧ a < b := by
  let a := set1u q
  let b := set1u (q^2)
  let k := RR q * RR (q^2)^2
  change (a^2)^2*(b^2)^2 + 5*a^2*b^2 - (a^2)^3 - (b^2)^3 = 0 ∧ a < b
  have h20 : 0 < q^2 := pow_pos hq0 2
  have h21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have ha : 0 < a := eta_pos q hq0 hq1
  have hb : 0 < b := eta_pos (q^2) h20 h21
  have hparam : 0 < k ∧ k < 1 ∧
      (RR q)^5 = k*((1-k)/(1+k))^2 ∧
      (RR (q^2))^5 = k^2/((1-k)/(1+k)) :=
    RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization q hq0 hq1
  obtain ⟨hk, hk1, hU, hV⟩ := hparam
  obtain ⟨hA, hB⟩ := eta_factor k ((RR q)^5) ((RR (q^2))^5) a b
    hk hk1 hU hV (eta_sixth q hq0 hq1) (eta_sixth (q^2) h20 h21)
  have hZ : 0 < Z k := by
    have hp : 0 < 1+k := by linarith only [hk]
    have he := mul_pos (sub_pos.mpr hk1) hp
    unfold Z
    nlinarith only [he]
  have hHe : H k = Z k + k := by unfold H Z; ring
  have hH : 0 < H k := by rw [hHe]; exact add_pos hZ hk
  have hG : 0 < G k := by
    by_contra! hn
    have hbad : G k * H k^2 / (k^2 * Z k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (H k)))
        (mul_nonneg (sq_nonneg k) hZ.le)
    rw [← hB] at hbad
    exact (not_le_of_gt (pow_pos hb 6)) hbad
  have hxy : a^2*b^2 = G k*H k/(k*Z k) := by
    apply cube_unique (mul_pos (pow_pos ha 2) (pow_pos hb 2))
      (div_pos (mul_pos hG hH) (mul_pos hk hZ))
    calc
      (a^2*b^2)^3 = a^6*b^6 := by ring
      _ = (G k*H k/(k*Z k))^3 := by
        rw [hA, hB]
        field_simp [hk.ne', hZ.ne'] <;> ring
  have he : (G k*H k/(k*Z k))^2 + 5*(G k*H k/(k*Z k)) = a^6+b^6 := by
    rw [hA, hB]
    have hz0 : 1-k^2 ≠ 0 := hZ.ne'
    unfold G H Z
    field_simp [hk.ne', hz0] <;> ring
  have hF : (a^2)^2*(b^2)^2 + 5*a^2*b^2 - (a^2)^3 - (b^2)^3 = 0 := by
    calc
      _ = (a^2*b^2)^2 + 5*(a^2*b^2) - (a^6+b^6) := by ring
      _ = 0 := by rw [hxy, he, sub_self]
  have hratio : a^6/b^6 = k*G k/(Z k*H k) := by
    rw [hA, hB]
    field_simp [hk.ne', hG.ne', hH.ne', hZ.ne'] <;> ring
  have hGlt : G k < Z k := by unfold G Z; linarith only [hk]
  have hklt : k < H k := by rw [hHe]; linarith only [hZ]
  have hlt : k*G k < Z k*H k := by
    calc
      _ < k*Z k := mul_lt_mul_of_pos_left hGlt hk
      _ < H k*Z k := mul_lt_mul_of_pos_right hklt hZ
      _ = _ := mul_comm _ _
  have hlt6 : a^6 < b^6 := by
    apply (div_lt_one (pow_pos hb 6)).mp
    rw [hratio]
    exact (div_lt_one (mul_pos hZ hH)).mpr hlt
  have hab : a < b := by
    by_contra! hba
    exact (not_le_of_gt hlt6) (pow_le_pow_left₀ hb.le hba 6)
  exact ⟨hF, hab⟩

-- Eliminate the intermediate squared eta ratio. No resultant oracle
-- and no extra analytic assumptions: the polynomial certificate is explicit.
private theorem degree_four_algebra (a b c : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hac : a < c)
    (h1 : (a^2)^2*(b^2)^2 + 5*a^2*b^2 - (a^2)^3 - (b^2)^3 = 0)
    (h2 : (b^2)^2*(c^2)^2 + 5*b^2*c^2 - (b^2)^3 - (c^2)^3 = 0) :
    (a*c)^3+(5/(a*c))^3 =
      (a/c)^5+(c/a)^5-8*((a/c)^3+(c/a)^3)+
        4*(a/c+c/a)+4/(a/c+c/a) := by
  let x := a^2
  let y := b^2
  let z := c^2
  let s := x+z
  let p := x*z
  change x^2*y^2 + 5*x*y - x^3 - y^3 = 0 at h1
  change y^2*z^2 + 5*y*z - y^3 - z^3 = 0 at h2
  have hxz : x ≠ z := by
    intro he
    exact (ne_of_lt hac) (sq_unique ha.le hc.le he)
  have hs : 0 < s := add_pos (pow_pos ha 2) (pow_pos hc 2)
  have hA : s*y^2 + 5*y - (s^2-p) = 0 := by
    have hh : (x-z)*(s*y^2 + 5*y - (s^2-p)) = 0 := by
      dsimp only [s, p]
      linear_combination h1 - h2
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hxz)
  have hB : y^3 + p*y^2 - s*p = 0 := by
    dsimp only [s, p] at hA ⊢
    linear_combination x*hA - h1
  let C := 5*(s^2-p)+s*p^2
  let D := 25+s^3-6*s*p
  have hDC : D*y = C := by
    dsimp only [D, C]
    linear_combination (5-s*p-s*y)*hA + s^2*hB
  have hR : s*C^2+5*C*D-(s^2-p)*D^2 = 0 := by
    rw [← hDC]
    linear_combination D^2*hA
  have hprod :
      s^2*((p^4+125*p)*s-s^6+13*s^4*p-33*s^2*p^2-4*p^3) = 0 := by
    dsimp only [C, D] at hR
    linear_combination hR
  have hT : (p^4+125*p)*s-s^6+13*s^4*p-33*s^2*p^2-4*p^3 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hs.ne')
  have hs0 : a^2+c^2 ≠ 0 := hs.ne'
  have hratio : a/c+c/a = s/(a*c) := by
    dsimp only [s, x, z]
    field_simp [ha.ne', hc.ne'] <;> ring
  have hinv : 4/(a/c+c/a) = 4*(a*c)/s := by
    rw [hratio]
    field_simp [ha.ne', hc.ne', hs.ne'] <;> ring
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 5 (mul_ne_zero ha.ne' hc.ne')) hs.ne')
  calc
    _ = (p^4+125*p)*s := by
      dsimp only [p, s, x, z]
      field_simp [ha.ne', hc.ne'] <;> ring
    _ = s^6-13*s^4*p+33*s^2*p^2+4*p^3 := by
      linear_combination hT
    _ = _ := by
      rw [hinv]
      dsimp only [p, s, x, z]
      field_simp [ha.ne', hc.ne', hs0] <;> ring

private theorem set1v_four (q : ℝ) (hq0 : 0 < q) :
    set1v q 4 = set1u (q^4) := by
  have hr : (q^4) ^ (1/6 : ℝ) = q ^ (4/6 : ℝ) := by
    rw [← Real.rpow_natCast_mul hq0.le]
    norm_num
  change f (q^4)/(q^(4/6 : ℝ)*f (q^(5*4 : ℕ))) =
    f (q^4)/((q^4)^(1/6 : ℝ)*f ((q^4)^5))
  rw [hr, show (q^4)^5 = q^(5*4 : ℕ) by ring]

/-- Entry 17.2.3: `e17203` holds for all parameters. -/
theorem entry_17_2_3 (q : ℝ) : RNotes.PartI.Chapter17.e17203 q := by
  unfold RNotes.PartI.Chapter17.e17203
  rintro ⟨hq0, hq1⟩
  have h20 : 0 < q^2 := pow_pos hq0 2
  have h21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h40 : 0 < (q^2)^2 := pow_pos h20 2
  have h41 : (q^2)^2 < 1 := pow_lt_one₀ h20.le h21 (by decide)
  obtain ⟨h1, hlt1⟩ := eta_double q hq0 hq1
  obtain ⟨h2, hlt2⟩ := eta_double (q^2) h20 h21
  change (set1u q*set1v q 4)^3+(5/(set1u q*set1v q 4))^3 =
    (set1u q/set1v q 4)^5+(set1v q 4/set1u q)^5-
      8*((set1u q/set1v q 4)^3+(set1v q 4/set1u q)^3)+
        4*(set1u q/set1v q 4+set1v q 4/set1u q)+
        4/(set1u q/set1v q 4+set1v q 4/set1u q)
  rw [set1v_four q hq0, show q^4 = (q^2)^2 by ring]
  exact degree_four_algebra (set1u q) (set1u (q^2)) (set1u ((q^2)^2))
    (eta_pos q hq0 hq1) (eta_pos ((q^2)^2) h40 h41) (hlt1.trans hlt2) h1 h2

end RNotes.PartI.Chapter17.Entry_17_2_3


