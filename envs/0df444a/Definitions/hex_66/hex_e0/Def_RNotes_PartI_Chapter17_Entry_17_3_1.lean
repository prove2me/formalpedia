-- Prove2me | Definitions.hex_66.hex_e0.Def_RNotes_PartI_Chapter17_Entry_17_3_1
-- name    : RNotes_PartI_Chapter17_Entry_17_3_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:41:59.813032+00:00
-- url     : https://prove2.me/theorems/66e072d1-2e87-5e93-8064-b1e15d2fbc60
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_1
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_1 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_b7.hex_34.Def_RNotes_PartI_Chapter05_EllipticAGM

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.1.
The statement is the proposition `RNotes.PartI.Chapter17.e17301` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_1

open RNotes RNotes.PartI.Chapter17

open scoped NNReal
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.EllipticAGM

private noncomputable def G (x : ℝ) : ℝ :=
  (NNReal.agm 1 (Real.toNNReal x) : ℝ)

private theorem G_pos (x : ℝ) (hx : 0 < x) : 0 < G x := by
  have hc : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal _ hx.le
  have hx' : 0 < (Real.toNNReal x : ℝ) := by rw [hc]; exact hx
  have hn : 0 < Real.toNNReal x := by exact_mod_cast hx'
  have hg : 0 < NNReal.agm 1 (Real.toNNReal x) :=
    NNReal.agm_pos (by norm_num) hn
  unfold G
  exact_mod_cast hg

private theorem K_bridge (x : ℝ) (hx : 0 ≤ x) :
    K x = completeEllipticK (Real.sqrt x) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt hx]

private theorem K_agm (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    K x = Real.pi / (2 * G (Real.sqrt (1-x))) := by
  have hk : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have h := ellipticK_eq_agm (Real.sqrt x) (Real.sqrt_nonneg _) hk
  rw [RNotes.PartI.Chapter05.ClassInvariantDefs.compl, Real.sq_sqrt hx0.le] at h
  exact (K_bridge x hx0.le).trans h

private theorem K_ratio (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    K (1-x) / K x = G (Real.sqrt (1-x)) / G (Real.sqrt x) := by
  have hc0 : 0 < 1-x := by linarith
  have hc1 : 1-x < 1 := by linarith
  have hg1 := G_pos (Real.sqrt (1-x)) (Real.sqrt_pos.2 hc0)
  have hg2 := G_pos (Real.sqrt x) (Real.sqrt_pos.2 hx0)
  rw [K_agm (1-x) hc0 hc1, K_agm x hx0 hx1,
    show 1-(1-x)=x by ring]
  field_simp [Real.pi_ne_zero,hg1.ne',hg2.ne'] <;> ring

private theorem ratio_injective (x y : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (h : K (1-x)/K x = K (1-y)/K y) : x = y := by
  have hkx0 := Real.sqrt_pos.2 hx0
  have hky0 := Real.sqrt_pos.2 hy0
  have hkx1 : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have hky1 : Real.sqrt y < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hy0.le hy1
  have h' :
      completeEllipticK (compl (Real.sqrt x)) / completeEllipticK (Real.sqrt x) =
      completeEllipticK (compl (Real.sqrt y)) / completeEllipticK (Real.sqrt y) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le,
      ← K_bridge (1-x) (by linarith), ← K_bridge x hx0.le,
      ← K_bridge (1-y) (by linarith), ← K_bridge y hy0.le]
    exact h
  have he := period_ratio_injective (Real.sqrt x) (Real.sqrt y)
    hkx0 hkx1 hky0 hky1 h'
  calc
    x = (Real.sqrt x)^2 := (Real.sq_sqrt hx0.le).symm
    _ = (Real.sqrt y)^2 := by rw [he]
    _ = y := Real.sq_sqrt hy0.le

/-- The normalized AGM step, proved using the pinned Mathlib AGM API. -/
private theorem G_step (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (h : y^2 = 4*x/(1+x)^2) :
    G x = ((1+x)/2)*G y := by
  let X := Real.toNNReal x
  let Y := Real.toNNReal y
  let M : ℝ≥0 := (1+X)/2
  have hX : (X : ℝ) = x := Real.coe_toNNReal _ hx.le
  have hY : (Y : ℝ) = y := Real.coe_toNNReal _ hy
  have hM : (M : ℝ) = (1+x)/2 := by
    simp only [M, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_two, hX]
  have hd : 1+x ≠ 0 := by positivity
  have hs : (((1+x)/2)*y)^2 = x := by
    rw [mul_pow,h]
    field_simp [hd] <;> ring
  have hroot : Real.sqrt x = ((1+x)/2)*y := by
    calc
      Real.sqrt x = Real.sqrt ((((1+x)/2)*y)^2) :=
        congrArg Real.sqrt hs.symm
      _ = _ := Real.sqrt_sq (by positivity)
  have he : NNReal.sqrt (1*X) = M*Y := by
    apply Subtype.ext
    change ((NNReal.sqrt (1*X) : ℝ≥0) : ℝ) = ((M*Y : ℝ≥0) : ℝ)
    simp only [Real.coe_sqrt, NNReal.coe_mul, NNReal.coe_one,
      one_mul, hX,hM,hY]
    exact hroot
  have hnn : NNReal.agm 1 X = M * NNReal.agm 1 Y := by
    calc
      NNReal.agm 1 X = NNReal.agm (NNReal.sqrt (1*X)) ((1+X)/2) :=
        NNReal.agm_eq_agm_gm_am
      _ = NNReal.agm (M*Y) (M*1) := by
        rw [he,mul_one]
      _ = M * NNReal.agm Y 1 := NNReal.agm_mul_distrib
      _ = M * NNReal.agm 1 Y := by
        rw [NNReal.agm_comm (x := Y) (y := 1)]
  have hreal := congrArg (fun z : ℝ≥0 => (z : ℝ)) hnn
  simp only [NNReal.coe_mul,hM] at hreal
  exact hreal

private theorem ratio_of_degree_two (a b : ℝ)
    (h : nome b = nome a ^ 2) :
    K (1-b)/K b = 2*(K (1-a)/K a) := by
  unfold nome at h
  rw [← Real.exp_nat_mul] at h
  have he := Real.exp_injective h
  apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
  calc
    (-Real.pi)*(K (1-b)/K b) =
        (2:ℝ)*((-Real.pi)*(K (1-a)/K a)) := by
      simpa only [Nat.cast_ofNat, mul_div_assoc] using he
    _ = (-Real.pi)*(2*(K (1-a)/K a)) := by ring

/-- Entry 17.3.1: `e17301` holds for all parameters. -/
theorem entry_17_3_1 (a b : ℝ) : RNotes.PartI.Chapter17.e17301 a b := by
  unfold RNotes.PartI.Chapter17.e17301
  intro hdeg
  rcases (show 0<a ∧ a<1 ∧ 0<b ∧ b<1 ∧ nome b=nome a^2 from hdeg) with
    ⟨ha0,ha1,hb0,hb1,hnome⟩
  let t : ℝ := Real.sqrt (1-a)
  let k : ℝ := (1-t)/(1+t)
  let d : ℝ := k^2
  let s : ℝ := Real.sqrt a
  let c : ℝ := Real.sqrt (1-d)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht1 : t < 1 := by
    change Real.sqrt (1-a) < 1
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (show 0 ≤ 1-a by linarith) (show 1-a < 1 by linarith)
  have ht_sq : t^2 = 1-a := Real.sq_sqrt (by linarith)
  have htden : 1+t ≠ 0 := by positivity
  have hk0 : 0 < k := by
    dsimp only [k]
    exact div_pos (by linarith) (by positivity)
  have hk1 : k < 1 := by
    dsimp only [k]
    apply (div_lt_iff₀ (show 0 < 1+t by positivity)).2
    linarith
  have hd0 : 0 < d := pow_pos hk0 _
  have hd1 : d < 1 := pow_lt_one₀ hk0.le hk1 (by decide)
  have hs0 : 0 < s := Real.sqrt_pos.2 ha0
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hs_sq : s^2 = a := Real.sq_sqrt ha0.le
  have hc_sq : c^2 = 1-d := Real.sq_sqrt (by linarith)
  have hkp : 1+k = 2/(1+t) := by
    dsimp only [k]
    field_simp [htden] <;> ring
  have hc_rel : c^2 = 4*t/(1+t)^2 := by
    rw [hc_sq]
    dsimp only [d,k]
    field_simp [htden] <;> ring
  have hs_rel : s^2 = 4*k/(1+k)^2 := by
    calc
      s^2 = 1-t^2 := by linarith only [hs_sq,ht_sq]
      _ = _ := by
        rw [hkp]
        dsimp only [k]
        field_simp [htden] <;> ring
  have htG := G_step t c ht0 hc0.le hc_rel
  have hkG := G_step k s hk0 hs0.le hs_rel
  have hm : ((1+t)/2)*((1+k)/2) = 1/2 := by
    rw [hkp]
    field_simp [htden] <;> ring
  have hcross : G c * G s = 2*G t*G k := by
    rw [htG,hkG]
    calc
      G c * G s = 2 * (1/2) * G c * G s := by ring
      _ = 2 * (((1+t)/2)*((1+k)/2)) * G c * G s := by rw [hm]
      _ = _ := by ring
  have hrat : G c / G k = 2*(G t / G s) := by
    field_simp [(G_pos k hk0).ne', (G_pos s hs0).ne'] <;>
      linear_combination hcross
  have hdp : K (1-d)/K d = 2*(K (1-a)/K a) := by
    rw [K_ratio d hd0 hd1,K_ratio a ha0 ha1]
    change G c / G (Real.sqrt (k^2)) = 2*(G t/G s)
    rw [Real.sqrt_sq hk0.le]
    exact hrat
  have hbp := ratio_of_degree_two a b hnome
  have hbd : b = d :=
    ratio_injective b d hb0 hb1 hd0 hd1 (hbp.trans hdp.symm)
  rw [hbd, Real.sqrt_mul hd0.le]
  change (1-t)*(1-Real.sqrt (k^2)) = 2*(Real.sqrt (k^2)*t)
  rw [Real.sqrt_sq hk0.le]
  dsimp only [k]
  field_simp [htden] <;> ring

end RNotes.PartI.Chapter17.Entry_17_3_1


