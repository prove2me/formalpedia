-- Prove2me | Definitions.hex_6c.hex_bf.Def_RNotes_PartI_Chapter17_Entry_17_3_4
-- name    : RNotes_PartI_Chapter17_Entry_17_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:43:07.996329+00:00
-- url     : https://prove2.me/theorems/6cbf89f0-7f97-5c86-9a5c-4ddf5fc83366
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_3_4
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_3_4 of the rnote repository at 163a232e.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_66.hex_e0.Def_RNotes_PartI_Chapter17_Entry_17_3_1
import Definitions.hex_b7.hex_34.Def_RNotes_PartI_Chapter05_EllipticAGM

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 17.3.4

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.3.4.
The statement is the proposition `RNotes.PartI.Chapter17.e17304` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_3_4

open RNotes RNotes.PartI.Chapter17

open scoped NNReal
open RNotes.PartI.Chapter05.ClassInvariantDefs (completeEllipticK)
open RNotes.PartI.Chapter05.EllipticAGM (ellipticK_eq_agm)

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

/-- Entry 17.3.4: `e17304` holds for all parameters. -/
theorem entry_17_3_4 (a b m : ℝ) : RNotes.PartI.Chapter17.e17304 a b m := by
  unfold RNotes.PartI.Chapter17.e17304
  intro h
  rcases h with ⟨hdeg, hmult⟩
  rcases (show 0<a ∧ a<1 ∧ 0<b ∧ b<1 ∧
    nome b=nome a^2 from hdeg) with ⟨ha0, ha1, hb0, hb1, _⟩
  change m = K a / K b at hmult
  let t : ℝ := Real.sqrt (1-a)
  let k : ℝ := Real.sqrt b
  let c : ℝ := Real.sqrt (1-b)
  have ht0 : 0 < t := Real.sqrt_pos.2 (sub_pos.mpr ha1)
  have hc0 : 0 < c := Real.sqrt_pos.2 (sub_pos.mpr hb1)
  have ht_sq : t^2 = 1-a := Real.sq_sqrt (sub_nonneg.mpr ha1.le)
  have hk_sq : k^2 = b := Real.sq_sqrt hb0.le
  have hc_sq : c^2 = 1-b := Real.sq_sqrt (sub_nonneg.mpr hb1.le)
  have htden : 1+t ≠ 0 := by positivity

  have htwo := RNotes.PartI.Chapter17.Entry_17_3_1.entry_17_3_1 a b
  unfold RNotes.PartI.Chapter17.e17301 at htwo
  have he := htwo hdeg
  rw [Real.sqrt_mul hb0.le] at he
  change (1-t)*(1-k) = 2*(k*t) at he
  have hkrel : (1+t)*k = 1-t := by
    linear_combination -he
  have hk_eq : k = (1-t)/(1+t) := by
    apply (eq_div_iff htden).2
    linear_combination hkrel

  have hc_rel : c^2 = 4*t/(1+t)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 htden)).2
    calc
      c^2*(1+t)^2 = (1-k^2)*(1+t)^2 := by rw [hc_sq, hk_sq]
      _ = (1+t)^2-((1+t)*k)^2 := by ring
      _ = 4*t := by rw [hkrel]; ring
  have htG := G_step t c ht0 hc0.le hc_rel
  have hcG0 : G c ≠ 0 := (G_pos c hc0).ne'
  have hKa : K a = Real.pi / (2 * G t) := K_agm a ha0 ha1
  have hKb : K b = Real.pi / (2 * G c) := K_agm b hb0 hb1

  have hm : m = 2/(1+t) := by
    calc
      m = K a / K b := hmult
      _ = (Real.pi / (2 * G t)) / (Real.pi / (2 * G c)) := by
        rw [hKa, hKb]
      _ = 2/(1+t) := by
        rw [htG]
        field_simp [htden, hcG0, Real.pi_ne_zero] <;> ring

  have hden2 : 1+t^2 ≠ 0 := by positivity
  have haeq : 2-a = 1+t^2 := by linarith only [ht_sq]
  change (1/2 : ℝ)*m^2 = (1+k)/(1+t) ∧
    (1/2 : ℝ)*m^2 = (1+b)/(2-a)
  constructor
  · rw [hm, hk_eq]
    field_simp [htden] <;> ring
  · rw [hm, ← hk_sq, haeq, hk_eq]
    field_simp [htden, hden2] <;> ring

end RNotes.PartI.Chapter17.Entry_17_3_4


