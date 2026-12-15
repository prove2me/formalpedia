-- Prove2me | Definitions.hex_46.hex_e4.Def_NCTBatch110
-- name    : NCTBatch110
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:28:12.475324+00:00
-- url     : https://prove2.me/theorems/46e4bd9d-b258-5159-bb9a-b1ecf412461a
-- title:
--   Implementation and cost of the repeated decider
-- statement:
--   The program checks the coordinates of a repeated answer and accepts when all checks pass. The loop bounds give the time needed to evaluate it as a function of the repetition count.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Repeat/DeciderCost.lean
--   Companion modules in the same revision include MIPRE.Foundations.Repeat.DecMain, MIPRE.Foundations.Repeat.RepDecider.

import Definitions.hex_10.hex_86.Def_NCTBatch093
import Definitions.hex_06.hex_4e.Def_NCTSof17
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_b5.hex_c5.Def_NCTBatch081
import Definitions.hex_5d.hex_b1.Def_NCTBatch104

/- MIPRE.Foundations.Repeat.DecMain -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The program of the repeated decider

The decider of `ComputeParrepVerifier` (`thm:parallel-repetition`;
`planning/repetition-verifier.md`, R3(c)) as a program of the ambient model, before the s-m-n
construction. On `((S̄, D̄, λ, τ, β), (n, x, y, a, b))` it

1. sanitizes `x, y, a, b` into bit strings (`bitsProg`: every element read as a bit), so that
   the rest of the program is total on every datum;
2. computes, in unary, `s = s(n)` from `S̄`, `m = τ(|λ| + |n|)`, the repetition count
   `k = 2^m`, the question length `k s`, and the parse length `B = 2^{β(|λ| + |n|)}`;
3. checks `|x| = |y| = k s` and that `a`, `b` are the serializations of the data they parse to
   (`Data.parse`, `Data.toBitsPost`), the four verdicts combined by `andExpr`;
4. runs the coordinate loop `coordBody` on the state `(k, x, y, parse a, parse b, (D̄, n, s, B))`.

`prepProg` is steps 1–3, returning the state of the loop or `nil`; its run lemma
`prepProg_runs` is a straight line of deterministic steps, generated mechanically.
-/

namespace MIPRE.Cost

open Data

namespace Prog

/-! ## Sanitizing a list into a bit string -/

/-- Body of the sanitizer: on `cons rem acc`, move the head of `rem`, read as a bit, onto `acc`. -/
def bitsBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.elim 0
        (.cons (.cons .nil .nil) (.cons (.var 1) (.cons .nil (.var 3))))
        (.cons (.cons .nil .nil) (.cons (.var 3) (.cons (.cons .nil .nil) (.var 5))))))

theorem bitsBody_wellScoped : bitsBody.WellScoped 1 := by simp [bitsBody, WellScoped]

/-- The sanitizer: the bits of a list, `encode (bitsOf l)`. -/
def bitsProg : Prog := .let_ (.cons (.var 0) .nil) (.let_ (.loop bitsBody) (callVar 0 revProg))

theorem bitsProg_wellScoped : bitsProg.WellScoped 1 := by
  simp [bitsProg, WellScoped, bitsBody, callVar, revProg, revOntoProg, revOntoBody]

theorem bitsBody_stop (acc : List Data) :
    ∃ t ≤ (list acc).size + 6, Eval [Data.cons (list []) (list acc)] bitsBody (.cons .nil (list acc)) t :=
  ⟨_, by omega, Eval.elim_cons (i := 0) (n := .nil) (a := list []) (b := list acc) (by simp)
    (Eval.elim_nil (i := 0) (by simp) (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := list acc) (by simp))))⟩

theorem bitsBody_step (h : Data) (l acc : List Data) :
    ∃ t ≤ (list l).size + (list acc).size + h.size + 12,
      Eval [Data.cons (list (h :: l)) (list acc)] bitsBody
        (.cons (.cons .nil .nil) (.cons (list l) (list (ofBool (bitOf h) :: acc)))) t := by
  rcases h with _ | ⟨h₀, h₁⟩
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (n := .nil) (a := list (.nil :: l)) (b := list acc) (by simp)
      (Eval.elim_cons (i := 0) (a := .nil) (b := list l) (by simp)
        (Eval.elim_nil (i := 0) (by simp)
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 1) (v := list l) (by simp))
              (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 3) (v := list acc) (by simp)))))))⟩
    simp only [size_cons, size_nil]; omega
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (n := .nil) (a := list (.cons h₀ h₁ :: l)) (b := list acc)
      (by simp)
      (Eval.elim_cons (i := 0) (a := .cons h₀ h₁) (b := list l) (by simp)
        (Eval.elim_cons (i := 0) (a := h₀) (b := h₁) (by simp)
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 3) (v := list l) (by simp))
              (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
                (Eval.var_of_get (i := 5) (v := list acc) (by simp)))))))⟩
    have := size_pos h₀
    have := size_pos h₁
    simp only [size_cons, size_nil, bitOf, ofBool]; omega

theorem bitsLoop_runs (l acc : List Data) (env : Env) (S : ℕ)
    (hS : (list l).size + (list acc).size + 2 * l.length ≤ S) :
    ∃ t ≤ (l.length + 1) * (S + 14),
      Eval (Data.cons (list l) (list acc) :: env) (.loop bitsBody)
        (list ((l.map fun h => ofBool (bitOf h)).reverse ++ acc)) t := by
  induction l generalizing acc with
  | nil =>
    obtain ⟨t, ht, h⟩ := bitsBody_stop acc
    refine ⟨t + 1, by simp at hS ⊢; omega, ?_⟩
    simpa using Eval.loop_stop (Eval.append_of_wellScoped h bitsBody_wellScoped env)
  | cons h l ih =>
    obtain ⟨t₁, ht₁, h₁⟩ := bitsBody_step h l acc
    have hb : (ofBool (bitOf h)).size ≤ 3 := size_ofBool _
    have hh := size_pos h
    obtain ⟨t₂, ht₂, h₂⟩ := ih (ofBool (bitOf h) :: acc) (by
      simp only [size_list_cons, List.length_cons] at hS ⊢
      omega)
    have hres : (l.map fun h => ofBool (bitOf h)).reverse ++ ofBool (bitOf h) :: acc =
        ((h :: l).map fun h => ofBool (bitOf h)).reverse ++ acc := by
      simp
    rw [hres] at h₂
    refine ⟨t₁ + t₂ + 1, ?_, Eval.loop_step (Eval.append_of_wellScoped h₁ bitsBody_wellScoped env) h₂⟩
    simp only [size_list_cons, List.length_cons] at hS ht₂ ⊢
    have : (l.length + 1 + 1) * (S + 14) = (l.length + 1) * (S + 14) + (S + 14) := by ring
    omega

/-- The sanitizer computes `encode (bitsOf l)` on `list l`. -/
theorem bitsProg_runs (l : List Data) :
    ∃ t ≤ (l.length + 2) * ((list l).size + 2 * l.length + 15) + (l.length + 2) * (4 * l.length + 20),
      bitsProg.Runs (list l) (encode (bitsOf l)) t := by
  obtain ⟨t₁, ht₁, h₁⟩ := bitsLoop_runs l [] [list l] ((list l).size + 1 + 2 * l.length) (by simp)
  set rev := (l.map fun h => ofBool (bitOf h)).reverse ++ [] with hrev
  obtain ⟨t₂, ht₂, h₂⟩ := revProg_runs rev
  have hrev' : rev.reverse = l.map fun h => ofBool (bitOf h) := by simp [hrev]
  rw [hrev'] at h₂
  have hlen : rev.length = l.length := by simp [hrev]
  have hsz : (list rev).size ≤ 4 * l.length + 1 := by
    rw [hrev, List.append_nil, size_list_reverse, ← ofList_eq_list]
    exact size_ofList_le (fun h => by cases bitOf h <;> simp [ofBool]) l
  have run : bitsProg.Runs (list l) (encode (bitsOf l)) _ :=
    Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := list l) (by simp)) (Eval.nil _))
      (Eval.let_ (by simpa using h₁)
        (by
          have := callVar_eval revProg_wellScoped (env := [list rev, .cons (list l) (list []), list l])
            (i := 0) (v := list rev) (by simp) h₂
          simpa [bitsOf, encode_bitStr_eq_list, List.map_map, Function.comp_def] using this))
  refine ⟨_, ?_, run⟩
  rw [hlen] at ht₂
  have h₂' : (l.length + 1 + 1) * ((list rev).size + 1 + 12) ≤ (l.length + 2) * (4 * l.length + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₁' : (l.length + 1) * ((list l).size + 1 + 2 * l.length + 14) ≤
      (l.length + 2) * ((list l).size + 2 * l.length + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e : (l.length + 2) * (4 * l.length + 20) =
      (l.length + 2) * (4 * l.length + 15) + 5 * l.length + 10 := by ring
  have e2 : (l.length + 2) * ((list l).size + 2 * l.length + 15) =
      (l.length + 1) * ((list l).size + 1 + 2 * l.length + 14) + ((list l).size + 2 * l.length + 15) := by
    ring
  omega

/-! ## Conjunction of four verdicts -/

/-- `ok₁ ∧ ok₂ ∧ ok₃ ∧ ok₄` on encoded booleans at the given indices (each test extends the
environment by two entries). -/
def andExpr (i₁ i₂ i₃ i₄ : ℕ) : Prog :=
  .elim i₁ .nil (.elim (i₂ + 2) .nil (.elim (i₃ + 4) .nil (.elim (i₄ + 6) .nil (.cons .nil .nil))))

theorem andExpr_runs {env : Env} {i₁ i₂ i₃ i₄ : ℕ} {c₁ c₂ c₃ c₄ : Bool}
    (h₁ : env.get i₁ = ofBool c₁) (h₂ : env.get i₂ = ofBool c₂) (h₃ : env.get i₃ = ofBool c₃)
    (h₄ : env.get i₄ = ofBool c₄) :
    ∃ t ≤ 8, Eval env (andExpr i₁ i₂ i₃ i₄) (ofBool (c₁ && c₂ && c₃ && c₄)) t := by
  unfold andExpr
  cases c₁
  · exact ⟨2, by omega, Eval.elim_nil (i := i₁) (by simpa [ofBool] using h₁) (Eval.nil _)⟩
  cases c₂
  · exact ⟨3, by omega, Eval.elim_cons (i := i₁) (a := .nil) (b := .nil) (by simpa [ofBool] using h₁)
      (Eval.elim_nil (i := i₂ + 2) (by simpa [ofBool] using h₂) (Eval.nil _))⟩
  cases c₃
  · exact ⟨4, by omega, Eval.elim_cons (i := i₁) (a := .nil) (b := .nil) (by simpa [ofBool] using h₁)
      (Eval.elim_cons (i := i₂ + 2) (a := .nil) (b := .nil) (by simpa [ofBool] using h₂)
        (Eval.elim_nil (i := i₃ + 4) (by simpa [ofBool] using h₃) (Eval.nil _)))⟩
  cases c₄
  · exact ⟨5, by omega, Eval.elim_cons (i := i₁) (a := .nil) (b := .nil) (by simpa [ofBool] using h₁)
      (Eval.elim_cons (i := i₂ + 2) (a := .nil) (b := .nil) (by simpa [ofBool] using h₂)
        (Eval.elim_cons (i := i₃ + 4) (a := .nil) (b := .nil) (by simpa [ofBool] using h₃)
          (Eval.elim_nil (i := i₄ + 6) (by simpa [ofBool] using h₄) (Eval.nil _))))⟩
  · exact ⟨7, by omega, Eval.elim_cons (i := i₁) (a := .nil) (b := .nil) (by simpa [ofBool] using h₁)
      (Eval.elim_cons (i := i₂ + 2) (a := .nil) (b := .nil) (by simpa [ofBool] using h₂)
        (Eval.elim_cons (i := i₃ + 4) (a := .nil) (b := .nil) (by simpa [ofBool] using h₃)
          (Eval.elim_cons (i := i₄ + 6) (a := .nil) (b := .nil) (by simpa [ofBool] using h₄)
            (Eval.cons (Eval.nil _) (Eval.nil _)))))⟩

theorem powLoop_wellScoped : (Prog.loop powBody).WellScoped 1 := ⟨Nat.zero_lt_one, powBody_wellScoped⟩
theorem dblLoop_wellScoped : (Prog.loop dblBody).WellScoped 1 := ⟨Nat.zero_lt_one, dblBody_wellScoped⟩

/-! ## The straight-line prefix of the decider (generated) -/

/-- The input of `prepProg`: `(S̄, D̄, λ, τ, β, n, x, y, a, b)`. -/
def decInput (sP dP lamD tauD betaD nD xD yD aD bD : Data) : Data :=
  (Data.cons sP (Data.cons dP (Data.cons lamD (Data.cons tauD (Data.cons betaD (Data.cons nD (Data.cons xD (Data.cons yD (Data.cons aD bD)))))))))

/-- Steps 1–3 of the repeated decider, returning the state of the coordinate loop or `nil`. -/
def prepProg (univ : Prog) : Prog :=
  .elim 0 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil (.elim 1 .nil (.let_ (.cons (.var 16) (.cons (.var 6) (.const (encode CL.Sampler.Query.dimension)))) (.let_ (callVar 0 univ) (.let_ (callVar 0 toUnaryProg) (.let_ (callVar 13 toUnaryProg) (.let_ (.cons (.var 0) (.cons (.var 16) (.cons (.var 10) .nil))) (.let_ (callVar 0 (.loop powBody)) (.let_ (.cons (.var 0) (.var 3)) (.let_ (callVar 0 (.loop dblBody)) (.let_ (.const (ofNat 1)) (.let_ (.cons (.var 3) (.var 0)) (.let_ (callVar 0 (.loop dblBody)) (.let_ (callVar 19 toUnaryProg) (.let_ (.cons (.var 0) (.cons (.var 24) (.cons (.var 18) .nil))) (.let_ (callVar 0 (.loop powBody)) (.let_ (.cons (.var 0) (.var 5)) (.let_ (callVar 0 (.loop dblBody)) (.let_ (callVar 20 bitsProg) (.let_ (callVar 19 bitsProg) (.let_ (callVar 18 bitsProg) (.let_ (callVar 20 bitsProg) (.let_ (callVar 3 lenProg) (.let_ (.cons (.var 0) (.var 13)) (.let_ (callVar 0 eqBitsProg) (.let_ (callVar 5 lenProg) (.let_ (.cons (.var 0) (.var 16)) (.let_ (callVar 0 eqBitsProg) (.let_ (callVar 7 parseProg) (.let_ (callVar 0 serProg) (.let_ (.cons (.var 0) (.var 9)) (.let_ (callVar 0 eqBitsProg) (.let_ (callVar 10 parseProg) (.let_ (callVar 0 serProg) (.let_ (.cons (.var 0) (.var 12)) (.let_ (callVar 0 eqBitsProg) ((.let_ (andExpr 11 8 4 0) (.let_ (.cons (.var 49) (.cons (.var 41) (.cons (.var 32) (.var 19)))) (.elim 1 .nil (.cons (.var 27) (.cons (.var 21) (.cons (.var 20) (.cons (.var 11) (.cons (.var 7) (.var 2))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The environment of `prepProg` after its straight-line prefix, in terms of the parameters. -/
def prepEnv (univ : Prog) (sP dP : Data) (lam tau beta n s : ℕ) (xD yD aD bD : Data) : Env :=
  [(ofBool ((parse (bitsOf (toList bD))).toBitsPost == (bitsOf (toList bD)))), (Data.cons (encode (parse (bitsOf (toList bD))).toBitsPost) (encode (bitsOf (toList bD)))), (encode (parse (bitsOf (toList bD))).toBitsPost), (parse (bitsOf (toList bD))), (ofBool ((parse (bitsOf (toList aD))).toBitsPost == (bitsOf (toList aD)))), (Data.cons (encode (parse (bitsOf (toList aD))).toBitsPost) (encode (bitsOf (toList aD)))), (encode (parse (bitsOf (toList aD))).toBitsPost), (parse (bitsOf (toList aD))), (ofBool (decide ((bitsOf (toList yD)).length = (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)))), (Data.cons (ofNat (bitsOf (toList yD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s))), (ofNat (bitsOf (toList yD)).length), (ofBool (decide ((bitsOf (toList xD)).length = (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)))), (Data.cons (ofNat (bitsOf (toList xD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s))), (ofNat (bitsOf (toList xD)).length), (encode (bitsOf (toList bD))), (encode (bitsOf (toList aD))), (encode (bitsOf (toList yD))), (encode (bitsOf (toList xD))), (ofNat (2 ^ (beta * (Nat.size lam + Nat.size n)))), (Data.cons (ofNat (beta * (Nat.size lam + Nat.size n))) (ofNat 1)), (ofNat (beta * (Nat.size lam + Nat.size n))), (Data.cons (ofNat beta) (Data.cons (encode lam) (Data.cons (encode n) Data.nil))), (ofNat beta), (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)))), (Data.cons (ofNat (tau * (Nat.size lam + Nat.size n))) (ofNat 1)), (ofNat 1), (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)), (Data.cons (ofNat (tau * (Nat.size lam + Nat.size n))) (ofNat s)), (ofNat (tau * (Nat.size lam + Nat.size n))), (Data.cons (ofNat tau) (Data.cons (encode lam) (Data.cons (encode n) Data.nil))), (ofNat tau), (ofNat s), (encode s), (Data.cons sP (Data.cons (encode n) (encode CL.Sampler.Query.dimension))), aD, bD, yD, (Data.cons aD bD), xD, (Data.cons yD (Data.cons aD bD)), (encode n), (Data.cons xD (Data.cons yD (Data.cons aD bD))), (encode beta), (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD)))), (encode tau), (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD))))), (encode lam), (Data.cons (encode tau) (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD)))))), dP, (Data.cons (encode lam) (Data.cons (encode tau) (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD))))))), sP, (Data.cons dP (Data.cons (encode lam) (Data.cons (encode tau) (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD)))))))), decInput sP dP (encode lam) (encode tau) (encode beta) (encode n) xD yD aD bD]

-- indices: ex 11, ey 8, ea 4, eb 0, ok 1; final: uk 27, xq 21, yq 20, pa 11, pb 7, ctx 2

/-- The cost of the sanitizer on a list of length `L` and size `sz`. -/
def bitsCost (L sz : ℕ) : ℕ := (L + 2) * (sz + 2 * L + 15) + (L + 2) * (4 * L + 20)

/-- The cost of `lenProg` on a list of length `L` and size `sz`. -/
def lenCost (L sz : ℕ) : ℕ := (L + 1 + 1) * (sz + 1 + 2 * L + 13)

/-- The cost of `eqBitsProg` on `l₁`, `l₂`. -/
def eqCost (l₁ l₂ : Data) : ℕ := (l₁.spine + 1) * (l₁.size + l₂.size + 21)

/-- The cost of `parseProg` on `x`. -/
def parseCost (x : BitStr) : ℕ := (x.length + 2) * ((encode x : Data).size + 2 * x.length + 25)

/-- The cost of `serProg` on `d`. -/
def serCost (d : Data) : ℕ := (3 * d.size + 2) * (16 * d.size + 42) + (d.size + 2) * (5 * d.size + 30)

/-- The cost of the straight-line prefix of `prepProg`. -/
def prepPreCost (sP dP : Data) (lam tau beta n s : ℕ) (xD yD aD bD : Data) (td : ℕ) : ℕ :=
  6 * (td + toUnaryCost s + toUnaryCost tau + toUnaryCost beta +
    powCost tau (Nat.size lam + Nat.size n) ((encode lam : Data).size + (encode n : Data).size + 1) +
    powCost beta (Nat.size lam + Nat.size n) ((encode lam : Data).size + (encode n : Data).size + 1) +
    dblCost (tau * (Nat.size lam + Nat.size n)) s + dblCost (tau * (Nat.size lam + Nat.size n)) 1 + dblCost (beta * (Nat.size lam + Nat.size n)) 1 +
    bitsCost (toList xD).length xD.size + bitsCost (toList yD).length yD.size +
    bitsCost (toList aD).length aD.size + bitsCost (toList bD).length bD.size +
    lenCost (bitsOf (toList xD)).length (encode (bitsOf (toList xD)) : Data).size + lenCost (bitsOf (toList yD)).length (encode (bitsOf (toList yD)) : Data).size +
    eqCost (ofNat (bitsOf (toList xD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) + eqCost (ofNat (bitsOf (toList yD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) +
    parseCost (bitsOf (toList aD)) + serCost (parse (bitsOf (toList aD))) +
    eqCost (encode (parse (bitsOf (toList aD))).toBitsPost) (encode (bitsOf (toList aD))) +
    parseCost (bitsOf (toList bD)) + serCost (parse (bitsOf (toList bD))) +
    eqCost (encode (parse (bitsOf (toList bD))).toBitsPost) (encode (bitsOf (toList bD)))) +
  8 * (sP.size + dP.size + (encode lam : Data).size + (encode tau : Data).size +
    (encode beta : Data).size + (encode n : Data).size + xD.size + yD.size + aD.size + bD.size) + 500

theorem prepProg_prefix {univ : Prog} (hU : univ.WellScoped 1) (sP dP : Data)
    (lam tau beta n s : ℕ) (xD yD aD bD : Data) {td : ℕ}
    (hdim : Eval [Data.cons sP (.cons (encode n) (encode CL.Sampler.Query.dimension))] univ (encode s) td)
    {r : Data} {t : ℕ}
    (hc : Eval (prepEnv univ sP dP lam tau beta n s xD yD aD bD) (.let_ (andExpr 11 8 4 0) (.let_ (.cons (.var 49) (.cons (.var 41) (.cons (.var 32) (.var 19)))) (.elim 1 .nil (.cons (.var 27) (.cons (.var 21) (.cons (.var 20) (.cons (.var 11) (.cons (.var 7) (.var 2))))))))) r t) :
    ∃ t' ≤ t + prepPreCost sP dP lam tau beta n s xD yD aD bD td,
      Eval [decInput sP dP (encode lam) (encode tau) (encode beta) (encode n) xD yD aD bD] (prepProg univ) r t' := by
  obtain ⟨t_us, ht_us, h_us⟩ := toUnaryProg_runs s
  obtain ⟨t_ut, ht_ut, h_ut⟩ := toUnaryProg_runs tau
  obtain ⟨t_ub, ht_ub, h_ub⟩ := toUnaryProg_runs beta
  obtain ⟨t_mt, ht_mt, h_mt⟩ := powLoop_runs tau (lam.bits.map ofBool) (n.bits.map ofBool) [] []
  obtain ⟨t_mb, ht_mb, h_mb⟩ := powLoop_runs beta (lam.bits.map ofBool) (n.bits.map ofBool) [] []
  simp only [List.append_nil, ← ofNat_eq_list_replicate, List.length_map, Nat.size_eq_bits_len,
    powState, list_nil, ← encode_nat_eq_list, size_nil] at h_mt h_mb ht_mt ht_mb
  obtain ⟨t_uks, ht_uks, h_uks⟩ := dblLoop_runs (tau * (Nat.size lam + Nat.size n)) s []
  obtain ⟨t_uk, ht_uk, h_uk⟩ := dblLoop_runs (tau * (Nat.size lam + Nat.size n)) 1 []
  rw [mul_one] at h_uk
  obtain ⟨t_uB, ht_uB, h_uB⟩ := dblLoop_runs (beta * (Nat.size lam + Nat.size n)) 1 []
  rw [mul_one] at h_uB
  obtain ⟨t_x, ht_x, h_x⟩ := bitsProg_runs (toList xD)
  obtain ⟨t_y, ht_y, h_y⟩ := bitsProg_runs (toList yD)
  obtain ⟨t_a, ht_a, h_a⟩ := bitsProg_runs (toList aD)
  obtain ⟨t_b, ht_b, h_b⟩ := bitsProg_runs (toList bD)
  rw [list_toList] at h_x h_y h_a h_b ht_x ht_y ht_a ht_b
  obtain ⟨t_lx, ht_lx, h_lx⟩ := lenProg_runs ((bitsOf (toList xD)).map ofBool)
  obtain ⟨t_ly, ht_ly, h_ly⟩ := lenProg_runs ((bitsOf (toList yD)).map ofBool)
  rw [← encode_bitStr_eq_list, List.length_map] at h_lx h_ly ht_lx ht_ly
  obtain ⟨t_ex, ht_ex, h_ex⟩ := eqBitsProg_runs (ofNat (bitsOf (toList xD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) [] _ le_rfl
  obtain ⟨t_ey, ht_ey, h_ey⟩ := eqBitsProg_runs (ofNat (bitsOf (toList yD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) [] _ le_rfl
  rw [eqBits_ofNat] at h_ex h_ey
  simp only [encode_bool] at h_ex h_ey
  obtain ⟨t_pa, ht_pa, h_pa⟩ := parseProg_runs (bitsOf (toList aD))
  obtain ⟨t_sa, ht_sa, h_sa⟩ := serProg_runs (parse (bitsOf (toList aD)))
  obtain ⟨t_ea, ht_ea, h_ea⟩ := eqBitsProg_runs (encode (parse (bitsOf (toList aD))).toBitsPost) (encode (bitsOf (toList aD))) [] _ le_rfl
  obtain ⟨t_pb, ht_pb, h_pb⟩ := parseProg_runs (bitsOf (toList bD))
  obtain ⟨t_sb, ht_sb, h_sb⟩ := serProg_runs (parse (bitsOf (toList bD)))
  obtain ⟨t_eb, ht_eb, h_eb⟩ := eqBitsProg_runs (encode (parse (bitsOf (toList bD))).toBitsPost) (encode (bitsOf (toList bD))) [] _ le_rfl
  rw [eqBits_encode] at h_ea h_eb
  simp only [encode_bool] at h_ea h_eb
  have run : Eval [decInput sP dP (encode lam) (encode tau) (encode beta) (encode n) xD yD aD bD] (prepProg univ) r _ :=
    Eval.elim_cons (i := 0) (n := .nil) (a := sP) (b := (Data.cons dP (Data.cons (encode lam) (Data.cons (encode tau) (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD))))))))) (by simp [decInput]) (Eval.elim_cons (i := 1) (n := .nil) (a := dP) (b := (Data.cons (encode lam) (Data.cons (encode tau) (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD)))))))) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := (encode lam)) (b := (Data.cons (encode tau) (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD))))))) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := (encode tau)) (b := (Data.cons (encode beta) (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD)))))) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := (encode beta)) (b := (Data.cons (encode n) (Data.cons xD (Data.cons yD (Data.cons aD bD))))) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := (encode n)) (b := (Data.cons xD (Data.cons yD (Data.cons aD bD)))) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := xD) (b := (Data.cons yD (Data.cons aD bD))) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := yD) (b := (Data.cons aD bD)) (by simp) (Eval.elim_cons (i := 1) (n := .nil) (a := aD) (b := bD) (by simp) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 16) (v := sP) (by simp)) (Eval.cons (Eval.var_of_get (i := 6) (v := (encode n)) (by simp)) (Eval.const _ _))) (Eval.let_ (callVar_eval hU (i := 0) (v := (Data.cons sP (Data.cons (encode n) (encode CL.Sampler.Query.dimension)))) (by simp) hdim) (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 0) (v := (encode s)) (by simp) h_us) (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 13) (v := (encode tau)) (by simp) h_ut) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (ofNat tau)) (by simp)) (Eval.cons (Eval.var_of_get (i := 16) (v := (encode lam)) (by simp)) (Eval.cons (Eval.var_of_get (i := 10) (v := (encode n)) (by simp)) (Eval.nil _)))) (Eval.let_ (callVar_eval powLoop_wellScoped (i := 0) (v := (Data.cons (ofNat tau) (Data.cons (encode lam) (Data.cons (encode n) Data.nil)))) (by simp) h_mt) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (ofNat (tau * (Nat.size lam + Nat.size n)))) (by simp)) (Eval.var_of_get (i := 3) (v := (ofNat s)) (by simp))) (Eval.let_ (callVar_eval dblLoop_wellScoped (i := 0) (v := (Data.cons (ofNat (tau * (Nat.size lam + Nat.size n))) (ofNat s))) (by simp) h_uks) (Eval.let_ (Eval.const _ _) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 3) (v := (ofNat (tau * (Nat.size lam + Nat.size n)))) (by simp)) (Eval.var_of_get (i := 0) (v := (ofNat 1)) (by simp))) (Eval.let_ (callVar_eval dblLoop_wellScoped (i := 0) (v := (Data.cons (ofNat (tau * (Nat.size lam + Nat.size n))) (ofNat 1))) (by simp) h_uk) (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 19) (v := (encode beta)) (by simp) h_ub) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (ofNat beta)) (by simp)) (Eval.cons (Eval.var_of_get (i := 24) (v := (encode lam)) (by simp)) (Eval.cons (Eval.var_of_get (i := 18) (v := (encode n)) (by simp)) (Eval.nil _)))) (Eval.let_ (callVar_eval powLoop_wellScoped (i := 0) (v := (Data.cons (ofNat beta) (Data.cons (encode lam) (Data.cons (encode n) Data.nil)))) (by simp) h_mb) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (ofNat (beta * (Nat.size lam + Nat.size n)))) (by simp)) (Eval.var_of_get (i := 5) (v := (ofNat 1)) (by simp))) (Eval.let_ (callVar_eval dblLoop_wellScoped (i := 0) (v := (Data.cons (ofNat (beta * (Nat.size lam + Nat.size n))) (ofNat 1))) (by simp) h_uB) (Eval.let_ (callVar_eval bitsProg_wellScoped (i := 20) (v := xD) (by simp) h_x) (Eval.let_ (callVar_eval bitsProg_wellScoped (i := 19) (v := yD) (by simp) h_y) (Eval.let_ (callVar_eval bitsProg_wellScoped (i := 18) (v := aD) (by simp) h_a) (Eval.let_ (callVar_eval bitsProg_wellScoped (i := 20) (v := bD) (by simp) h_b) (Eval.let_ (callVar_eval lenProg_wellScoped (i := 3) (v := (encode (bitsOf (toList xD)))) (by simp) h_lx) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (ofNat (bitsOf (toList xD)).length)) (by simp)) (Eval.var_of_get (i := 13) (v := (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s))) (by simp))) (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0) (v := (Data.cons (ofNat (bitsOf (toList xD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)))) (by simp) h_ex) (Eval.let_ (callVar_eval lenProg_wellScoped (i := 5) (v := (encode (bitsOf (toList yD)))) (by simp) h_ly) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (ofNat (bitsOf (toList yD)).length)) (by simp)) (Eval.var_of_get (i := 16) (v := (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s))) (by simp))) (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0) (v := (Data.cons (ofNat (bitsOf (toList yD)).length) (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)))) (by simp) h_ey) (Eval.let_ (callVar_eval parseProg_wellScoped (i := 7) (v := (encode (bitsOf (toList aD)))) (by simp) h_pa) (Eval.let_ (callVar_eval serProg_wellScoped (i := 0) (v := (parse (bitsOf (toList aD)))) (by simp) h_sa) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (encode (parse (bitsOf (toList aD))).toBitsPost)) (by simp)) (Eval.var_of_get (i := 9) (v := (encode (bitsOf (toList aD)))) (by simp))) (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0) (v := (Data.cons (encode (parse (bitsOf (toList aD))).toBitsPost) (encode (bitsOf (toList aD))))) (by simp) h_ea) (Eval.let_ (callVar_eval parseProg_wellScoped (i := 10) (v := (encode (bitsOf (toList bD)))) (by simp) h_pb) (Eval.let_ (callVar_eval serProg_wellScoped (i := 0) (v := (parse (bitsOf (toList bD)))) (by simp) h_sb) (Eval.let_ (Eval.cons (Eval.var_of_get (i := 0) (v := (encode (parse (bitsOf (toList bD))).toBitsPost)) (by simp)) (Eval.var_of_get (i := 12) (v := (encode (bitsOf (toList bD)))) (by simp))) (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0) (v := (Data.cons (encode (parse (bitsOf (toList bD))).toBitsPost) (encode (bitsOf (toList bD))))) (by simp) h_eb) (hc)))))))))))))))))))))))))))))))))))))))))))
  refine ⟨_, ?_, run⟩
  have s_us := h_us.size_le
  have s_ut := h_ut.size_le
  have s_ub := h_ub.size_le
  have s_mt := h_mt.size_le
  have s_mb := h_mb.size_le
  have s_uks := h_uks.size_le
  have s_uk := h_uk.size_le
  have s_uB := h_uB.size_le
  have s_x := h_x.size_le
  have s_y := h_y.size_le
  have s_a := h_a.size_le
  have s_b := h_b.size_le
  have s_lx := h_lx.size_le
  have s_ly := h_ly.size_le
  have s_ex := h_ex.size_le
  have s_ey := h_ey.size_le
  have s_pa := h_pa.size_le
  have s_sa := h_sa.size_le
  have s_ea := h_ea.size_le
  have s_pb := h_pb.size_le
  have s_sb := h_sb.size_le
  have s_eb := h_eb.size_le
  have s_sD := hdim.size_le
  have s_one : (ofNat 1).size = 3 := rfl
  have ht_us' : t_us ≤ toUnaryCost s := ht_us
  have ht_ut' : t_ut ≤ toUnaryCost tau := ht_ut
  have ht_ub' : t_ub ≤ toUnaryCost beta := ht_ub
  have ht_x' : t_x ≤ bitsCost (toList xD).length xD.size := ht_x
  have ht_y' : t_y ≤ bitsCost (toList yD).length yD.size := ht_y
  have ht_a' : t_a ≤ bitsCost (toList aD).length aD.size := ht_a
  have ht_b' : t_b ≤ bitsCost (toList bD).length bD.size := ht_b
  have ht_lx' : t_lx ≤ lenCost _ _ := ht_lx
  have ht_ly' : t_ly ≤ lenCost _ _ := ht_ly
  have ht_ex' : t_ex ≤ eqCost _ _ := ht_ex
  have ht_ey' : t_ey ≤ eqCost _ _ := ht_ey
  have ht_pa' : t_pa ≤ parseCost _ := ht_pa
  have ht_sa' : t_sa ≤ serCost _ := ht_sa
  have ht_ea' : t_ea ≤ eqCost _ _ := ht_ea
  have ht_pb' : t_pb ≤ parseCost _ := ht_pb
  have ht_sb' : t_sb ≤ serCost _ := ht_sb
  have ht_eb' : t_eb ≤ eqCost _ _ := ht_eb
  clear ht_us ht_ut ht_ub ht_x ht_y ht_a ht_b ht_lx ht_ly ht_ex ht_ey ht_pa ht_sa ht_ea ht_pb ht_sb ht_eb
  unfold prepPreCost
  simp only [size_cons, size_encode_dimension, size_nil]
  omega

/-! ## The full preparation, the main program and the core -/

/-- The four verdicts of the checks: `|x| = |y| = k s`, and `a`, `b` canonical. -/
def prepOk (lam tau n s : ℕ) (x y a b : BitStr) : Bool :=
  decide (x.length = 2 ^ (tau * (Nat.size lam + Nat.size n)) * s) &&
    decide (y.length = 2 ^ (tau * (Nat.size lam + Nat.size n)) * s) &&
    ((parse a).toBitsPost == a) && ((parse b).toBitsPost == b)

/-- The state of the coordinate loop assembled by `prepProg`. -/
def prepState (dP : Data) (lam tau beta n s : ℕ) (x y a b : BitStr) : Data :=
  .cons (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)))) (.cons (encode x) (.cons (encode y)
    (.cons (parse a) (.cons (parse b)
      (decCtx dP (encode n) s (2 ^ (beta * (Nat.size lam + Nat.size n))))))))

theorem prepState_eq (dP : Data) (lam tau beta n s : ℕ) (x y a b : BitStr) :
    prepState dP lam tau beta n s x y a b =
      decState (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)))) (x.map ofBool) (y.map ofBool)
        (toList (parse a)) (toList (parse b))
        (decCtx dP (encode n) s (2 ^ (beta * (Nat.size lam + Nat.size n)))) := by
  simp [prepState, decState, encode_bitStr_eq_list, list_toList]

/-- The result of `prepProg`: the state when the checks pass, `nil` otherwise. -/
def prepResult (dP : Data) (lam tau beta n s : ℕ) (x y a b : BitStr) : Data :=
  if prepOk lam tau n s x y a b then prepState dP lam tau beta n s x y a b else .nil

/-- The cost of `prepProg`. -/
def prepCost (sP dP : Data) (lam tau beta n s : ℕ) (xD yD aD bD : Data) (td : ℕ) : ℕ :=
  prepPreCost sP dP lam tau beta n s xD yD aD bD td +
    8 * (dP.size + (encode n : Data).size + 2 * s + 2 * 2 ^ (beta * (Nat.size lam + Nat.size n)) +
      2 * 2 ^ (tau * (Nat.size lam + Nat.size n)) + (encode (bitsOf (toList xD)) : Data).size +
      (encode (bitsOf (toList yD)) : Data).size + (parse (bitsOf (toList aD))).size +
      (parse (bitsOf (toList bD))).size) + 100

/-- **`prepProg` computes `prepResult`**, on every input of the right shape. -/
theorem prepProg_runs {univ : Prog} (hU : univ.WellScoped 1) (sP dP : Data)
    (lam tau beta n s : ℕ) (xD yD aD bD : Data) {td : ℕ}
    (hdim : Eval [Data.cons sP (.cons (encode n) (encode CL.Sampler.Query.dimension))] univ
      (encode s) td) :
    ∃ t ≤ prepCost sP dP lam tau beta n s xD yD aD bD td,
      Eval [decInput sP dP (encode lam) (encode tau) (encode beta) (encode n) xD yD aD bD]
        (prepProg univ)
        (prepResult dP lam tau beta n s (bitsOf (toList xD)) (bitsOf (toList yD))
          (bitsOf (toList aD)) (bitsOf (toList bD))) t := by
  set E := prepEnv univ sP dP lam tau beta n s xD yD aD bD with hE
  obtain ⟨t_ok, ht_ok, h_ok⟩ := andExpr_runs (env := E) (i₁ := 11) (i₂ := 8) (i₃ := 4) (i₄ := 0)
    (c₁ := decide ((bitsOf (toList xD)).length = (2 ^ (tau * (Nat.size lam + Nat.size n)) * s))) (c₂ := decide ((bitsOf (toList yD)).length = (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)))
    (c₃ := (parse (bitsOf (toList aD))).toBitsPost == (bitsOf (toList aD))) (c₄ := (parse (bitsOf (toList bD))).toBitsPost == (bitsOf (toList bD)))
    (by simp [hE, prepEnv]) (by simp [hE, prepEnv]) (by simp [hE, prepEnv]) (by simp [hE, prepEnv])
  set okv := decide ((bitsOf (toList xD)).length = (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) && decide ((bitsOf (toList yD)).length = (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)) &&
    ((parse (bitsOf (toList aD))).toBitsPost == (bitsOf (toList aD))) && ((parse (bitsOf (toList bD))).toBitsPost == (bitsOf (toList bD))) with hokv
  have hokv' : prepOk lam tau n s (bitsOf (toList xD)) (bitsOf (toList yD)) (bitsOf (toList aD)) (bitsOf (toList bD)) = okv := rfl
  set ctxv : Data := .cons dP (.cons (encode n) (.cons (ofNat s) (ofNat (2 ^ (beta * (Nat.size lam + Nat.size n)))))) with hctxv
  have hctx_build : Eval (ofBool okv :: E)
      (.cons (.var 49) (.cons (.var 41) (.cons (.var 32) (.var 19)))) ctxv
      (dP.size + 1 + ((encode n : Data).size + 1 + ((ofNat s).size + 1 + ((ofNat (2 ^ (beta * (Nat.size lam + Nat.size n)))).size + 1) + 1) + 1) + 1) :=
    Eval.cons (Eval.var_of_get (i := 49) (v := dP) (by simp [hE, prepEnv]))
      (Eval.cons (Eval.var_of_get (i := 41) (v := encode n) (by simp [hE, prepEnv]))
        (Eval.cons (Eval.var_of_get (i := 32) (v := ofNat s) (by simp [hE, prepEnv]))
          (Eval.var_of_get (i := 19) (v := ofNat (2 ^ (beta * (Nat.size lam + Nat.size n)))) (by simp [hE, prepEnv]))))
  have hsx : (encode (bitsOf (toList xD)) : Data).size ≤ 4 * (bitsOf (toList xD)).length + 1 := esize_bitStr_le (bitsOf (toList xD))
  have hsy : (encode (bitsOf (toList yD)) : Data).size ≤ 4 * (bitsOf (toList yD)).length + 1 := esize_bitStr_le (bitsOf (toList yD))
  by_cases hok : okv = true
  · have hc : Eval E (.let_ (andExpr 11 8 4 0)
        (.let_ (.cons (.var 49) (.cons (.var 41) (.cons (.var 32) (.var 19))))
          (.elim 1 .nil (.cons (.var 27) (.cons (.var 21) (.cons (.var 20) (.cons (.var 11)
            (.cons (.var 7) (.var 2)))))))))
        (prepState dP lam tau beta n s (bitsOf (toList xD)) (bitsOf (toList yD)) (bitsOf (toList aD)) (bitsOf (toList bD))) _ :=
      Eval.let_ h_ok
        (Eval.let_ hctx_build
          (Eval.elim_cons (i := 1) (n := .nil) (a := .nil) (b := .nil) (by simp [hok, ofBool])
            (Eval.cons (Eval.var_of_get (i := 27) (v := ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)))) (by simp [hE, prepEnv]))
              (Eval.cons (Eval.var_of_get (i := 21) (v := encode (bitsOf (toList xD))) (by simp [hE, prepEnv]))
                (Eval.cons (Eval.var_of_get (i := 20) (v := encode (bitsOf (toList yD))) (by simp [hE, prepEnv]))
                  (Eval.cons (Eval.var_of_get (i := 11) (v := parse (bitsOf (toList aD))) (by simp [hE, prepEnv]))
                    (Eval.cons (Eval.var_of_get (i := 7) (v := parse (bitsOf (toList bD))) (by simp [hE, prepEnv]))
                      (Eval.var_of_get (i := 2) (v := ctxv) (by simp [hctxv])))))))))
    obtain ⟨t', ht', run⟩ := prepProg_prefix hU sP dP lam tau beta n s xD yD aD bD hdim hc
    rw [show prepResult dP lam tau beta n s (bitsOf (toList xD)) (bitsOf (toList yD)) (bitsOf (toList aD)) (bitsOf (toList bD)) = prepState dP lam tau beta n s (bitsOf (toList xD)) (bitsOf (toList yD)) (bitsOf (toList aD)) (bitsOf (toList bD)) by
      simp [prepResult, hokv', hok]]
    refine ⟨t', ?_, run⟩
    have hpa := size_parse_le (bitsOf (toList aD))
    have hpb := size_parse_le (bitsOf (toList bD))
    unfold prepCost
    simp only [size_ofNat, hctxv, size_cons] at ht' ⊢
    omega
  · have hc : Eval E (.let_ (andExpr 11 8 4 0)
        (.let_ (.cons (.var 49) (.cons (.var 41) (.cons (.var 32) (.var 19))))
          (.elim 1 .nil (.cons (.var 27) (.cons (.var 21) (.cons (.var 20) (.cons (.var 11)
            (.cons (.var 7) (.var 2)))))))))
        .nil _ :=
      Eval.let_ h_ok
        (Eval.let_ hctx_build
          (Eval.elim_nil (i := 1) (by simp [Bool.eq_false_iff.mpr hok, ofBool]) (Eval.nil _)))
    obtain ⟨t', ht', run⟩ := prepProg_prefix hU sP dP lam tau beta n s xD yD aD bD hdim hc
    rw [show prepResult dP lam tau beta n s (bitsOf (toList xD)) (bitsOf (toList yD)) (bitsOf (toList aD)) (bitsOf (toList bD)) = .nil by
      simp [prepResult, hokv', hok]]
    refine ⟨t', ?_, run⟩
    unfold prepCost
    simp only [size_ofNat] at ht' ⊢
    omega

theorem prepProg_wellScoped {univ : Prog} (hU : univ.WellScoped 1) : (prepProg univ).WellScoped 1 := by
  simp only [prepProg, WellScoped, callVar, andExpr]
  repeat' first
    | exact hU.mono (by omega) _
    | exact toUnaryProg_wellScoped.mono (by omega) _
    | exact powLoop_wellScoped.mono (by omega) _
    | exact dblLoop_wellScoped.mono (by omega) _
    | exact bitsProg_wellScoped.mono (by omega) _
    | exact lenProg_wellScoped.mono (by omega) _
    | exact eqBitsProg_wellScoped.mono (by omega) _
    | exact parseProg_wellScoped.mono (by omega) _
    | exact serProg_wellScoped.mono (by omega) _
    | constructor
    | trivial
    | omega

/-- The main program: the preparation, then the coordinate loop on its state. -/
def decMain (univ : Prog) : Prog :=
  .let_ (prepProg univ) (.elim 0 .nil (callVar 2 (.loop (coordBody univ))))

theorem coordLoop_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (Prog.loop (coordBody univ)).WellScoped 1 := ⟨Nat.zero_lt_one, coordBody_wellScoped hU⟩

theorem decMain_wellScoped {univ : Prog} (hU : univ.WellScoped 1) : (decMain univ).WellScoped 1 :=
  ⟨prepProg_wellScoped hU, by omega, trivial,
    callVar_wellScoped (by omega) (coordLoop_wellScoped hU)⟩

theorem decMain_runs_nil {univ : Prog} (inp : Data) {t₀ : ℕ} (hp : Eval [inp] (prepProg univ) .nil t₀) :
    Eval [inp] (decMain univ) .nil (t₀ + 3) :=
  (Eval.let_ hp (Eval.elim_nil (i := 0) (by simp) (Eval.nil _))).cast_cost (by omega)

theorem decMain_runs_state {univ : Prog} (hU : univ.WellScoped 1) (inp st₀ st₁ : Data) {t₀ t₁ : ℕ}
    (hp : Eval [inp] (prepProg univ) (.cons st₀ st₁) t₀) {r : Data}
    (hl : Eval [Data.cons st₀ st₁] (.loop (coordBody univ)) r t₁) :
    Eval [inp] (decMain univ) r (t₀ + t₁ + (Data.cons st₀ st₁).size + 4) :=
  (Eval.let_ hp (Eval.elim_cons (i := 0) (a := st₀) (b := st₁) (by simp)
    (callVar_eval (coordLoop_wellScoped hU) (i := 2) (v := .cons st₀ st₁) (by simp) hl))).cast_cost
    (by omega)

/-- **Inversion of the main program.** -/
theorem decMain_inv {univ : Prog} (hU : univ.WellScoped 1) (inp : Data) {out : Data} {t : ℕ}
    (h : Eval [inp] (decMain univ) out t) :
    ∃ p t₀, Eval [inp] (prepProg univ) p t₀ ∧
      ((p = .nil ∧ out = .nil) ∨
        ∃ st₀ st₁, p = .cons st₀ st₁ ∧ ∃ t₁, Eval [Data.cons st₀ st₁] (.loop (coordBody univ)) out t₁) := by
  change Eval [inp] (.let_ (prepProg univ) _) out t at h
  cases h with
  | let_ hA hB =>
    refine ⟨_, _, hA, ?_⟩
    cases hB with
    | elim_nil hn hc =>
      simp only [Env.get_cons_zero] at hn
      subst hn
      cases hc
      exact Or.inl ⟨rfl, rfl⟩
    | @elim_cons _ _ _ _ st₀ st₁ _ _ hc hd =>
      simp only [Env.get_cons_zero] at hc
      subst hc
      obtain ⟨t₁, -, h₁⟩ := callVar_runs_rev (coordLoop_wellScoped hU) hd
      simp only [Env.get_cons_succ, Env.get_cons_zero] at h₁
      exact Or.inr ⟨st₀, st₁, rfl, t₁, h₁⟩

/-- The hardcoded datum `((S̄, D̄), λ, τ, β)`. -/
def decParams (sP dP lamD tauD betaD : Data) : Data :=
  .cons (.cons sP dP) (.cons lamD (.cons tauD betaD))

/-- The core of the repeated decider, before the s-m-n construction: on
`(((S̄, D̄), λ, τ, β), (n, x, y, a, b))`, the main program on `(S̄, D̄, λ, τ, β, n, x, y, a, b)`. -/
def repDecCore (univ : Prog) : Prog :=
  .elim 0 .nil (.elim 0 .nil (.elim 0 .nil (.elim 3 .nil (.elim 1 .nil (.elim 9 .nil (.elim 1 .nil
    (.elim 1 .nil (.elim 1 .nil
      (.let_ (.cons (.var 12) (.cons (.var 13) (.cons (.var 10) (.cons (.var 8) (.cons (.var 9)
          (.cons (.var 6) (.cons (.var 4) (.cons (.var 2) (.cons (.var 0) (.var 1))))))))))
        (callVar 0 (decMain univ)))))))))))

theorem repDecCore_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (repDecCore univ).WellScoped 1 := by
  simp only [repDecCore, WellScoped, callVar]
  refine ⟨by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega,
    trivial, by omega, trivial, by omega, trivial, by omega, trivial, by omega, trivial,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    by omega, (decMain_wellScoped hU).mono (by omega) _⟩

theorem repDecCore_runs {univ : Prog} (hU : univ.WellScoped 1) (sP dP lamD tauD betaD nD xD yD aD bD : Data)
    {r : Data} {t : ℕ}
    (h : Eval [decInput sP dP lamD tauD betaD nD xD yD aD bD] (decMain univ) r t) :
    Eval [Data.cons (decParams sP dP lamD tauD betaD) (.cons nD (.cons xD (.cons yD (.cons aD bD))))]
      (repDecCore univ) r
      (t + 2 * (sP.size + dP.size + lamD.size + tauD.size + betaD.size + nD.size + xD.size +
        yD.size + aD.size + bD.size) + 40) := by
  have run : Eval [Data.cons (decParams sP dP lamD tauD betaD)
      (.cons nD (.cons xD (.cons yD (.cons aD bD))))] (repDecCore univ) r _ :=
    Eval.elim_cons (i := 0) (n := .nil) (a := decParams sP dP lamD tauD betaD)
      (b := .cons nD (.cons xD (.cons yD (.cons aD bD)))) (by simp)
      (Eval.elim_cons (i := 0) (n := .nil) (a := .cons sP dP) (b := .cons lamD (.cons tauD betaD))
        (by simp [decParams])
        (Eval.elim_cons (i := 0) (n := .nil) (a := sP) (b := dP) (by simp)
          (Eval.elim_cons (i := 3) (n := .nil) (a := lamD) (b := .cons tauD betaD) (by simp)
            (Eval.elim_cons (i := 1) (n := .nil) (a := tauD) (b := betaD) (by simp)
              (Eval.elim_cons (i := 9) (n := .nil) (a := nD) (b := .cons xD (.cons yD (.cons aD bD)))
                (by simp)
                (Eval.elim_cons (i := 1) (n := .nil) (a := xD) (b := .cons yD (.cons aD bD)) (by simp)
                  (Eval.elim_cons (i := 1) (n := .nil) (a := yD) (b := .cons aD bD) (by simp)
                    (Eval.elim_cons (i := 1) (n := .nil) (a := aD) (b := bD) (by simp)
                      (Eval.let_ (Eval.cons (Eval.var_of_get (i := 12) (v := sP) (by simp))
                          (Eval.cons (Eval.var_of_get (i := 13) (v := dP) (by simp))
                            (Eval.cons (Eval.var_of_get (i := 10) (v := lamD) (by simp))
                              (Eval.cons (Eval.var_of_get (i := 8) (v := tauD) (by simp))
                                (Eval.cons (Eval.var_of_get (i := 9) (v := betaD) (by simp))
                                  (Eval.cons (Eval.var_of_get (i := 6) (v := nD) (by simp))
                                    (Eval.cons (Eval.var_of_get (i := 4) (v := xD) (by simp))
                                      (Eval.cons (Eval.var_of_get (i := 2) (v := yD) (by simp))
                                        (Eval.cons (Eval.var_of_get (i := 0) (v := aD) (by simp))
                                          (Eval.var_of_get (i := 1) (v := bD) (by simp)))))))))))
                        (callVar_eval (decMain_wellScoped hU) (i := 0)
                          (v := decInput sP dP lamD tauD betaD nD xD yD aD bD) (by simp [decInput]) h))))))))))
  refine run.cast_cost ?_
  simp only [decInput, size_cons]
  omega

/-- **Inversion of the core** on an input of the right shape. -/
theorem repDecCore_inv {univ : Prog} (hU : univ.WellScoped 1) (sP dP lamD tauD betaD nD xD yD aD bD : Data)
    {r : Data} {t : ℕ}
    (h : Eval [Data.cons (decParams sP dP lamD tauD betaD) (.cons nD (.cons xD (.cons yD (.cons aD bD))))]
      (repDecCore univ) r t) :
    ∃ t', Eval [decInput sP dP lamD tauD betaD nD xD yD aD bD] (decMain univ) r t' := by
  change Eval _ (.elim 0 .nil _) r t at h
  cases h with
  | elim_nil hn _ => simp at hn
  | elim_cons hc h1 =>
    simp only [Env.get_cons_zero, Data.cons.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    cases h1 with
    | elim_nil hn _ => simp [decParams] at hn
    | elim_cons hc h2 =>
      simp only [Env.get_cons_zero, decParams, Data.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      cases h2 with
      | elim_nil hn _ => simp at hn
      | elim_cons hc h3 =>
        simp only [Env.get_cons_zero, Data.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        cases h3 with
        | elim_nil hn _ => simp at hn
        | elim_cons hc h4 =>
          simp only [Env.get_cons_succ, Env.get_cons_zero, Data.cons.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          cases h4 with
          | elim_nil hn _ => simp at hn
          | elim_cons hc h5 =>
            simp only [Env.get_cons_succ, Env.get_cons_zero, Data.cons.injEq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            cases h5 with
            | elim_nil hn _ => simp at hn
            | elim_cons hc h6 =>
              simp only [Env.get_cons_succ, Env.get_cons_zero, Data.cons.injEq] at hc
              obtain ⟨rfl, rfl⟩ := hc
              cases h6 with
              | elim_nil hn _ => simp at hn
              | elim_cons hc h7 =>
                simp only [Env.get_cons_succ, Env.get_cons_zero, Data.cons.injEq] at hc
                obtain ⟨rfl, rfl⟩ := hc
                cases h7 with
                | elim_nil hn _ => simp at hn
                | elim_cons hc h8 =>
                  simp only [Env.get_cons_succ, Env.get_cons_zero, Data.cons.injEq] at hc
                  obtain ⟨rfl, rfl⟩ := hc
                  cases h8 with
                  | elim_nil hn _ => simp at hn
                  | elim_cons hc h9 =>
                    simp only [Env.get_cons_succ, Env.get_cons_zero, Data.cons.injEq] at hc
                    obtain ⟨rfl, rfl⟩ := hc
                    cases h9 with
                    | let_ hA hB =>
                      obtain ⟨rfl, -⟩ := hA.deterministic (Eval.cons (Eval.var_of_get (i := 12) (v := sP) (by simp))
                        (Eval.cons (Eval.var_of_get (i := 13) (v := dP) (by simp))
                          (Eval.cons (Eval.var_of_get (i := 10) (v := lamD) (by simp))
                            (Eval.cons (Eval.var_of_get (i := 8) (v := tauD) (by simp))
                              (Eval.cons (Eval.var_of_get (i := 9) (v := betaD) (by simp))
                                (Eval.cons (Eval.var_of_get (i := 6) (v := nD) (by simp))
                                  (Eval.cons (Eval.var_of_get (i := 4) (v := xD) (by simp))
                                    (Eval.cons (Eval.var_of_get (i := 2) (v := yD) (by simp))
                                      (Eval.cons (Eval.var_of_get (i := 0) (v := aD) (by simp))
                                        (Eval.var_of_get (i := 1) (v := bD) (by simp)))))))))))
                      obtain ⟨t', -, h'⟩ := callVar_runs_rev (decMain_wellScoped hU) hB
                      simp only [Env.get_cons_zero] at h'
                      exact ⟨t', h'⟩

/-- The core on a malformed `(n, d)`: `nil`. -/
theorem repDecCore_runs_malformed (univ : Prog) (sP dP lamD tauD betaD nD d : Data)
    (hd : d = .nil ∨ (∃ xD, d = .cons xD .nil) ∨ ∃ xD yD, d = .cons xD (.cons yD .nil)) :
    ∃ t ≤ 10, Eval [Data.cons (decParams sP dP lamD tauD betaD) (.cons nD d)] (repDecCore univ) .nil t := by
  have pre : ∀ {c : Prog} {r : Data} {t : ℕ},
      Eval [nD, d, tauD, betaD, lamD, .cons tauD betaD, sP, dP, .cons sP dP,
        .cons lamD (.cons tauD betaD), decParams sP dP lamD tauD betaD, .cons nD d,
        .cons (decParams sP dP lamD tauD betaD) (.cons nD d)] c r t →
      Eval [Data.cons (decParams sP dP lamD tauD betaD) (.cons nD d)]
        (.elim 0 .nil (.elim 0 .nil (.elim 0 .nil (.elim 3 .nil (.elim 1 .nil (.elim 9 .nil c)))))) r
        (t + 6) := fun hc =>
    Eval.elim_cons (i := 0) (n := .nil) (a := decParams sP dP lamD tauD betaD) (b := .cons nD d) (by simp)
      (Eval.elim_cons (i := 0) (n := .nil) (a := .cons sP dP) (b := .cons lamD (.cons tauD betaD))
        (by simp [decParams])
        (Eval.elim_cons (i := 0) (n := .nil) (a := sP) (b := dP) (by simp)
          (Eval.elim_cons (i := 3) (n := .nil) (a := lamD) (b := .cons tauD betaD) (by simp)
            (Eval.elim_cons (i := 1) (n := .nil) (a := tauD) (b := betaD) (by simp)
              (Eval.elim_cons (i := 9) (n := .nil) (a := nD) (b := d) (by simp) hc)))))
  rcases hd with rfl | ⟨xD, rfl⟩ | ⟨xD, yD, rfl⟩
  · exact ⟨_, by omega, pre (Eval.elim_nil (i := 1) (by simp) (Eval.nil _))⟩
  · exact ⟨_, by omega, pre (Eval.elim_cons (i := 1) (n := .nil) (a := xD) (b := .nil) (by simp)
      (Eval.elim_nil (i := 1) (by simp) (Eval.nil _)))⟩
  · exact ⟨_, by omega, pre (Eval.elim_cons (i := 1) (n := .nil) (a := xD) (b := .cons yD .nil) (by simp)
      (Eval.elim_cons (i := 1) (n := .nil) (a := yD) (b := .nil) (by simp)
        (Eval.elim_nil (i := 1) (by simp) (Eval.nil _))))⟩

end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Repeat.RepDecider -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The repeated decider

The decider of `ComputeParrepVerifier` (`thm:parallel-repetition`) as a `Decider`: the core
`Prog.repDecCore` of `MIPRE.Foundations.Repeat.DecMain`, run through the self-interpreter and
the s-m-n construction on `((S̄, D̄), λ, τ, β)`. Its acceptance is characterized exactly
(`repDecider_accepts_iff`): on `(n, x, y, a, b)` it accepts iff `|x| = |y| = k s`, `a` and `b`
are the serializations of lists of `k` bit strings of length at most `B` each, and the input
decider accepts every coordinate `(n, x_i, y_i, a_i, b_i)`, with `k = 2^{τ(|λ| + |n|)}`,
`s = s(n)` the dimension of the input sampler and `B = 2^{β(|λ| + |n|)}` the parse length.
Both directions go through the inversion lemmas of the programs, since the input decider
need not halt on inputs it rejects.
-/

namespace MIPRE.Repeat

open Cost Cost.Data Cost.Prog CL

/-- The program of the repeated decider on `((S̄, D̄), λ, τ, β)`: the core, hardcoded. -/
noncomputable def repDeciderProg (sp dp : Prog) (lam tau beta : ℕ) : Prog :=
  hardcode (repDecCore selfUniversal.univ) (encode ((sp, dp), lam, tau, beta))

theorem repDeciderProg_wellScoped (sp dp : Prog) (lam tau beta : ℕ) :
    (repDeciderProg sp dp lam tau beta).WellScoped 1 :=
  hardcode_wellScoped (repDecCore_wellScoped selfUniversal.closed) _

/-- **The repeated decider** (`ComputeParrepVerifier`, decider half). -/
noncomputable def repDecider (sp dp : Prog) (lam tau beta : ℕ) : Decider :=
  ⟨repDeciderProg sp dp lam tau beta, repDeciderProg_wellScoped sp dp lam tau beta⟩

theorem encode_decParams (sp dp : Prog) (lam tau beta : ℕ) :
    (encode ((sp, dp), lam, tau, beta) : Data) =
      decParams (encode sp) (encode dp) (encode lam) (encode tau) (encode beta) := rfl

/-- The run of the repeated decider on a well-formed input, from a run of `decMain`. -/
theorem repDeciderProg_runs (sp dp : Prog) (lam tau beta n : ℕ) (x y a b : BitStr) {r : Data} {t : ℕ}
    (h : Eval [decInput (encode sp) (encode dp) (encode lam) (encode tau) (encode beta) (encode n)
      (encode x) (encode y) (encode a) (encode b)] (decMain selfUniversal.univ) r t) :
    ∃ t', (repDeciderProg sp dp lam tau beta).Runs (encode (n, x, y, a, b)) r t' :=
  ⟨_, hardcode_time (repDecCore_wellScoped selfUniversal.closed)
    (repDecCore_runs selfUniversal.closed _ _ _ _ _ _ _ _ _ _ h)⟩

/-- Conversely, a run of the repeated decider on a well-formed input is a run of `decMain`. -/
theorem repDeciderProg_inv (sp dp : Prog) (lam tau beta n : ℕ) (x y a b : BitStr) {r : Data} {t : ℕ}
    (h : (repDeciderProg sp dp lam tau beta).Runs (encode (n, x, y, a, b)) r t) :
    ∃ t', Eval [decInput (encode sp) (encode dp) (encode lam) (encode tau) (encode beta) (encode n)
      (encode x) (encode y) (encode a) (encode b)] (decMain selfUniversal.univ) r t' := by
  obtain ⟨t₁, -, h₁⟩ := hardcode_time_rev (repDecCore_wellScoped selfUniversal.closed) h
  exact repDecCore_inv selfUniversal.closed _ _ _ _ _ _ _ _ _ _ h₁

variable {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)

/-- The universal machine accepts a coordinate query iff the input decider does. -/
theorem univ_accepts_iff (n : ℕ) (xi yi ai bi : BitStr) :
    (∃ t, Eval [decQuery (encode D.prog) (encode n) (encode xi) (encode yi) (encode ai) (encode bi)]
      selfUniversal.univ (.cons .nil .nil) t) ↔ D.Accepts n xi yi ai bi := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨t', h'⟩ := selfUniversal.halts_of _ _ _ _ h
    exact ⟨t', h'⟩
  · rintro ⟨t, h⟩
    obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
    exact ⟨t', h'⟩

/-- The acceptance predicate of the coordinate loop, read as `k`-tuples of bit strings. -/
theorem DecAcc_iff (univ : Prog) (dD nD : Data) (s B : ℕ) :
    ∀ (k : ℕ) (remX remY remA remB : List Data),
      DecAcc univ dD nD s B k remX remY remA remB ↔
        ∃ aa bb : Fin k → BitStr,
          remA = List.ofFn (fun i => encode (aa i)) ∧ remB = List.ofFn (fun i => encode (bb i)) ∧
          ∀ i, (aa i).length ≤ B ∧ (bb i).length ≤ B ∧
            ∃ t, Eval [decQuery dD nD (list (chunk s i remX)) (list (chunk s i remY))
              (encode (aa i)) (encode (bb i))] univ (.cons .nil .nil) t
  | 0, remX, remY, remA, remB => by
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun i => i.elim0, fun i => i.elim0, by simp, by simp, fun i => i.elim0⟩
    · rintro ⟨aa, bb, rfl, rfl, -⟩
      exact ⟨by simp, by simp⟩
  | k + 1, remX, remY, [], remB => by
    constructor
    · intro h; exact h.elim
    · rintro ⟨aa, bb, h, -, -⟩
      simp [List.ofFn_succ] at h
  | k + 1, remX, remY, _ :: _, [] => by
    constructor
    · intro h; exact h.elim
    · rintro ⟨aa, bb, -, h, -⟩
      simp [List.ofFn_succ] at h
  | k + 1, remX, remY, ai :: remA', bi :: remB' => by
    constructor
    · rintro ⟨hoka, hokb, hcall, hrec⟩
      obtain ⟨a₀, rfl, ha₀⟩ := (okBits_iff B ai).mp hoka
      obtain ⟨b₀, rfl, hb₀⟩ := (okBits_iff B bi).mp hokb
      obtain ⟨aa, bb, rfl, rfl, hall⟩ := (DecAcc_iff univ dD nD s B k _ _ remA' remB').mp hrec
      refine ⟨Fin.cons a₀ aa, Fin.cons b₀ bb, ?_, ?_, ?_⟩
      · simp [List.ofFn_succ]
      · simp [List.ofFn_succ]
      · intro i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simpa [chunk_zero] using ⟨ha₀, hb₀, hcall⟩
        · simpa [chunk_succ] using hall i'
    · rintro ⟨aa, bb, hA, hB, hall⟩
      simp only [List.ofFn_succ, List.cons.injEq] at hA hB
      obtain ⟨rfl, rfl⟩ := hA
      obtain ⟨rfl, rfl⟩ := hB
      obtain ⟨ha₀, hb₀, hcall⟩ := hall 0
      refine ⟨(okBits_iff B _).mpr ⟨_, rfl, ha₀⟩, (okBits_iff B _).mpr ⟨_, rfl, hb₀⟩,
        by simpa [chunk_zero] using hcall, ?_⟩
      refine (DecAcc_iff univ dD nD s B k _ _ _ _).mpr ⟨fun i => aa i.succ, fun i => bb i.succ, rfl, rfl,
        fun i => ?_⟩
      simpa [chunk_succ] using hall i.succ

/-- **Acceptance of the repeated decider**, on the parameters `(λ, τ, β)` at index `n`, read as
`k`-tuples: `|x| = |y| = k s`, `a` and `b` the serializations of lists of `k` bit strings of
length at most `B`, and the input decider accepting every coordinate. -/
def RepAcc (lam tau beta n : ℕ) (x y a b : BitStr) : Prop :=
  x.length = Repetition.reps lam tau n * S.dim n ∧ y.length = Repetition.reps lam tau n * S.dim n ∧
    ∃ aa bb : Fin (Repetition.reps lam tau n) → BitStr,
      a = (list (List.ofFn fun i => encode (aa i))).toBitsPost ∧
      b = (list (List.ofFn fun i => encode (bb i))).toBitsPost ∧
      ∀ i, (aa i).length ≤ Repetition.parseBound lam beta n ∧
        (bb i).length ≤ Repetition.parseBound lam beta n ∧
        D.Accepts n (chunk (S.dim n) i x) (chunk (S.dim n) i y) (aa i) (bb i)

theorem bitsOf_toList_encode (x : BitStr) : bitsOf (toList (encode x)) = x := by
  rw [toList_encode_bitStr, bitsOf_map_ofBool]

/-- **The repeated decider accepts exactly on `RepAcc`.** -/
theorem repDecider_accepts_iff (lam tau beta n : ℕ) (x y a b : BitStr) :
    (repDecider S.prog D.prog lam tau beta).Accepts n x y a b ↔ RepAcc S D lam tau beta n x y a b := by
  obtain ⟨td, hdim⟩ := dim_call S n
  obtain ⟨tp, -, hp⟩ := prepProg_runs selfUniversal.closed (encode S.prog) (encode D.prog) lam tau beta
    n (S.dim n) (encode x) (encode y) (encode a) (encode b) hdim
  simp only [bitsOf_toList_encode] at hp
  -- the loop's predicate, in tuple form
  have hloop : DecAcc selfUniversal.univ (encode D.prog) (encode n) (S.dim n)
      (Repetition.parseBound lam beta n) (Repetition.reps lam tau n) (x.map ofBool) (y.map ofBool)
      (toList (parse a)) (toList (parse b)) ↔
      ∃ aa bb : Fin (Repetition.reps lam tau n) → BitStr,
        parse a = list (List.ofFn fun i => encode (aa i)) ∧ parse b = list (List.ofFn fun i => encode (bb i)) ∧
        ∀ i, (aa i).length ≤ Repetition.parseBound lam beta n ∧
          (bb i).length ≤ Repetition.parseBound lam beta n ∧
          D.Accepts n (chunk (S.dim n) i x) (chunk (S.dim n) i y) (aa i) (bb i) := by
    rw [DecAcc_iff]
    constructor
    · rintro ⟨aa, bb, hA, hB, hall⟩
      refine ⟨aa, bb, ?_, ?_, fun i => ?_⟩
      · rw [← list_toList (parse a), hA]
      · rw [← list_toList (parse b), hB]
      · obtain ⟨h1, h2, h3⟩ := hall i
        refine ⟨h1, h2, ?_⟩
        rw [← univ_accepts_iff]
        simpa [chunk_map, encode_bitStr_eq_list] using h3
    · rintro ⟨aa, bb, hA, hB, hall⟩
      refine ⟨aa, bb, ?_, ?_, fun i => ?_⟩
      · rw [hA, toList_list]
      · rw [hB, toList_list]
      · obtain ⟨h1, h2, h3⟩ := hall i
        refine ⟨h1, h2, ?_⟩
        rw [← univ_accepts_iff] at h3
        simpa [chunk_map, encode_bitStr_eq_list] using h3
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨t₁, h₁⟩ := repDeciderProg_inv S.prog D.prog lam tau beta n x y a b h
    obtain ⟨p, t₀, hp', hcase⟩ := decMain_inv selfUniversal.closed _ h₁
    obtain ⟨rfl, -⟩ := hp'.deterministic hp
    by_cases hok : prepOk lam tau n (S.dim n) x y a b = true
    · rw [show prepResult (encode D.prog) lam tau beta n (S.dim n) x y a b =
          prepState (encode D.prog) lam tau beta n (S.dim n) x y a b by simp [prepResult, hok]] at hcase
      rcases hcase with ⟨h, -⟩ | ⟨st₀, st₁, hst, t₂, h₂⟩
      · simp [prepState] at h
      · rw [← hst, prepState_eq] at h₂
        have hacc := coordLoop_inv selfUniversal.closed (encode D.prog) (encode n) (S.dim n) _ _
          (x.map ofBool) (y.map ofBool) (toList (parse a)) (toList (parse b)) [] h₂
        simp only [prepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨hx, hy⟩, ha⟩, hb⟩ := hok
        obtain ⟨aa, bb, hA, hB, hall⟩ := hloop.mp hacc
        exact ⟨hx, hy, aa, bb, by rw [← hA, ha], by rw [← hB, hb], hall⟩
    · rw [show prepResult (encode D.prog) lam tau beta n (S.dim n) x y a b = .nil by
          simp [prepResult, hok]] at hcase
      rcases hcase with ⟨-, h⟩ | ⟨st₀, st₁, hst, -⟩
      · cases h
      · cases hst
  · rintro ⟨hx, hy, aa, bb, hA, hB, hall⟩
    have hpa : parse a = list (List.ofFn fun i => encode (aa i)) := by rw [hA, parse_toBitsPost]
    have hpb : parse b = list (List.ofFn fun i => encode (bb i)) := by rw [hB, parse_toBitsPost]
    have hok : prepOk lam tau n (S.dim n) x y a b = true := by
      simp only [prepOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨hx, hy⟩, by rw [hpa, ← hA]⟩, by rw [hpb, ← hB]⟩
    rw [show prepResult (encode D.prog) lam tau beta n (S.dim n) x y a b =
        prepState (encode D.prog) lam tau beta n (S.dim n) x y a b by simp [prepResult, hok]] at hp
    have hacc := hloop.mpr ⟨aa, bb, hpa, hpb, hall⟩
    obtain ⟨t₂, h₂⟩ := coordLoop_of_acc selfUniversal.closed (encode D.prog) (encode n) (S.dim n) _ _
      (x.map ofBool) (y.map ofBool) (toList (parse a)) (toList (parse b)) [] hacc
    rw [← prepState_eq] at h₂
    obtain ⟨t', h'⟩ := repDeciderProg_runs S.prog D.prog lam tau beta n x y a b
      (decMain_runs_state selfUniversal.closed _ _ _ hp h₂)
    exact ⟨t', h'⟩

/-- The repeated decider accepts only questions of the repeated dimension. -/
theorem repDecider_accepts_length (lam tau beta n : ℕ) (x y a b : BitStr)
    (h : (repDecider S.prog D.prog lam tau beta).Accepts n x y a b) :
    x.length = Repetition.reps lam tau n * S.dim n ∧ y.length = Repetition.reps lam tau n * S.dim n :=
  let ⟨hx, hy, _⟩ := (repDecider_accepts_iff S D lam tau beta n x y a b).mp h
  ⟨hx, hy⟩

/-- The length of the serialization of a list of `k` bit strings of length at most `B`. -/
theorem length_toBitsPost_list_le (k B : ℕ) (aa : Fin k → BitStr) (h : ∀ i, (aa i).length ≤ B) :
    (list (List.ofFn fun i => encode (aa i))).toBitsPost.length ≤ k * (4 * B + 2) + 1 := by
  rw [length_toBitsPost]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, size_list_cons, Nat.succ_mul]
    have h1 : (encode (aa 0) : Data).size ≤ 4 * (aa 0).length + 1 := esize_bitStr_le (aa 0)
    have h2 := ih (fun i => aa i.succ) (fun i => h i.succ)
    have h3 := h 0
    change (encode (aa 0) : Data).size + _ + 1 ≤ _
    omega

/-- **The repeated decider rejects long answers**: every accepted answer has length at most
`k (4B + 2) + 1`. -/
theorem repDecider_rejectsLong (lam tau beta n : ℕ) (x y a b : BitStr) (T : ℕ)
    (hT : Repetition.reps lam tau n * (4 * Repetition.parseBound lam beta n + 2) + 1 ≤ T)
    (h : (repDecider S.prog D.prog lam tau beta).Accepts n x y a b) :
    a.length ≤ T ∧ b.length ≤ T := by
  obtain ⟨-, -, aa, bb, hA, hB, hall⟩ := (repDecider_accepts_iff S D lam tau beta n x y a b).mp h
  constructor
  · rw [hA]
    exact (length_toBitsPost_list_le _ _ aa fun i => (hall i).1).trans hT
  · rw [hB]
    exact (length_toBitsPost_list_le _ _ bb fun i => (hall i).2.1).trans hT

end MIPRE.Repeat

end

/- MIPRE.Foundations.Repeat.DeciderCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The running time of the repeated decider

`repDecider_timeBound`: when the input sampler and decider run within `R.S (|d| + 1)^{R.k}`
and `R.D (|d| + 1)^{R.k}` at index `n`, the repeated decider on `(λ, τ, β)` runs within
`c (W + 1)^m (|d| + 1)^{e (R.k + 1)}` for constants `c, m, e` independent of everything and
`W` any number dominating the parameters (`DecDom`). The cost is the explicit one of
`prepProg_runs` and `coordLoop_runs_bounded`, dominated piece by piece as in
`SamplerCost.lean`; the one point of care is that the sanitized inputs of the loop are no larger
than the raw ones (`size_encode_bitsOf_le`, `size_parse_bitsOf_le`), so that the input decider
is called on data of size below `|d|` and its bound needs no factor `c^{R.k}`.
-/

namespace MIPRE.Repeat

open Cost Cost.Data Cost.Prog CL

/-! ## Sizes of the sanitized inputs -/

theorem length_toList_le (d : Data) : (toList d).length + 1 ≤ d.size := by
  have := length_le_size_list' (toList d)
  rwa [list_toList] at this

theorem size_ofBool_bitOf_le (a : Data) : (ofBool (bitOf a)).size ≤ a.size := by
  cases a with
  | nil => simp [bitOf, ofBool, size]
  | cons a b => simp only [bitOf, ofBool, size]; have := size_pos a; have := size_pos b; omega

theorem size_list_map_ofBool_bitOf_le (l : List Data) :
    (list ((l.map bitOf).map ofBool)).size ≤ (list l).size := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, size_list_cons]
    have := size_ofBool_bitOf_le a
    omega

/-- Sanitizing a datum into a bit string does not increase its size. -/
theorem size_encode_bitsOf_le (d : Data) : (encode (bitsOf (toList d)) : Data).size ≤ d.size := by
  have := size_list_map_ofBool_bitOf_le (toList d)
  rw [list_toList] at this
  rw [encode_bitStr_eq_list]
  exact this

theorem size_parse_bitsOf_le (d : Data) : (parse (bitsOf (toList d))).size ≤ d.size := by
  have h1 := size_parse_le (bitsOf (toList d))
  have h2 := length_toList_le d
  simp only [bitsOf, List.length_map] at h1 ⊢
  have := size_pos d
  omega

/-- Every query of the loop has the shape `(D̄, (n, xᵢ, yᵢ, aᵢ, bᵢ))` with each component no
larger than the list it is cut from. -/
theorem mem_decQueries {dD nD : Data} {s : ℕ} :
    ∀ (k : ℕ) (remX remY remA remB : List Data) (q : Data),
      q ∈ decQueries dD nD s k remX remY remA remB →
      ∃ xi yi ai bi, q = decQuery dD nD xi yi ai bi ∧ xi.size ≤ (list remX).size ∧
        yi.size ≤ (list remY).size ∧ ai.size ≤ (list remA).size ∧ bi.size ≤ (list remB).size := by
  intro k
  induction k with
  | zero => intro _ _ _ _ q h; simp [decQueries] at h
  | succ k ih =>
    intro remX remY remA remB q h
    rcases remA with _ | ⟨ai, remA'⟩
    · simp [decQueries] at h
    rcases remB with _ | ⟨bi, remB'⟩
    · simp [decQueries] at h
    simp only [decQueries, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨_, _, _, _, rfl, size_list_take_le _ _, size_list_take_le _ _, ?_, ?_⟩ <;>
        simp only [size_list_cons] <;> omega
    · obtain ⟨xi, yi, ai', bi', rfl, h1, h2, h3, h4⟩ := ih _ _ _ _ q h
      refine ⟨xi, yi, ai', bi', rfl, (h1.trans (size_list_drop_le _ _)),
        (h2.trans (size_list_drop_le _ _)), ?_, ?_⟩ <;> simp only [size_list_cons] <;> omega

/-! ## Domination of the primitives' costs -/

section Chain

variable {W X K : ℕ}

theorem dom_bitsCost : ∃ c m e, ∀ (W X K : ℕ) {L sz : ℕ}, 1 ≤ X → L ≤ X → sz ≤ X →
    Dom W X K c m e (bitsCost L sz) := by
  exact ⟨_, _, _, fun W X K {L sz} hX hL hsz => by
    unfold bitsCost
    have hL' : Dom W X K 1 0 1 L := Dom.ofLeX hX hL
    have hsz' : Dom W X K 1 0 1 sz := Dom.ofLeX hX hsz
    exact ((hL'.add hX (Dom.const 2)).mul ((hsz'.add hX ((Dom.const 2).mul hL')).add hX
      (Dom.const 15))).add hX ((hL'.add hX (Dom.const 2)).mul (((Dom.const 4).mul hL').add hX
      (Dom.const 20)))⟩

theorem dom_lenCost : ∃ c m e, ∀ (W X K : ℕ) {L sz : ℕ}, 1 ≤ X → L ≤ X → sz ≤ X →
    Dom W X K c m e (lenCost L sz) := by
  exact ⟨_, _, _, fun W X K {L sz} hX hL hsz => by
    unfold lenCost
    have hL' : Dom W X K 1 0 1 L := Dom.ofLeX hX hL
    have hsz' : Dom W X K 1 0 1 sz := Dom.ofLeX hX hsz
    exact ((hL'.add hX (Dom.const 1)).add hX (Dom.const 1)).mul
      ((((hsz'.add hX (Dom.const 1)).add hX ((Dom.const 2).mul hL')).add hX (Dom.const 13)))⟩

theorem dom_eqCost (c₁ m₁ e₁ c₂ m₂ e₂ : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {l₁ l₂ : Data}, 1 ≤ X →
    Dom W X K c₁ m₁ e₁ l₁.size → Dom W X K c₂ m₂ e₂ l₂.size → Dom W X K c m e (eqCost l₁ l₂) := by
  exact ⟨_, _, _, fun W X K {l₁ l₂} hX h₁ h₂ => by
    unfold eqCost
    exact ((h₁.of_le (spine_le_size l₁)).add hX (Dom.const 1)).mul ((h₁.add hX h₂).add hX
      (Dom.const 21))⟩

theorem dom_parseCost : ∃ c m e, ∀ (W X K : ℕ) {x : BitStr}, 1 ≤ X → x.length ≤ X →
    Dom W X K c m e (parseCost x) := by
  exact ⟨_, _, _, fun W X K {x} hX hx => by
    unfold parseCost
    have hL' : Dom W X K 1 0 1 x.length := Dom.ofLeX hX hx
    have he : Dom W X K (4 + 1) 0 1 (encode x : Data).size :=
      Dom.ofAffineX hX ((esize_bitStr_le x).trans (by omega))
    exact (hL'.add hX (Dom.const 2)).mul ((he.add hX ((Dom.const 2).mul hL')).add hX
      (Dom.const 25))⟩

theorem dom_serCost : ∃ c m e, ∀ (W X K : ℕ) {d : Data}, 1 ≤ X → d.size ≤ X →
    Dom W X K c m e (serCost d) := by
  exact ⟨_, _, _, fun W X K {d} hX hd => by
    unfold serCost
    have hd' : Dom W X K 1 0 1 d.size := Dom.ofLeX hX hd
    exact ((((Dom.const 3).mul hd').add hX (Dom.const 2)).mul (((Dom.const 16).mul hd').add hX
      (Dom.const 42))).add hX ((hd'.add hX (Dom.const 2)).mul (((Dom.const 5).mul hd').add hX
      (Dom.const 30)))⟩

theorem dom_dblCost : ∃ c m e, ∀ (W X K : ℕ) {mm a : ℕ}, 1 ≤ X → 2 ^ mm ≤ W → a ≤ W →
    Dom W X K c m e (dblCost mm a) := by
  exact ⟨_, _, _, fun W X K {m a} hX hm ha => by
    unfold dblCost
    have hm' : m ≤ W := (Nat.lt_two_pow_self).le.trans hm
    have h2 : Dom W X K 1 1 0 (2 ^ m) := Dom.ofLeW hm
    have ha' : Dom W X K 1 1 0 a := Dom.ofLeW ha
    exact ((Dom.ofLeW hm').add hX (Dom.const 1)).mul (((((h2.mul ha').add hX (Dom.const 1)).mul
      ((((Dom.const 4).mul h2).mul ha').add hX (Dom.const 14))).add hX
      (((Dom.const 10).mul h2).mul ha')).add hX ((Dom.const 2).mul (Dom.ofLeW hm')) |>.add hX
      (Dom.const 32))⟩

theorem dom_esize' {x : ℕ} (hx : x ≤ W) : Dom W X K (4 + 1) 1 0 (encode x : Data).size :=
  dom_esize hx

/-- The cost of the preparation, `prepCost`, dominated. -/
theorem dom_prepCost (cd md ed : ℕ) : ∃ c m e, ∀ (W X K : ℕ) {sP dP : Data}
    {lam tau beta n s : ℕ} {xD yD aD bD : Data} {td : ℕ}, 1 ≤ X → 1 ≤ W →
    Dom W X K cd md ed td → sP.size ≤ W → dP.size ≤ W → lam ≤ W → tau ≤ W → beta ≤ W → n ≤ W →
    s ≤ W → 2 ^ (tau * (Nat.size lam + Nat.size n)) ≤ W →
    2 ^ (beta * (Nat.size lam + Nat.size n)) ≤ W → xD.size + yD.size + aD.size + bD.size + 3 ≤ X →
    Dom W X K c m e (prepCost sP dP lam tau beta n s xD yD aD bD td) := by
  obtain ⟨c₁, m₁, e₁, h₁⟩ := dom_toUnaryCost
  obtain ⟨c₂, m₂, e₂, h₂⟩ := dom_powCost
  obtain ⟨c₃, m₃, e₃, h₃⟩ := dom_dblCost
  obtain ⟨c₄, m₄, e₄, h₄⟩ := dom_bitsCost
  obtain ⟨c₅, m₅, e₅, h₅⟩ := dom_lenCost
  obtain ⟨c₆, m₆, e₆, h₆⟩ := dom_eqCost 3 0 1 3 2 0
  obtain ⟨c₇, m₇, e₇, h₇⟩ := dom_eqCost 5 0 1 1 0 1
  obtain ⟨c₈, m₈, e₈, h₈⟩ := dom_parseCost
  obtain ⟨c₉, m₉, e₉, h₉⟩ := dom_serCost
  exact ⟨_, _, _, fun W X K {sP dP lam tau beta n s xD yD aD bD td} hX h1W htd hsP hdP hlam htau
      hbeta hn hs hreps hparse hd => by
    unfold prepCost prepPreCost
    have hxl := length_toList_le xD
    have hyl := length_toList_le yD
    have hal := length_toList_le aD
    have hbl := length_toList_le bD
    have hbx : (bitsOf (toList xD)).length = (toList xD).length := List.length_map ..
    have hby : (bitsOf (toList yD)).length = (toList yD).length := List.length_map ..
    have hba : (bitsOf (toList aD)).length = (toList aD).length := List.length_map ..
    have hbb : (bitsOf (toList bD)).length = (toList bD).length := List.length_map ..
    have hex := size_encode_bitsOf_le xD
    have hey := size_encode_bitsOf_le yD
    have hea := size_encode_bitsOf_le aD
    have heb := size_encode_bitsOf_le bD
    have hpa := size_parse_bitsOf_le aD
    have hpb := size_parse_bitsOf_le bD
    have hL : Nat.size lam + Nat.size n ≤ 2 * W := by
      have := nat_size_le_self lam; have := nat_size_le_self n; omega
    have hsz : (encode lam : Data).size + (encode n : Data).size + 1 ≤ 12 * W + 3 := by
      have := esize_nat_le' lam; have := esize_nat_le' n
      have e1 : (encode lam : Data).size = esize lam := rfl
      have e2 : (encode n : Data).size = esize n := rfl
      omega
    have dOfX : ∀ {v : ℕ}, v ≤ X → Dom W X K 1 0 1 v := fun h => Dom.ofLeX hX h
    have hs1x : Dom W X K 3 0 1 (ofNat (bitsOf (toList xD)).length).size := by
      rw [size_ofNat]
      exact (Dom.ofAffineX hX (a := 2) (b := 1) (by omega)).mono hX (by norm_num) le_rfl le_rfl
    have hs1y : Dom W X K 3 0 1 (ofNat (bitsOf (toList yD)).length).size := by
      rw [size_ofNat]
      exact (Dom.ofAffineX hX (a := 2) (b := 1) (by omega)).mono hX (by norm_num) le_rfl le_rfl
    have hs2 : Dom W X K 3 2 0 (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)) * s)).size := by
      rw [size_ofNat]
      exact ((((Dom.const 2).mul ((Dom.ofLeW hreps).mul (Dom.ofLeW hs))).add hX
        (Dom.const 1)).mono hX (by norm_num) (by norm_num) (by norm_num))
    have hs3a : Dom W X K 5 0 1 (encode (parse (bitsOf (toList aD))).toBitsPost : Data).size := by
      have := esize_bitStr_le (parse (bitsOf (toList aD))).toBitsPost
      have e : esize (parse (bitsOf (toList aD))).toBitsPost =
        (encode (parse (bitsOf (toList aD))).toBitsPost : Data).size := rfl
      simp only [length_toBitsPost] at this
      exact (Dom.ofAffineX hX (a := 4) (b := 1) (by omega)).mono hX (by norm_num) le_rfl le_rfl
    have hs3b : Dom W X K 5 0 1 (encode (parse (bitsOf (toList bD))).toBitsPost : Data).size := by
      have := esize_bitStr_le (parse (bitsOf (toList bD))).toBitsPost
      have e : esize (parse (bitsOf (toList bD))).toBitsPost =
        (encode (parse (bitsOf (toList bD))).toBitsPost : Data).size := rfl
      simp only [length_toBitsPost] at this
      exact (Dom.ofAffineX hX (a := 4) (b := 1) (by omega)).mono hX (by norm_num) le_rfl le_rfl
    have hs4a : Dom W X K 1 0 1 (encode (bitsOf (toList aD)) : Data).size := dOfX (by omega)
    have hs4b : Dom W X K 1 0 1 (encode (bitsOf (toList bD)) : Data).size := dOfX (by omega)
    have q1 := htd.add hX (h₁ W X K hX hs)
    have q2 := q1.add hX (h₁ W X K hX htau)
    have q3 := q2.add hX (h₁ W X K hX hbeta)
    have q4 := q3.add hX (h₂ W X K hX htau hL hsz)
    have q5 := q4.add hX (h₂ W X K hX hbeta hL hsz)
    have q6 := q5.add hX (h₃ W X K hX hreps hs)
    have q7 := q6.add hX (h₃ W X K hX hreps h1W)
    have q8 := q7.add hX (h₃ W X K hX hparse h1W)
    have q9 := q8.add hX (h₄ W X K (L := (toList xD).length) (sz := xD.size) hX (by omega) (by omega))
    have q10 := q9.add hX (h₄ W X K (L := (toList yD).length) (sz := yD.size) hX (by omega) (by omega))
    have q11 := q10.add hX (h₄ W X K (L := (toList aD).length) (sz := aD.size) hX (by omega) (by omega))
    have q12 := q11.add hX (h₄ W X K (L := (toList bD).length) (sz := bD.size) hX (by omega) (by omega))
    have q13 := q12.add hX (h₅ W X K (L := (bitsOf (toList xD)).length)
      (sz := (encode (bitsOf (toList xD)) : Data).size) hX (by omega) (by omega))
    have q14 := q13.add hX (h₅ W X K (L := (bitsOf (toList yD)).length)
      (sz := (encode (bitsOf (toList yD)) : Data).size) hX (by omega) (by omega))
    have q15 := q14.add hX (h₆ W X K hX hs1x hs2)
    have q16 := q15.add hX (h₆ W X K hX hs1y hs2)
    have q17 := q16.add hX (h₈ W X K (x := bitsOf (toList aD)) hX (by omega))
    have q18 := q17.add hX (h₉ W X K (d := parse (bitsOf (toList aD))) hX (by omega))
    have q19 := q18.add hX (h₇ W X K hX hs3a hs4a)
    have q20 := q19.add hX (h₈ W X K (x := bitsOf (toList bD)) hX (by omega))
    have q21 := q20.add hX (h₉ W X K (d := parse (bitsOf (toList bD))) hX (by omega))
    have q22 := q21.add hX (h₇ W X K hX hs3b hs4b)
    have r1 := (((((((((Dom.ofLeW hsP).add hX (Dom.ofLeW hdP)).add hX (dom_esize' hlam)).add hX
      (dom_esize' htau)).add hX (dom_esize' hbeta)).add hX (dom_esize' hn)).add hX
      (dOfX (v := xD.size) (by omega))).add hX (dOfX (v := yD.size) (by omega))).add hX
      (dOfX (v := aD.size) (by omega))).add hX (dOfX (v := bD.size) (by omega))
    have r2 := ((((((((Dom.ofLeW hdP).add hX (dom_esize' hn)).add hX
      ((Dom.const 2).mul (Dom.ofLeW hs))).add hX ((Dom.const 2).mul (Dom.ofLeW hparse))).add hX
      ((Dom.const 2).mul (Dom.ofLeW hreps))).add hX
      (dOfX (v := (encode (bitsOf (toList xD)) : Data).size) (by omega))).add hX
      (dOfX (v := (encode (bitsOf (toList yD)) : Data).size) (by omega))).add hX
      (dOfX (v := (parse (bitsOf (toList aD))).size) (by omega))).add hX
      (dOfX (v := (parse (bitsOf (toList bD))).size) (by omega))
    exact ((((Dom.const 6).mul q22).add hX ((Dom.const 8).mul r1)).add hX (Dom.const 500)).add hX
      ((Dom.const 8).mul r2) |>.add hX (Dom.const 100)⟩

/-- The argument of the bound on a call of the input decider from the loop, on data of size
at most `M`. -/
theorem dom_yM : ∃ c m e, ∀ (W X K : ℕ) {p n RD M : ℕ}, 1 ≤ X → p ≤ W → n ≤ W → RD ≤ W →
    M + 1 ≤ X → Dom W X K c m e (p + (esize n + M + 1) + RD * (M + 1) ^ K) := by
  exact ⟨_, _, _, fun W X K {p n RD M} hX hp hn hRD hM =>
    ((Dom.ofLeW hp).add hX (((dom_esize hn).add hX (Dom.ofLeX hX (by omega))).add hX
      (Dom.const 1))).add hX ((Dom.ofLeW hRD).mul ((Dom.powK hX).of_le
        (Nat.pow_le_pow_left hM K)))⟩

end Chain

/-! ## The calls of the loop -/

/-- The calls of the coordinate loop to the input decider, through the universal machine,
within a uniform bound: `M` bounds the size of the data each is called on. -/
theorem loop_calls_time (D : Decider) (n : ℕ) (R : Budget) (hD : D.TimeBoundAt n R.D R.k)
    (s k : ℕ) (remX remY remA remB : List Data) :
    ∃ fq : Data → Data, ∀ q ∈ decQueries (encode D.prog) (encode n) s k remX remY remA remB,
      ∃ t ≤ selfUniversal.bound.eval (esize D.prog +
        (esize n + ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3)
          + 1) +
        R.D * ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3 + 1)
          ^ R.k),
        Eval [q] selfUniversal.univ (fq q) t := by
  classical
  have key : ∀ q ∈ decQueries (encode D.prog) (encode n) s k remX remY remA remB,
      ∃ r t, t ≤ selfUniversal.bound.eval (esize D.prog +
        (esize n + ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3)
          + 1) +
        R.D * ((list remX).size + (list remY).size + (list remA).size + (list remB).size + 3 + 1)
          ^ R.k) ∧ Eval [q] selfUniversal.univ r t := by
    intro q hq
    obtain ⟨xi, yi, ai, bi, rfl, h1, h2, h3, h4⟩ := mem_decQueries k remX remY remA remB q hq
    obtain ⟨r, t, ht, run⟩ := hD (.cons xi (.cons yi (.cons ai bi)))
    obtain ⟨t', ht', run'⟩ := selfUniversal.time_le _ _ _ _ run
    refine ⟨r, t', ht'.trans (polynomial_eval_mono _ ?_), run'⟩
    have hsz : (Data.cons xi (.cons yi (.cons ai bi))).size ≤
        (list remX).size + (list remY).size + (list remA).size + (list remB).size + 3 := by
      simp only [size_cons]; omega
    have hk := Nat.mul_le_mul_left R.D (Nat.pow_le_pow_left (Nat.add_le_add_right hsz 1) R.k)
    have he : (encode n : Data).size = esize n := rfl
    simp only [size_cons, he] at ht ⊢
    simp only [size_cons] at hsz hk
    omega
  refine ⟨fun q => if h : q ∈ decQueries (encode D.prog) (encode n) s k remX remY remA remB then
    (key q h).choose else .nil, fun q hq => ?_⟩
  simp only [dif_pos hq]
  obtain ⟨t, ht, run⟩ := (key q hq).choose_spec
  exact ⟨t, ht, run⟩

/-! ## The running time -/

/-- The hypotheses on the dominating number `W`. -/
structure DecDom {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider) (lam tau beta n : ℕ) (R : Budget)
    (W : ℕ) : Prop where
  S_le : R.S ≤ W
  D_le : R.D ≤ W
  lam_le : lam ≤ W
  tau_le : tau ≤ W
  beta_le : beta ≤ W
  n_le : n ≤ W
  sizeS_le : esize S.prog ≤ W
  sizeD_le : esize D.prog ≤ W
  pow_le : 10 ^ R.k ≤ W
  reps_le : Repetition.reps lam tau n ≤ W
  parse_le : Repetition.parseBound lam beta n ≤ W
  dim_le : S.dim n ≤ W

theorem DecDom.one_le {ℓ : ℕ} {S : CL.Sampler ℓ} {D : Decider} {lam tau beta n : ℕ} {R : Budget}
    {W : ℕ} (hW : DecDom S D lam tau beta n R W) : 1 ≤ W :=
  (Nat.one_le_pow _ _ (by norm_num)).trans hW.pow_le

/-- The size of the parameters datum. -/
theorem size_encode_decParams_le {ℓ : ℕ} {S : CL.Sampler ℓ} {D : Decider} {lam tau beta n : ℕ}
    {R : Budget} {W : ℕ} (hW : DecDom S D lam tau beta n R W) :
    (encode ((S.prog, D.prog), lam, tau, beta) : Data).size ≤ 14 * W + 7 := by
  have h1 := hW.sizeS_le
  have h2 := hW.sizeD_le
  have h3 := (esize_nat_le' lam).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hW.lam_le) 1)
  have h4 := (esize_nat_le' tau).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hW.tau_le) 1)
  have h5 := (esize_nat_le' beta).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hW.beta_le) 1)
  simp only [encode_prod, size_cons, esize] at *
  omega

/-- On a malformed input (fewer than three components), the repeated decider rejects at once. -/
theorem decMalformed_time : ∃ c m e, ∀ {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)
    (lam tau beta n : ℕ) (R : Budget) (W : ℕ) (d : Data), DecDom S D lam tau beta n R W →
    (d = .nil ∨ (∃ xD, d = .cons xD .nil) ∨ ∃ xD yD, d = .cons xD (.cons yD .nil)) →
    ∃ r t, t ≤ c * (W + 1) ^ m * (d.size + 1) ^ (e * (R.k + 1)) ∧
      (repDeciderProg S.prog D.prog lam tau beta).Runs (.cons (encode n) d) r t := by
  exact ⟨_, _, _, fun {ℓ} S D lam tau beta n R W d hW hd => by
    obtain ⟨t, ht, run⟩ := repDecCore_runs_malformed selfUniversal.univ (encode S.prog)
      (encode D.prog) (encode lam) (encode tau) (encode beta) (encode n) d hd
    refine ⟨.nil, _, ?_, hardcode_time (repDecCore_wellScoped selfUniversal.closed) run⟩
    have hX : 1 ≤ d.size + 1 := by omega
    have hpar := size_encode_decParams_le hW
    have hdsz : Dom W (d.size + 1) R.k 1 0 1 d.size := Dom.ofLeX hX (by omega)
    have chain := (((Dom.const 10).add hX (Dom.ofAffine (W := W) (X := d.size + 1) (K := R.k)
      (a := 14) (b := 7) hpar)).add hX (((dom_esize' hW.n_le).add hX hdsz).add hX
      (Dom.const 1))).add hX (Dom.const 3)
    rw [encode_decParams] at hpar chain ⊢
    refine (chain.of_le ?_).le
    simp only [size_cons]
    omega⟩

/-- On a well-formed input `(x, y, a, b)` (any four data), the repeated decider halts within
a dominated time. -/
theorem decWellformed_time : ∃ c m e, ∀ {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)
    (lam tau beta n : ℕ) (R : Budget) (W : ℕ) (xD yD aD bD : Data), DecDom S D lam tau beta n R W →
    S.TimeBoundAt n R.S R.k → D.TimeBoundAt n R.D R.k →
    ∃ r t, t ≤ c * (W + 1) ^ m *
        ((Data.cons xD (.cons yD (.cons aD bD))).size + 1) ^ (e * (R.k + 1)) ∧
      (repDeciderProg S.prog D.prog lam tau beta).Runs
        (.cons (encode n) (.cons xD (.cons yD (.cons aD bD)))) r t := by
  obtain ⟨cd, md, ed, hd⟩ := dom_yd
  obtain ⟨cd', md', ed', hd'⟩ := dom_univ_bound cd md ed
  obtain ⟨cP, mP, eP, hP⟩ := dom_prepCost cd' md' ed'
  obtain ⟨cT, mT, eT, hT⟩ := dom_yM
  obtain ⟨cT', mT', eT', hT'⟩ := dom_univ_bound cT mT eT
  exact ⟨_, _, _, fun {ℓ} S D lam tau beta n R W xD yD aD bD hW hS hD => by
    have hX : 1 ≤ (Data.cons xD (.cons yD (.cons aD bD))).size + 1 := by omega
    have h1W : 1 ≤ W := hW.one_le
    have hreps : 2 ^ (tau * (Nat.size lam + Nat.size n)) ≤ W := hW.reps_le
    have hparse : 2 ^ (beta * (Nat.size lam + Nat.size n)) ≤ W := hW.parse_le
    have hdsz : (Data.cons xD (.cons yD (.cons aD bD))).size =
      xD.size + yD.size + aD.size + bD.size + 3 := by simp only [size_cons]; omega
    obtain ⟨td, htd, hdim⟩ := dim_call_time S n R hS
    obtain ⟨t₀, ht₀, hp⟩ := prepProg_runs selfUniversal.closed (encode S.prog) (encode D.prog)
      lam tau beta n (S.dim n) xD yD aD bD hdim
    have hdomtd := (hd' W _ R.k hX (by omega)
      (hd W _ R.k hX hW.sizeS_le hW.n_le hW.S_le hW.pow_le)).of_le htd
    have hdomP := hP W _ R.k (sP := encode S.prog) (dP := encode D.prog) (xD := xD) (yD := yD)
      (aD := aD) (bD := bD) hX h1W hdomtd
      hW.sizeS_le hW.sizeD_le hW.lam_le hW.tau_le hW.beta_le hW.n_le hW.dim_le hreps
      hparse (by omega)
    have hpar := size_encode_decParams_le hW
    have hdomPar : Dom W ((Data.cons xD (.cons yD (.cons aD bD))).size + 1) R.k (14 + 7) 1 0
        (encode ((S.prog, D.prog), lam, tau, beta) : Data).size :=
      Dom.ofAffine hpar
    have hsX : Dom W _ R.k 1 0 1 xD.size := Dom.ofLeX hX (by omega)
    have hsY : Dom W _ R.k 1 0 1 yD.size := Dom.ofLeX hX (by omega)
    have hsA : Dom W _ R.k 1 0 1 aD.size := Dom.ofLeX hX (by omega)
    have hsB : Dom W _ R.k 1 0 1 bD.size := Dom.ofLeX hX (by omega)
    -- the sizes of the raw components of the input
    have hsum := (((((((((Dom.ofLeW (v := (encode S.prog : Data).size) hW.sizeS_le).add hX
      (Dom.ofLeW (v := (encode D.prog : Data).size) hW.sizeD_le)).add hX
      (dom_esize' hW.lam_le)).add hX (dom_esize' hW.tau_le)).add hX (dom_esize' hW.beta_le)).add hX
      (dom_esize' hW.n_le)).add hX hsX).add hX hsY).add hX hsA).add hX hsB
    have hin := ((dom_esize' hW.n_le).add hX ((((hsX.add hX hsY).add hX hsA).add hX hsB).add hX
      (Dom.const 3))).add hX (Dom.const 1)
    -- the lists of the loop's state
    have hlx : (list ((bitsOf (toList xD)).map ofBool)).size ≤ xD.size := by
      rw [← encode_bitStr_eq_list]; exact size_encode_bitsOf_le xD
    have hly : (list ((bitsOf (toList yD)).map ofBool)).size ≤ yD.size := by
      rw [← encode_bitStr_eq_list]; exact size_encode_bitsOf_le yD
    have hla : (list (toList (parse (bitsOf (toList aD))))).size ≤ aD.size := by
      rw [list_toList]; exact size_parse_bitsOf_le aD
    have hlb : (list (toList (parse (bitsOf (toList bD))))).size ≤ bD.size := by
      rw [list_toList]; exact size_parse_bitsOf_le bD
    -- domination of the loop's budget
    have hM : (list ((bitsOf (toList xD)).map ofBool)).size +
        (list ((bitsOf (toList yD)).map ofBool)).size +
        (list (toList (parse (bitsOf (toList aD))))).size +
        (list (toList (parse (bitsOf (toList bD))))).size + 3 + 1 ≤
        (Data.cons xD (.cons yD (.cons aD bD))).size + 1 := by rw [hdsz]; omega
    have hdomTu := hT' W ((Data.cons xD (.cons yD (.cons aD bD))).size + 1) R.k hX (by omega)
      (hT W ((Data.cons xD (.cons yD (.cons aD bD))).size + 1) R.k hX hW.sizeD_le hW.n_le hW.D_le hM)
    have hctx : Dom W ((Data.cons xD (.cons yD (.cons aD bD))).size + 1) R.k
        ((1 + (4 + 1)) + (2 + 1) + (2 + 1) + 3) 1 0
        (decCtx (encode D.prog) (encode n) (S.dim n)
          (2 ^ (beta * (Nat.size lam + Nat.size n)))).size := by
      refine ((((Dom.ofLeW (v := (encode D.prog : Data).size) hW.sizeD_le).add hX
        (dom_esize' hW.n_le)).add hX
        (Dom.ofAffine (a := 2) (b := 1) (v := (ofNat (S.dim n)).size)
          (by rw [size_ofNat]; have := hW.dim_le; omega))).add hX
        (Dom.ofAffine (a := 2) (b := 1) (v := (ofNat (2 ^ (beta * (Nat.size lam + Nat.size n)))).size)
          (by rw [size_ofNat]; omega))).add hX
        (Dom.const 3) |>.of_le ?_ |>.mono hX ?_ ?_ ?_
      · simp only [decCtx, size_cons, size_ofNat]; omega
      · norm_num
      · norm_num
      · norm_num
    have hk : Dom W ((Data.cons xD (.cons yD (.cons aD bD))).size + 1) R.k (2 + 1) 1 0
        (ofNat (2 ^ (tau * (Nat.size lam + Nat.size n)))).size :=
      Dom.ofAffine (a := 2) (b := 1) (by rw [size_ofNat]; omega)
    have hZ := (((((((Dom.ofLeW hW.dim_le).add hX
      (Dom.ofLeW (v := 2 ^ (beta * (Nat.size lam + Nat.size n))) hparse)).add hX
      (hsX.of_le hlx)).add hX (hsY.of_le hly)).add hX (hsA.of_le hla)).add hX
      (hsB.of_le hlb)).add hX hctx).add hX hk |>.add hX (Dom.const 10)
    have hiter := ((Dom.const 40).mul ((hZ.add hX (Dom.const 30)).pow 2)).add hX hdomTu
    have hloop := ((Dom.ofLeW (v := 2 ^ (tau * (Nat.size lam + Nat.size n))) hreps).add hX
      (Dom.const 1)).mul hiter
    -- the size of the loop's state
    have hst := ((((((hk.add hX (hsX.of_le hlx)).add hX (hsY.of_le hly)).add hX
      (hsA.of_le hla)).add hX (hsB.of_le hlb)).add hX hctx).add hX (Dom.const 5))
    -- the whole budget, shared by both branches
    have chain := ((((((hdomP.add hX hloop).add hX hst).add hX (Dom.const 4)).add hX
      ((Dom.const 2).mul hsum)).add hX (Dom.const 40)).add hX hdomPar).add hX hin |>.add hX
      (Dom.const 3)
    by_cases hok : prepOk lam tau n (S.dim n) (bitsOf (toList xD)) (bitsOf (toList yD))
        (bitsOf (toList aD)) (bitsOf (toList bD)) = true
    · rw [prepResult, if_pos hok, prepState_eq] at hp
      obtain ⟨fq, hfq⟩ := loop_calls_time D n R hD (S.dim n)
        (2 ^ (tau * (Nat.size lam + Nat.size n))) ((bitsOf (toList xD)).map ofBool)
        ((bitsOf (toList yD)).map ofBool) (toList (parse (bitsOf (toList aD))))
        (toList (parse (bitsOf (toList bD))))
      obtain ⟨r, t₁, ht₁, hl⟩ := coordLoop_runs_bounded selfUniversal.closed (encode D.prog)
        (encode n) (S.dim n) (2 ^ (beta * (Nat.size lam + Nat.size n))) fq _ _
        (2 ^ (tau * (Nat.size lam + Nat.size n))) ((bitsOf (toList xD)).map ofBool)
        ((bitsOf (toList yD)).map ofBool) (toList (parse (bitsOf (toList aD))))
        (toList (parse (bitsOf (toList bD)))) [] hfq le_rfl
      have hmain := decMain_runs_state selfUniversal.closed _ _ _ hp hl
      have hcore := repDecCore_runs selfUniversal.closed (encode S.prog) (encode D.prog)
        (encode lam) (encode tau) (encode beta) (encode n) xD yD aD bD hmain
      refine ⟨r, _, ?_, hardcode_time (repDecCore_wellScoped selfUniversal.closed) hcore⟩
      unfold coordIter at ht₁
      refine (chain.of_le ?_).le
      simp only [size_cons, size_ofNat] at ht₀ ht₁ ⊢
      omega
    · rw [prepResult, if_neg hok] at hp
      have hmain := decMain_runs_nil _ hp
      have hcore := repDecCore_runs selfUniversal.closed (encode S.prog) (encode D.prog)
        (encode lam) (encode tau) (encode beta) (encode n) xD yD aD bD hmain
      refine ⟨.nil, _, ?_, hardcode_time (repDecCore_wellScoped selfUniversal.closed) hcore⟩
      refine (chain.of_le ?_).le
      simp only [size_cons, size_ofNat] at ht₀ ⊢
      omega⟩

/-- **The running time of the repeated decider**: constants `c, m, e` uniform in everything
such that, whenever `W` dominates the parameters at `n` and the input sampler and decider run
within `R.S (|d| + 1)^{R.k}` and `R.D (|d| + 1)^{R.k}` there, the repeated decider runs within
`c (W + 1)^m (|d| + 1)^{e (R.k + 1)}`. -/
theorem repDecider_timeBound : ∃ c m e, ∀ {ℓ : ℕ} (S : CL.Sampler ℓ) (D : Decider)
    (lam tau beta n : ℕ) (R : Budget) (W : ℕ), DecDom S D lam tau beta n R W →
    S.TimeBoundAt n R.S R.k → D.TimeBoundAt n R.D R.k →
    (repDecider S.prog D.prog lam tau beta).TimeBoundAt n (c * (W + 1) ^ m) (e * (R.k + 1)) := by
  obtain ⟨c₁, m₁, e₁, h₁⟩ := decMalformed_time
  obtain ⟨c₂, m₂, e₂, h₂⟩ := decWellformed_time
  refine ⟨c₁ + c₂, max m₁ m₂, max e₁ e₂, fun {ℓ} S D lam tau beta n R W hW hS hD d => ?_⟩
  have hX : 1 ≤ d.size + 1 := by omega
  rcases d with _ | ⟨xD, _ | ⟨yD, _ | ⟨aD, bD⟩⟩⟩
  · obtain ⟨r, t, ht, run⟩ := h₁ S D lam tau beta n R W .nil hW (Or.inl rfl)
    exact ⟨r, t, (Dom.mono hX ht (by omega) (le_max_left _ _) (le_max_left _ _)).le, run⟩
  · obtain ⟨r, t, ht, run⟩ := h₁ S D lam tau beta n R W _ hW (Or.inr (Or.inl ⟨xD, rfl⟩))
    exact ⟨r, t, (Dom.mono hX ht (by omega) (le_max_left _ _) (le_max_left _ _)).le, run⟩
  · obtain ⟨r, t, ht, run⟩ := h₁ S D lam tau beta n R W _ hW (Or.inr (Or.inr ⟨xD, yD, rfl⟩))
    exact ⟨r, t, (Dom.mono hX ht (by omega) (le_max_left _ _) (le_max_left _ _)).le, run⟩
  · obtain ⟨r, t, ht, run⟩ := h₂ S D lam tau beta n R W xD yD aD bD hW hS hD
    exact ⟨r, t, (Dom.mono hX ht (by omega) (le_max_right _ _) (le_max_right _ _)).le, run⟩

end MIPRE.Repeat

end


