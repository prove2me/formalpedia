-- Prove2me | Definitions.hex_d7.hex_d0.Def_YuQ9_E810b
-- name    : YuQ9_E810b
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T02:32:37.438229+00:00
-- url     : https://prove2.me/theorems/d7d0e0b3-fed6-5c78-9268-7ee211af4801
-- title:
--   YuQ9.E810b: the exponential Descartes rule of signs and the real-q reductions (Descartes + SortHull, abs-notation rewritten)
-- statement:
--   The two reduction files of upstream browse/YuQ9/Reduction/Descartes.lean (1431 lines) and browse/YuQ9/Reduction/SortHull.lean (466 lines), combined into one card, with the paired absolute-value notation rewritten as bare (abs ...). It proves the exponential Descartes rule of signs with multiplicities and its application to Delta(q) = E[S_q(T_rho f)] - S_q(rho) for balanced Boolean non-dictator f, the sign-reflection symmetry rho < 0 -> (abs rho), the endpoint cases N = 0, N = 1, rho = 0 and (abs rho) = 1, and the coordinate monotone rearrangement via QStab.Compression.compression_general, together with the convex-hull bounded lifts hull_concave_ineq, hull_concave_strict, hull_convex_ineq and hull_convex_strict and the master reduction stageH1H2_of_monotoneQ9Strict. The import header is the measured minimum: Definitions.Def_YuQ9_SpecLite and Definitions.Def_YuQ9_SpecSanityLite replace the 118 KB Def_YuQ9_E798 and the 57 KB Def_YuQ9_E804; Definitions.Def_YuHalf_Spec supplies YuHalf.Spec.*; Definitions.Def_QStab_Fourier_Basic supplies the QStab vocabulary; Definitions.Def_YuQ9_E805b and Definitions.Def_YuQ9_E805a_lite supply the fourteen YuQ9.Bridge lemmas the body rewrites against; Definitions.Def_QStab_Stage1_Compression and Definitions.Def_QStab_Stage1_Hull supply QStab.Compression.compression_general and the five QStab.Hull.* names. Full Mathlib arrives transitively through Definitions.Def_QStab_Spec. The measured closure is twelve cards and 358 identifiers with one benign diamond (QStab.IsDictator) and zero unresolved references.

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_ad.hex_2c.Def_YuQ9_SpecLite
import Definitions.hex_f2.hex_e9.Def_YuQ9_SpecSanityLite
import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_af.hex_54.Def_YuQ9_E805b
import Definitions.hex_99.hex_1d.Def_YuQ9_E805a_lite
import Definitions.hex_d2.hex_f3.Def_QStab_Stage1_Compression
import Definitions.hex_76.hex_c3.Def_QStab_Stage1_Hull
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Reduction.Descartes`: Exponential Descartes Rule of Signs & Real-`q` Reductions

Proves from Mathlib calculus (Rolle's theorem + Laguerre shift-at-sign-change induction):

1. **Exponential Descartes Rule of Signs with Multiplicities (`exp_descartes`):**
   For any nonempty finite exponential sum `F(x) = ∑_{(c, a) ∈ L} c · exp(a x)` with strictly
   increasing exponents and nonzero coefficients, any strictly increasing witness of real zeros with
   multiplicities satisfies `totalMult rs ≤ signChanges (L.map Prod.fst)`.
2. **Application to `Δ(q) := E[S_q(T_ρ f)] - S_q(ρ)`** for any balanced Boolean non-dictator `f`
   and `ρ ∈ (0, 1)`:
   - Merges coincident positive bases into a valid exponential list with at most `2` negative
     coefficients (`u_± = (1 ± ρ)/2`), hence at most `4` sign changes (`signChanges ≤ 4`).
   - Combines with `YuHalf` (`Δ(1/2) > 0`), `Δ(0) = Δ(1) = 0`, `Δ(2) < 0`, and asymptotics as
     `q → ±∞` (when `max_x (abs (T_ρ f(x))) > ρ`; otherwise pointwise monotonicity gives every strict
     inequality directly) to prove:
     * **Strict `q ∈ [1/2, 1)`** (`delta_pos_Ico_half_one`): `S_q(ρ) < E[S_q(T_ρ f)]`.
     * **Strict Balanced Courtade–Kumar (`q = 1`)** (`ck_strict_boolean`):
       `h_2((1 + ρ)/2) < E[h_2((1 + T_ρ f)/2)]`.
     * **Strict `q ∈ (1, 2]`** (`delta_neg_Ioc_one_two`): `E[S_q(T_ρ f)] < S_q(ρ)`.
     * **`q = 9` endpoint-to-interval reductions** (`delta_neg_Ioc_one_nine_of_nine_neg` and
       `delta_nonpos_Icc_one_nine_of_nine_nonpos`): `Δ(9) < 0 ⟹ Δ(q) < 0` on `(1, 9]` and
       `Δ(9) ≤ 0 ⟹ Δ(q) ≤ 0` on `[1, 9]`.
-/

namespace YuQ9.Reduction.Descartes

open YuQ9.Spec
open YuQ9.SpecSanity
open YuQ9.Bridge
open Filter Topology

/-! ## Part 1: Exponential Sums, Smoothness, and Sign Changes -/

/-- Finite exponential sum `∑_{(c, a) ∈ L} c · exp(a · x)`. -/
noncomputable def expSum (L : List (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (L.map fun p => p.1 * Real.exp (p.2 * x)).sum

/-- Valid exponential list: all coefficients nonzero and exponents strictly increasing. -/
def ValidExpList (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, p.1 ≠ 0) ∧ (L.map Prod.snd).Pairwise (· < ·)

/-- Number of strict sign changes in a list of real numbers. -/
noncomputable def signChanges : List ℝ → ℕ
  | [] => 0
  | [_] => 0
  | c₁ :: c₂ :: rest => (if c₁ * c₂ < 0 then 1 else 0) + signChanges (c₂ :: rest)

/-- `F` has iterated derivatives of all orders on `ℝ`. -/
def Smooth (F : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, Differentiable ℝ (deriv^[k] F)

/-- A root-multiplicity witness for `F`: strictly increasing points `(r, m)` with `m ≥ 1` and
`F^{(k)}(r) = 0` for all `k < m`. -/
def RootWitness (F : ℝ → ℝ) (rs : List (ℝ × ℕ)) : Prop :=
  (rs.map Prod.fst).Pairwise (· < ·) ∧
    ∀ p ∈ rs, 1 ≤ p.2 ∧ ∀ k < p.2, deriv^[k] F p.1 = 0

/-- Total multiplicity of a root witness. -/
def totalMult (rs : List (ℝ × ℕ)) : ℕ :=
  (rs.map Prod.snd).sum

/-! ### Derivatives and Smoothness of `expSum` -/

lemma expSum_nil (x : ℝ) : expSum [] x = 0 := rfl

lemma expSum_cons (p : ℝ × ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    expSum (p :: L) x = p.1 * Real.exp (p.2 * x) + expSum L x := rfl

lemma hasDerivAt_expSum (L : List (ℝ × ℝ)) (x : ℝ) :
    HasDerivAt (expSum L) (expSum (L.map fun p => (p.1 * p.2, p.2)) x) x := by
  induction L with
  | nil =>
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  | cons p L ih =>
    have hlin : HasDerivAt (fun t : ℝ => p.2 * t) p.2 x := by
      simpa using (hasDerivAt_id x).const_mul p.2
    have hterm : HasDerivAt (fun t => p.1 * Real.exp (p.2 * t))
        ((p.1 * p.2) * Real.exp (p.2 * x)) x :=
      (hlin.exp.const_mul p.1).congr_deriv (by ring)
    have hsum : HasDerivAt (fun t => p.1 * Real.exp (p.2 * t) + expSum L t)
        ((p.1 * p.2) * Real.exp (p.2 * x) + expSum (L.map fun p => (p.1 * p.2, p.2)) x) x :=
      hterm.add ih
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma differentiable_expSum (L : List (ℝ × ℝ)) : Differentiable ℝ (expSum L) :=
  fun x => (hasDerivAt_expSum L x).differentiableAt

lemma deriv_expSum (L : List (ℝ × ℝ)) :
    deriv (expSum L) = expSum (L.map fun p => (p.1 * p.2, p.2)) := by
  funext x
  exact (hasDerivAt_expSum L x).deriv

lemma smooth_expSum (L : List (ℝ × ℝ)) : Smooth (expSum L) := by
  intro k
  induction k generalizing L with
  | zero => exact differentiable_expSum L
  | succ k ih =>
    rw [Function.iterate_succ_apply, deriv_expSum]
    exact ih _

lemma exp_mul_expSum (b : ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    Real.exp (b * x) * expSum L x = expSum (L.map fun p => (p.1, p.2 + b)) x := by
  induction L with
  | nil => simp [expSum]
  | cons p L ih =>
    simp only [expSum_cons, List.map_cons, mul_add, ih]
    congr 1
    rw [show p.1 * Real.exp ((p.2 + b) * x) = p.1 * (Real.exp (p.2 * x) * Real.exp (b * x)) by
      rw [add_mul, Real.exp_add]]
    ring

lemma smooth_deriv {F : ℝ → ℝ} (hF : Smooth F) : Smooth (deriv F) := by
  intro k
  rw [← Function.iterate_succ_apply]
  exact hF (k + 1)

lemma smooth_add {F G : ℝ → ℝ} (hF : Smooth F) (hG : Smooth G) :
    Smooth (fun x => F x + G x) ∧
      ∀ k x, deriv^[k] (fun t => F t + G t) x = deriv^[k] F x + deriv^[k] G x := by
  have heq : ∀ k, deriv^[k] (fun t => F t + G t) = fun x => deriv^[k] F x + deriv^[k] G x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact deriv_add (hF k x) (hG k x)
  refine ⟨fun k => ?_, fun k x => congrFun (heq k) x⟩
  rw [heq k]
  exact (hF k).add (hG k)

lemma smooth_const_mul {F : ℝ → ℝ} (c : ℝ) (hF : Smooth F) :
    Smooth (fun x => c * F x) ∧
      ∀ k x, deriv^[k] (fun t => c * F t) x = c * deriv^[k] F x := by
  have heq : ∀ k, deriv^[k] (fun t => c * F t) = fun x => c * deriv^[k] F x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      rw [Function.iterate_succ_apply']
      exact deriv_const_mul c (hF k x)
  refine ⟨fun k => ?_, fun k x => congrFun (heq k) x⟩
  rw [heq k]
  exact (hF k).const_mul c

/-- Multiplying a smooth function by `exp(c x)` preserves vanishing of the first `m` derivatives. -/
lemma iterDeriv_exp_mul_eq_zero :
    ∀ (m : ℕ) (F : ℝ → ℝ) (c r : ℝ), Smooth F →
      (∀ k < m, deriv^[k] F r = 0) →
      ∀ k < m, deriv^[k] (fun x => Real.exp (c * x) * F x) r = 0 := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ m ih =>
    intro F c r hF hzero k hk
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have h0 : F r = 0 := hzero 0 (Nat.zero_lt_succ m)
      rw [h0, mul_zero]
    | succ k =>
      rw [Function.iterate_succ_apply]
      have hderivG : deriv (fun x => Real.exp (c * x) * F x) =
          fun x => Real.exp (c * x) * (c * F x + deriv F x) := by
        funext x
        have he : HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * x)) x := by
          have hlin : HasDerivAt (fun t : ℝ => c * t) c x := by
            simpa using (hasDerivAt_id x).const_mul c
          exact hlin.exp.congr_deriv (by ring)
        have hf : HasDerivAt F (deriv F x) x := (hF 0 x).hasDerivAt
        have hmul : HasDerivAt (fun t => Real.exp (c * t) * F t)
            (c * Real.exp (c * x) * F x + Real.exp (c * x) * deriv F x) x := he.mul hf
        rw [hmul.deriv]
        ring
      rw [hderivG]
      let F₁ : ℝ → ℝ := fun x => c * F x + deriv F x
      have hcm := smooth_const_mul c hF
      have hadd := smooth_add hcm.1 (smooth_deriv hF)
      have hzero₁ : ∀ j < m, deriv^[j] F₁ r = 0 := by
        intro j hj
        rw [hadd.2 j r, hcm.2 j r, ← Function.iterate_succ_apply]
        rw [hzero j (by omega), hzero (j + 1) (by omega)]
        ring
      exact ih F₁ c r hadd.1 hzero₁ k (by omega)

/-! ### Sign Changes Combinatorics -/

lemma sameSign_of_signChanges_zero :
    ∀ (cs : List ℝ), (∀ c ∈ cs, c ≠ 0) → signChanges cs = 0 →
      (∀ c ∈ cs, 0 < c) ∨ (∀ c ∈ cs, c < 0) := by
  intro cs
  induction cs with
  | nil => intro _ _; left; intro _ h; simp at h
  | cons c rest ih =>
    cases rest with
    | nil =>
      intro hne _
      rcases lt_or_gt_of_ne (hne c (List.mem_cons_self ..)) with hlt | hgt
      · right; intro x hx; rw [List.mem_singleton.mp hx]; exact hlt
      · left; intro x hx; rw [List.mem_singleton.mp hx]; exact hgt
    | cons c₂ tail =>
      intro hne hsc
      simp only [signChanges] at hsc
      have hprod : ¬ c * c₂ < 0 := by
        intro hlt; simp [hlt] at hsc
      have hsc' : signChanges (c₂ :: tail) = 0 := by
        simp [hprod] at hsc; exact hsc
      have hne' : ∀ x ∈ c₂ :: tail, x ≠ 0 := fun x hx => hne x (List.mem_cons_of_mem c hx)
      have hc0 : c ≠ 0 := hne c (List.mem_cons_self ..)
      rcases ih hne' hsc' with hpos | hneg
      · left
        have hc₂pos : 0 < c₂ := hpos c₂ (List.mem_cons_self ..)
        have hcpos : 0 < c := by
          rcases lt_or_gt_of_ne hc0 with hlt | hgt
          · exact absurd (mul_neg_of_neg_of_pos hlt hc₂pos) hprod
          · exact hgt
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcpos
        · exact hpos x hx'
      · right
        have hc₂neg : c₂ < 0 := hneg c₂ (List.mem_cons_self ..)
        have hcneg : c < 0 := by
          rcases lt_or_gt_of_ne hc0 with hlt | hgt
          · exact hlt
          · exact absurd (mul_neg_of_pos_of_neg hgt hc₂neg) hprod
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hcneg
        · exact hneg x hx'

lemma expSum_pos_of_pos {L : List (ℝ × ℝ)} (hne : L ≠ []) (hpos : ∀ p ∈ L, 0 < p.1) (x : ℝ) :
    0 < expSum L x := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p L ih =>
    rw [expSum_cons]
    have hp : 0 < p.1 * Real.exp (p.2 * x) :=
      mul_pos (hpos p (List.mem_cons_self ..)) (Real.exp_pos _)
    cases L with
    | nil => simpa [expSum] using hp
    | cons q tail =>
      have htail : 0 < expSum (q :: tail) x :=
        ih (List.cons_ne_nil _ _) (fun r hr => hpos r (List.mem_cons_of_mem p hr))
      linarith

lemma expSum_neg_of_neg {L : List (ℝ × ℝ)} (hne : L ≠ []) (hneg : ∀ p ∈ L, p.1 < 0) (x : ℝ) :
    expSum L x < 0 := by
  induction L with
  | nil => exact absurd rfl hne
  | cons p L ih =>
    rw [expSum_cons]
    have hp : p.1 * Real.exp (p.2 * x) < 0 :=
      mul_neg_of_neg_of_pos (hneg p (List.mem_cons_self ..)) (Real.exp_pos _)
    cases L with
    | nil => simpa [expSum] using hp
    | cons q tail =>
      have htail : expSum (q :: tail) x < 0 :=
        ih (List.cons_ne_nil _ _) (fun r hr => hneg r (List.mem_cons_of_mem p hr))
      linarith

lemma expSum_ne_zero_of_signChanges_zero {L : List (ℝ × ℝ)} (hV : ValidExpList L)
    (hne : L ≠ []) (hsc : signChanges (L.map Prod.fst) = 0) (x : ℝ) :
    expSum L x ≠ 0 := by
  have hne_cs : ∀ c ∈ L.map Prod.fst, c ≠ 0 := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact hV.1 p hp
  rcases sameSign_of_signChanges_zero (L.map Prod.fst) hne_cs hsc with hpos | hneg
  · exact (expSum_pos_of_pos hne (fun p hp => hpos p.1 (List.mem_map_of_mem hp)) x).ne'
  · exact (expSum_neg_of_neg hne (fun p hp => hneg p.1 (List.mem_map_of_mem hp)) x).ne

lemma exists_signChange_split :
    ∀ (L : List (ℝ × ℝ)), 0 < signChanges (L.map Prod.fst) →
      ∃ L₁ p₁ p₂ L₂, L = L₁ ++ p₁ :: p₂ :: L₂ ∧ p₁.1 * p₂.1 < 0 := by
  intro L
  induction L with
  | nil => intro h; simp [signChanges] at h
  | cons p₁ rest ih =>
    cases rest with
    | nil => intro h; simp [signChanges] at h
    | cons p₂ tail =>
      intro h
      simp only [List.map_cons, signChanges] at h
      by_cases hlt : p₁.1 * p₂.1 < 0
      · exact ⟨[], p₁, p₂, tail, rfl, hlt⟩
      · simp only [hlt, ↓reduceIte, zero_add] at h
        obtain ⟨L₁, q₁, q₂, L₂, heq, hq⟩ := ih h
        exact ⟨p₁ :: L₁, q₁, q₂, L₂, by simp [heq], hq⟩

lemma signChanges_append (a₁ : List ℝ) (x y : ℝ) (a₂ : List ℝ) :
    signChanges (a₁ ++ x :: y :: a₂) =
      signChanges (a₁ ++ [x]) + (if x * y < 0 then 1 else 0) + signChanges (y :: a₂) := by
  induction a₁ with
  | nil => simp [signChanges]
  | cons z rest ih =>
    cases rest with
    | nil =>
      simp [signChanges]
      omega
    | cons w rest' =>
      simp only [List.cons_append, signChanges] at ih ⊢
      omega

lemma signChanges_map_pos :
    ∀ (ws : List (ℝ × ℝ)), (∀ p ∈ ws, 0 < p.2) →
      signChanges (ws.map fun p => p.1 * p.2) = signChanges (ws.map Prod.fst) := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons p rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons q tail =>
      intro hpos
      have hp : 0 < p.2 := hpos p (List.mem_cons_self ..)
      have hq : 0 < q.2 := hpos q (List.mem_cons_of_mem p (List.mem_cons_self ..))
      have hiff : (p.1 * p.2) * (q.1 * q.2) < 0 ↔ p.1 * q.1 < 0 := by
        have hpos_prod : 0 < p.2 * q.2 := mul_pos hp hq
        rw [show (p.1 * p.2) * (q.1 * q.2) = (p.1 * q.1) * (p.2 * q.2) by ring]
        constructor <;> intro h <;> nlinarith
      simp only [List.map_cons, signChanges, hiff]
      congr 1
      exact ih (fun r hr => hpos r (List.mem_cons_of_mem p hr))

lemma signChanges_map_neg :
    ∀ (ws : List (ℝ × ℝ)), (∀ p ∈ ws, p.2 < 0) →
      signChanges (ws.map fun p => p.1 * p.2) = signChanges (ws.map Prod.fst) := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons p rest ih =>
    cases rest with
    | nil => intro _; rfl
    | cons q tail =>
      intro hneg
      have hp : p.2 < 0 := hneg p (List.mem_cons_self ..)
      have hq : q.2 < 0 := hneg q (List.mem_cons_of_mem p (List.mem_cons_self ..))
      have hiff : (p.1 * p.2) * (q.1 * q.2) < 0 ↔ p.1 * q.1 < 0 := by
        have hpos_prod : 0 < p.2 * q.2 := mul_pos_of_neg_of_neg hp hq
        rw [show (p.1 * p.2) * (q.1 * q.2) = (p.1 * q.1) * (p.2 * q.2) by ring]
        constructor <;> intro h <;> nlinarith
      simp only [List.map_cons, signChanges, hiff]
      congr 1
      exact ih (fun r hr => hneg r (List.mem_cons_of_mem p hr))

lemma signChanges_shift {L L₁ L₂ : List (ℝ × ℝ)} {p₁ p₂ : ℝ × ℝ}
    (hV : ValidExpList L) (hsplit : L = L₁ ++ p₁ :: p₂ :: L₂) (hchg : p₁.1 * p₂.1 < 0) :
    let b := (p₁.2 + p₂.2) / 2
    let L' := L.map fun p => (p.1 * (p.2 - b), p.2 - b)
    ValidExpList L' ∧ L' ≠ [] ∧
      signChanges (L'.map Prod.fst) + 1 = signChanges (L.map Prod.fst) := by
  intro b L'
  have hpw := hV.2
  rw [hsplit, List.map_append, List.map_cons, List.map_cons] at hpw
  have hpw_app := List.pairwise_append.mp hpw
  have hp1_lt_p2 : p₁.2 < p₂.2 := (List.pairwise_cons.mp hpw_app.2.1).1 p₂.2 (List.mem_cons_self ..)
  have hleft_lt : ∀ p ∈ L₁ ++ [p₁], p.2 < b := by
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp1
    · have hlt := hpw_app.2.2 p.2 (List.mem_map_of_mem hp1) p₁.2 (List.mem_cons_self ..)
      dsimp [b]; linarith
    · rw [List.mem_singleton.mp hp1]
      dsimp [b]; linarith
  have hright_gt : ∀ p ∈ p₂ :: L₂, b < p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp2
    · dsimp [b]; linarith
    · have hpw2 := List.pairwise_cons.mp (List.pairwise_cons.mp hpw_app.2.1).2
      have hlt := hpw2.1 p.2 (List.mem_map_of_mem hp2)
      dsimp [b]; linarith
  have hne_b : ∀ p ∈ L, p.2 - b ≠ 0 := by
    intro p hp
    rw [hsplit] at hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · linarith [hleft_lt p (List.mem_append_left [p₁] hp1)]
    · rcases List.mem_cons.mp hp2 with hp1' | hp3
      · rw [hp1']
        linarith [hleft_lt p₁ (List.mem_append_right L₁ (List.mem_singleton_self p₁))]
      · linarith [hright_gt p hp3]
  have hV' : ValidExpList L' := by
    constructor
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact mul_ne_zero (hV.1 p hp) (hne_b p hp)
    · have hmap : L'.map Prod.snd = (L.map Prod.snd).map (fun a => a - b) := by
        simp [L', List.map_map, Function.comp_def]
      rw [hmap]
      exact hV.2.map _ (fun x y hxy => by linarith)
  have hne' : L' ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [L', hsplit] at this
  have hsc : signChanges (L'.map Prod.fst) + 1 = signChanges (L.map Prod.fst) := by
    have hL_fst : L.map Prod.fst = (L₁.map Prod.fst) ++ p₁.1 :: p₂.1 :: (L₂.map Prod.fst) := by
      simp [hsplit]
    have hL'_fst : L'.map Prod.fst =
        ((L₁.map fun p => p.1 * (p.2 - b)) ++
          (p₁.1 * (p₁.2 - b)) :: (p₂.1 * (p₂.2 - b)) :: (L₂.map fun p => p.1 * (p.2 - b))) := by
      simp [L', hsplit, List.map_map, Function.comp_def]
    rw [hL_fst, hL'_fst, signChanges_append, signChanges_append]
    have hleft_eq : signChanges ((L₁.map fun p => p.1 * (p.2 - b)) ++ [p₁.1 * (p₁.2 - b)]) =
        signChanges (L₁.map Prod.fst ++ [p₁.1]) := by
      have h1 : (L₁.map fun p => p.1 * (p.2 - b)) ++ [p₁.1 * (p₁.2 - b)] =
          ((L₁ ++ [p₁]).map fun p => (p.1, p.2 - b)).map fun q => q.1 * q.2 := by
        simp [List.map_map, Function.comp_def]
      have h2 : L₁.map Prod.fst ++ [p₁.1] =
          ((L₁ ++ [p₁]).map fun p => (p.1, p.2 - b)).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2]
      refine signChanges_map_neg _ ?_
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      linarith [hleft_lt p hp]
    have hright_eq : signChanges ((p₂.1 * (p₂.2 - b)) :: (L₂.map fun p => p.1 * (p.2 - b))) =
        signChanges (p₂.1 :: L₂.map Prod.fst) := by
      have h1 : (p₂.1 * (p₂.2 - b)) :: (L₂.map fun p => p.1 * (p.2 - b)) =
          ((p₂ :: L₂).map fun p => (p.1, p.2 - b)).map fun q => q.1 * q.2 := by
        simp [List.map_map, Function.comp_def]
      have h2 : p₂.1 :: L₂.map Prod.fst =
          ((p₂ :: L₂).map fun p => (p.1, p.2 - b)).map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [h1, h2]
      refine signChanges_map_pos _ ?_
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      linarith [hright_gt p hp]
    have hmid_pos : ¬ (p₁.1 * (p₁.2 - b)) * (p₂.1 * (p₂.2 - b)) < 0 := by
      have h1 : p₁.2 - b < 0 := by dsimp [b]; linarith
      have h2 : 0 < p₂.2 - b := by dsimp [b]; linarith
      have hprod : (p₁.1 * (p₁.2 - b)) * (p₂.1 * (p₂.2 - b)) =
          (p₁.1 * p₂.1) * ((p₁.2 - b) * (p₂.2 - b)) := by ring
      rw [hprod]
      exact not_lt.mpr (mul_pos_of_neg_of_neg hchg (mul_neg_of_neg_of_pos h1 h2)).le
    rw [hleft_eq, hright_eq, if_neg hmid_pos, if_pos hchg]
    omega
  exact ⟨hV', hne', hsc⟩

/-- Bound on sign changes by twice the number of negative entries (for nonzero real lists). -/
lemma signChanges_le_two_mul_countNeg_aux :
    ∀ (cs : List ℝ), (∀ c ∈ cs, c ≠ 0) →
      match cs with
      | [] => True
      | c :: _ =>
        (c < 0 → signChanges cs + 1 ≤ 2 * cs.countP (fun x => decide (x < 0))) ∧
        (0 < c → signChanges cs ≤ 2 * cs.countP (fun x => decide (x < 0))) := by
  intro cs
  induction cs with
  | nil => intro _; trivial
  | cons c₁ rest ih =>
    intro hne
    cases rest with
    | nil =>
      constructor
      · intro hlt; simp [signChanges, hlt]
      · intro hgt; simp [signChanges, not_lt.mpr hgt.le]
    | cons c₂ tail =>
      have hne' : ∀ c ∈ c₂ :: tail, c ≠ 0 := fun c hc => hne c (List.mem_cons_of_mem c₁ hc)
      have ih' := ih hne'
      have hc₂ : c₂ ≠ 0 := hne c₂ (List.mem_cons_of_mem c₁ (List.mem_cons_self ..))
      constructor
      · intro hc₁
        rw [signChanges, List.countP_cons]
        simp only [decide_eq_true_eq, hc₁, ↓reduceIte]
        rcases lt_or_gt_of_ne hc₂ with hc₂lt | hc₂gt
        · have hprod : ¬ c₁ * c₂ < 0 := not_lt.mpr (mul_pos_of_neg_of_neg hc₁ hc₂lt).le
          rw [if_neg hprod]
          have := ih'.1 hc₂lt
          omega
        · have hprod : c₁ * c₂ < 0 := mul_neg_of_neg_of_pos hc₁ hc₂gt
          rw [if_pos hprod]
          have := ih'.2 hc₂gt
          omega
      · intro hc₁
        rw [signChanges, List.countP_cons]
        simp only [decide_eq_true_eq, not_lt.mpr hc₁.le, ↓reduceIte, add_zero]
        rcases lt_or_gt_of_ne hc₂ with hc₂lt | hc₂gt
        · have hprod : c₁ * c₂ < 0 := mul_neg_of_pos_of_neg hc₁ hc₂lt
          rw [if_pos hprod]
          have := ih'.1 hc₂lt
          omega
        · have hprod : ¬ c₁ * c₂ < 0 := not_lt.mpr (mul_pos hc₁ hc₂gt).le
          rw [if_neg hprod]
          have := ih'.2 hc₂gt
          omega

lemma signChanges_le_two_mul_countNeg {cs : List ℝ} (hne : ∀ c ∈ cs, c ≠ 0) :
    signChanges cs ≤ 2 * cs.countP (fun x => decide (x < 0)) := by
  cases cs with
  | nil => simp [signChanges]
  | cons c rest =>
    have h := signChanges_le_two_mul_countNeg_aux (c :: rest) hne
    rcases lt_or_gt_of_ne (hne c (List.mem_cons_self ..)) with hlt | hgt
    · have := h.1 hlt; omega
    · exact h.2 hgt

/-! ### Part 2: Rolle's Theorem on Root-Multiplicity Witnesses & Exponential Descartes -/

lemma rolle_rootWitness {G : ℝ → ℝ} (hG : Smooth G) :
    ∀ (rs : List (ℝ × ℕ)) (hne : rs ≠ []), RootWitness G rs →
      ∃ rs' : List (ℝ × ℕ), RootWitness (deriv G) rs' ∧
        (∀ q ∈ rs', (rs.head hne).1 ≤ q.1) ∧
        totalMult rs ≤ totalMult rs' + 1 := by
  intro rs
  induction rs with
  | nil => intro hne; exact absurd rfl hne
  | cons p₁ rest ih =>
    intro _ hW
    cases rest with
    | nil =>
      have hp1 := hW.2 p₁ (List.mem_cons_self ..)
      rcases eq_or_lt_of_le hp1.1 with hm1 | hm2
      · refine ⟨[], ⟨List.Pairwise.nil, fun _ h => by simp at h⟩, fun _ h => by simp at h, ?_⟩
        simp [totalMult, ← hm1]
      · refine ⟨[(p₁.1, p₁.2 - 1)], ⟨?_, ?_⟩, ?_, ?_⟩
        · simp
        · intro q hq
          rw [List.mem_singleton.mp hq]
          refine ⟨by omega, fun k hk => ?_⟩
          rw [← Function.iterate_succ_apply]
          exact hp1.2 (k + 1) (by omega)
        · intro q hq
          rw [List.mem_singleton.mp hq]
          simp
        · simp [totalMult]; omega
    | cons p₂ tail =>
      have hpw_cons := List.pairwise_cons.mp hW.1
      have hr1_lt_r2 : p₁.1 < p₂.1 := hpw_cons.1 p₂.1 (List.mem_cons_self ..)
      have hW_tail : RootWitness G (p₂ :: tail) :=
        ⟨hpw_cons.2, fun q hq => hW.2 q (List.mem_cons_of_mem p₁ hq)⟩
      obtain ⟨tail', hW_tail', hge_r2, hmult_tail⟩ := ih (List.cons_ne_nil _ _) hW_tail
      have hp1 := hW.2 p₁ (List.mem_cons_self ..)
      have hp2 := hW.2 p₂ (List.mem_cons_of_mem p₁ (List.mem_cons_self ..))
      have hG1 : G p₁.1 = 0 := hp1.2 0 (by omega)
      have hG2 : G p₂.1 = 0 := hp2.2 0 (by omega)
      have hcont : ContinuousOn G (Set.Icc p₁.1 p₂.1) := (hG 0).continuous.continuousOn
      obtain ⟨c, hc_mem, hc_deriv⟩ := exists_deriv_eq_zero hr1_lt_r2 hcont (hG1.trans hG2.symm)
      have hc_lt_tail' : ∀ r ∈ tail'.map Prod.fst, c < r := by
        intro r hr
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
        exact lt_of_lt_of_le hc_mem.2 (hge_r2 q hq)
      have hW_c : RootWitness (deriv G) ((c, 1) :: tail') := by
        refine ⟨List.pairwise_cons.mpr ⟨hc_lt_tail', hW_tail'.1⟩, ?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · refine ⟨le_rfl, fun k hk => ?_⟩
          have hk0 : k = 0 := by omega
          subst hk0
          exact hc_deriv
        · exact hW_tail'.2 q hq'
      rcases eq_or_lt_of_le hp1.1 with hm1 | hm2
      · refine ⟨(c, 1) :: tail', hW_c, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hc_mem.1.le
          · exact (hr1_lt_r2.le).trans (hge_r2 q hq')
        · simp only [totalMult, List.map_cons, List.sum_cons] at hmult_tail ⊢
          omega
      · refine ⟨(p₁.1, p₁.2 - 1) :: (c, 1) :: tail', ⟨?_, ?_⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨?_, hW_c.1⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact hc_mem.1
          · exact hc_mem.1.trans (hc_lt_tail' r hr')
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · refine ⟨by omega, fun k hk => ?_⟩
            rw [← Function.iterate_succ_apply]
            exact hp1.2 (k + 1) (by omega)
          · exact hW_c.2 q hq'
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_rfl
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · exact hc_mem.1.le
            · exact (hr1_lt_r2.le).trans (hge_r2 q hq'')
        · simp only [totalMult, List.map_cons, List.sum_cons] at hmult_tail ⊢
          omega

/-- **Exponential Descartes Rule of Signs with Multiplicities:**
Every valid root-multiplicity witness of a nonempty exponential sum `expSum L` has total
multiplicity at most `signChanges (L.map Prod.fst)`. -/
theorem exp_descartes :
    ∀ (V : ℕ) (L : List (ℝ × ℝ)) (rs : List (ℝ × ℕ)),
      ValidExpList L → L ≠ [] → signChanges (L.map Prod.fst) = V →
      RootWitness (expSum L) rs → totalMult rs ≤ V := by
  intro V
  induction V with
  | zero =>
    intro L rs hV hne hsc hW
    cases rs with
    | nil => simp [totalMult]
    | cons p tail =>
      have hp := hW.2 p (List.mem_cons_self ..)
      have hzero : expSum L p.1 = 0 := hp.2 0 (by omega)
      exact absurd hzero (expSum_ne_zero_of_signChanges_zero hV hne hsc p.1)
  | succ k ih =>
    intro L rs hV hne hsc hW
    by_cases hrs : rs = []
    · subst hrs; simp [totalMult]
    · obtain ⟨L₁, p₁, p₂, L₂, hsplit, hchg⟩ := exists_signChange_split L (by omega)
      set b : ℝ := (p₁.2 + p₂.2) / 2
      obtain ⟨hV', hne', hsc'⟩ := signChanges_shift hV hsplit hchg
      let G : ℝ → ℝ := fun x => Real.exp (-b * x) * expSum L x
      have hG_eq : G = expSum (L.map fun p => (p.1, p.2 - b)) := by
        funext x
        dsimp [G]
        rw [exp_mul_expSum]
        simp only [sub_eq_add_neg]
      have hG_smooth : Smooth G := by
        rw [hG_eq]; exact smooth_expSum _
      have hW_G : RootWitness G rs := by
        refine ⟨hW.1, fun q hq => ?_⟩
        have hq' := hW.2 q hq
        exact ⟨hq'.1, iterDeriv_exp_mul_eq_zero q.2 (expSum L) (-b) q.1 (smooth_expSum L) hq'.2⟩
      obtain ⟨rs', hW_G', -, hmult⟩ := rolle_rootWitness hG_smooth rs hrs hW_G
      have hderivG : deriv G = expSum (L.map fun p => (p.1 * (p.2 - b), p.2 - b)) := by
        rw [hG_eq, deriv_expSum]
        simp [List.map_map, Function.comp_def]
      rw [hderivG] at hW_G'
      have hbound : totalMult rs' ≤ k := ih _ rs' hV' hne' (by omega) hW_G'
      omega

/-! ### Part 3: Asymptotics of `expSum L` as `x → ±∞` -/

lemma expSum_tendsto_tail_zero (a₀ : ℝ) :
    ∀ (L : List (ℝ × ℝ)), (∀ p ∈ L, p.2 < a₀) →
      Tendsto (fun x => expSum (L.map fun p => (p.1, p.2 - a₀)) x) atTop (𝓝 0) := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [expSum]
  | cons p L ih =>
    intro hlt
    have hp : p.2 - a₀ < 0 := by linarith [hlt p (List.mem_cons_self ..)]
    have h1 : Tendsto (fun x : ℝ => p.1 * Real.exp ((p.2 - a₀) * x)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun x : ℝ => (p.2 - a₀) * x) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hp tendsto_id
      have hexp : Tendsto (fun x : ℝ => Real.exp ((p.2 - a₀) * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa using hexp.const_mul p.1
    have h2 := ih (fun q hq => hlt q (List.mem_cons_of_mem p hq))
    simpa [expSum_cons] using h1.add h2

/-- If the largest-exponent term of a valid exponential sum has positive coefficient, then
`expSum L x > 0` for arbitrarily large `x`. -/
lemma exists_expSum_pos_large {L : List (ℝ × ℝ)} (hV : ValidExpList L) (hne : L ≠ [])
    (hlast : 0 < (L.getLast hne).1) (M : ℝ) :
    ∃ x : ℝ, M < x ∧ 0 < expSum L x := by
  set init := L.dropLast
  set plast := L.getLast hne
  have hL : L = init ++ [plast] := (List.dropLast_append_getLast hne).symm
  have hlt : ∀ p ∈ init, p.2 < plast.2 := by
    have hpw := hV.2
    rw [hL, List.map_append, List.map_singleton] at hpw
    intro p hp
    exact (List.pairwise_append.mp hpw).2.2 p.2 (List.mem_map_of_mem hp) plast.2 (List.mem_singleton_self _)
  have hfact : ∀ x : ℝ, expSum L x =
      Real.exp (plast.2 * x) * (plast.1 + expSum (init.map fun p => (p.1, p.2 - plast.2)) x) := by
    intro x
    have h1 : expSum L x = expSum init x + plast.1 * Real.exp (plast.2 * x) := by
      conv_lhs => rw [hL]
      simp [expSum, List.map_append, List.sum_append]
    have h2 : expSum init x = Real.exp (plast.2 * x) * expSum (init.map fun p => (p.1, p.2 - plast.2)) x := by
      rw [exp_mul_expSum]
      congr 1
      simp [List.map_map, Function.comp_def]
    rw [h1, h2]
    ring
  have htend : Tendsto (fun x => plast.1 + expSum (init.map fun p => (p.1, p.2 - plast.2)) x)
      atTop (𝓝 plast.1) := by
    simpa using tendsto_const_nhds.add (expSum_tendsto_tail_zero plast.2 init hlt)
  have hev1 : ∀ᶠ x in atTop, 0 < plast.1 + expSum (init.map fun p => (p.1, p.2 - plast.2)) x :=
    htend.eventually (Ioi_mem_nhds hlast)
  have hev2 : ∀ᶠ x in atTop, M < x := eventually_gt_atTop M
  obtain ⟨x, hx1, hx2⟩ := (hev1.and hev2).exists
  exact ⟨x, hx2, by rw [hfact x]; exact mul_pos (Real.exp_pos _) hx1⟩

/-- If the smallest-exponent term of a valid exponential sum has positive coefficient, then
`expSum L x > 0` for arbitrarily negative `x`. -/
lemma exists_expSum_pos_neg_large {L : List (ℝ × ℝ)} (hV : ValidExpList L) (hne : L ≠ [])
    (hhead : 0 < (L.head hne).1) (M : ℝ) :
    ∃ x : ℝ, x < M ∧ 0 < expSum L x := by
  let Lrev : List (ℝ × ℝ) := L.reverse.map fun p => (p.1, -p.2)
  have hVrev : ValidExpList Lrev := by
    constructor
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact hV.1 p (List.mem_reverse.mp hp)
    · have hmap : Lrev.map Prod.snd = (L.map Prod.snd).reverse.map Neg.neg := by
        simp [Lrev, List.map_reverse, List.map_map, Function.comp_def]
      rw [hmap]
      have hrev : (L.map Prod.snd).reverse.Pairwise (· > ·) :=
        List.pairwise_reverse.mpr (hV.2.imp fun h => h)
      exact hrev.map _ (fun x y hxy => neg_lt_neg hxy)
  have hne_rev : Lrev ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [Lrev] at this
    exact hne this
  have hlast_rev : (Lrev.getLast hne_rev).1 = (L.head hne).1 := by
    simp only [Lrev, List.getLast_map, List.getLast_reverse]
  have hsym : ∀ x : ℝ, expSum Lrev x = expSum L (-x) := by
    intro x
    unfold expSum
    have h1 : (Lrev.map fun p => p.1 * Real.exp (p.2 * x)) =
        (L.map fun p => p.1 * Real.exp (p.2 * -x)).reverse := by
      simp [Lrev, List.map_reverse, List.map_map, Function.comp_def, neg_mul, mul_neg]
    rw [h1, List.sum_reverse]
  obtain ⟨y, hyM, hypos⟩ := exists_expSum_pos_large hVrev hne_rev (by rwa [hlast_rev]) (-M)
  exact ⟨-y, by linarith, by rwa [← hsym y]⟩

/-! ## Part 4: Representation of `Δ(q) = E[S_q(T_ρ f)] - S_q(ρ)` as an Exponential Sum -/

/-- The `q`-stability gap `Δ(q) = E[S_q(T_ρ f)] - S_q(ρ)`. -/
noncomputable def delta {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ q : ℝ) : ℝ :=
  expect (fun x => Sq q (noiseOp ρ f x)) - Sq q ρ

lemma delta_zero {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) : delta f ρ 0 = 0 := by
  unfold delta
  simp_rw [Sq_zero_exp]
  rw [expect_const, sub_self]

lemma delta_one {N : ℕ} (f : (Fin N → Bool) → ℝ) (ρ : ℝ) : delta f ρ 1 = 0 := by
  unfold delta
  simp_rw [Sq_one_exp]
  rw [expect_const, sub_self]

lemma delta_two_neg {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    delta f ρ 2 < 0 := by
  unfold delta
  simp_rw [Sq_two_exp]
  have hrew : (fun x => (1 + noiseOp ρ f x ^ 2) / 2) =
      fun x => (1 / 2 : ℝ) * (1 + noiseOp ρ f x ^ 2) := by funext x; ring
  rw [hrew, expect_smul, expect_add, expect_const]
  linarith [expect_noiseOp_sq_lt_sq_of_not_dictator hbal hB hnd hρ0 hρ1]

/-- Exact derivative of `q ↦ S_q(t)` at `q = 1` for `(abs t) < 1`. -/
lemma hasDerivAt_Sq_one {t : ℝ} (ht : (abs t) < 1) :
    HasDerivAt (fun q => Sq q t) (-h2 ((1 + t) / 2)) 1 := by
  have ht' := abs_lt.mp ht
  have hp1 : 0 < (1 + t) / 2 := by linarith
  have hp2 : 0 < (1 - t) / 2 := by linarith
  have h1 := (hasDerivAt_id (1 : ℝ)).const_rpow hp1
  have h2' := (hasDerivAt_id (1 : ℝ)).const_rpow hp2
  refine (h1.add h2').congr_deriv ?_
  simp only [Real.rpow_one, id_eq, h2, show 1 - (1 + t) / 2 = (1 - t) / 2 by ring]
  ring

/-- Exact derivative of `q ↦ Δ(q)` at `q = 1` for balanced Boolean `f` and `0 < ρ < 1`:
`Δ'(1) = h_2((1 + ρ)/2) - E[h_2((1 + T_ρ f)/2)]`. -/
lemma hasDerivAt_delta_one {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun q => delta f ρ q)
      (h2 ((1 + ρ) / 2) - expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))) 1 := by
  have hρabs : (abs ρ) < 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hTlt : ∀ x, (abs (noiseOp ρ f x)) < 1 := abs_noiseOp_lt_one_of_balanced_boolean hbal hB hρabs
  have hsum : HasDerivAt (fun q => ∑ x : Fin N → Bool, Sq q (noiseOp ρ f x))
      (∑ x : Fin N → Bool, -h2 ((1 + noiseOp ρ f x) / 2)) 1 :=
    HasDerivAt.fun_sum fun x _ => hasDerivAt_Sq_one (hTlt x)
  have hexp : HasDerivAt (fun q => expect (fun x => Sq q (noiseOp ρ f x)))
      (-expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))) 1 := by
    refine (hsum.div_const ((2 : ℝ) ^ N)).congr_deriv ?_
    unfold expect
    rw [Finset.sum_neg_distrib, neg_div]
  exact (hexp.sub (hasDerivAt_Sq_one hρabs)).congr_deriv (by ring)

/-- Merged exponential-sum representation of `Δ(q)` with `signChanges ≤ 4`. -/
lemma delta_eq_expSum {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ L : List (ℝ × ℝ), ValidExpList L ∧ ∃ hne : L ≠ [],
      signChanges (L.map Prod.fst) ≤ 4 ∧
      (∀ q : ℝ, expSum L q = delta f ρ q) ∧
      ((∃ x, ρ < (abs (noiseOp ρ f x))) →
        0 < (L.head hne).1 ∧ 0 < (L.getLast hne).1) := by
  classical
  let T : (Fin N → Bool) → ℝ := noiseOp ρ f
  have hρabs : (abs ρ) < 1 := by rw [abs_of_pos hρ0]; exact hρ1
  have hTlt : ∀ x, (abs (T x)) < 1 := abs_noiseOp_lt_one_of_balanced_boolean hbal hB hρabs
  let uP : ℝ := (1 + ρ) / 2
  let uM : ℝ := (1 - ρ) / 2
  have huM_lt_uP : uM < uP := by dsimp [uM, uP]; linarith
  have huM_ne_uP : uM ≠ uP := huM_lt_uP.ne
  let sP : Finset ℝ := Finset.univ.image (fun x => (1 + T x) / 2)
  let sM : Finset ℝ := Finset.univ.image (fun x => (1 - T x) / 2)
  let bases : Finset ℝ := sP ∪ sM ∪ {uP, uM}
  have hbases_pos : ∀ u ∈ bases, 0 < u := by
    intro u hu
    simp only [bases, sP, sM, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with ((⟨x, rfl⟩ | ⟨x, rfl⟩) | (rfl | rfl))
    · linarith [(abs_lt.mp (hTlt x)).1]
    · linarith [(abs_lt.mp (hTlt x)).2]
    · dsimp [uP]; linarith
    · dsimp [uM]; linarith
  let coeff (u : ℝ) : ℝ :=
    ((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) / 2 ^ N +
    ((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) / 2 ^ N -
    (if u = uP then 1 else 0) -
    (if u = uM then 1 else 0)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  -- Non-dictator bases carry strictly positive coefficients.
  have hcoeff_pos : ∀ u ∈ bases, u ≠ uP → u ≠ uM → 0 < coeff u := by
    intro u hu hneP hneM
    simp only [bases, sP, sM, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hu
    have hmem : (∃ x, (1 + T x) / 2 = u) ∨ (∃ x, (1 - T x) / 2 = u) := by
      rcases hu with (h | (rfl | rfl))
      · exact h
      · exact absurd rfl hneP
      · exact absurd rfl hneM
    simp only [coeff, if_neg hneP, if_neg hneM, sub_zero]
    rcases hmem with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hcpos : 0 < (Finset.univ.filter fun y => (1 + T y) / 2 = u).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have h1 : (0 : ℝ) < ((Finset.univ.filter fun y => (1 + T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_pos (Nat.cast_pos.mpr hcpos) h2N
      have h2 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => (1 - T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_nonneg (Nat.cast_nonneg _) h2N.le
      linarith
    · have hcpos : 0 < (Finset.univ.filter fun y => (1 - T y) / 2 = u).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have h1 : (0 : ℝ) ≤ ((Finset.univ.filter fun y => (1 + T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_nonneg (Nat.cast_nonneg _) h2N.le
      have h2 : (0 : ℝ) < ((Finset.univ.filter fun y => (1 - T y) / 2 = u).card : ℝ) / 2 ^ N :=
        div_pos (Nat.cast_pos.mpr hcpos) h2N
      linarith
  -- Dictator bases `uP`, `uM` carry strictly negative coefficients (since `P(|T| = ρ) < 1`).
  have hcard_lt : (Finset.univ.filter fun x => T x = ρ).card +
      (Finset.univ.filter fun x => T x = -ρ).card < 2 ^ N := by
    have hdisj : Disjoint (Finset.univ.filter fun x => T x = ρ)
        (Finset.univ.filter fun x => T x = -ρ) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    obtain ⟨x₀, hx₀⟩ := exists_abs_noiseOp_ne_rho hbal hB hnd hρ0 hρ1
    have hss : (Finset.univ.filter fun x => T x = ρ) ∪
        (Finset.univ.filter fun x => T x = -ρ) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor
      · intro h; exact hx₀ (by rw [show noiseOp ρ f x₀ = ρ from h, abs_of_pos hρ0])
      · intro h; exact hx₀ (by rw [show noiseOp ρ f x₀ = -ρ from h, abs_neg, abs_of_pos hρ0])
    have hlt := Finset.card_lt_card hss
    simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hlt
  have hcoeff_uP_neg : coeff uP < 0 := by
    simp only [coeff, ↓reduceIte, if_neg huM_ne_uP.symm, sub_zero]
    have hf1 : (Finset.univ.filter fun x => (1 + T x) / 2 = uP) =
        Finset.univ.filter fun x => T x = ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP]; constructor <;> intro h <;> linarith
    have hf2 : (Finset.univ.filter fun x => (1 - T x) / 2 = uP) =
        Finset.univ.filter fun x => T x = -ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uP]; constructor <;> intro h <;> linarith
    rw [hf1, hf2, ← add_div]
    have hlt' : (((Finset.univ.filter fun x => T x = ρ).card +
        (Finset.univ.filter fun x => T x = -ρ).card : ℕ) : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast hcard_lt
    push_cast at hlt'
    rw [sub_neg, div_lt_one h2N]
    exact hlt'
  have hcoeff_uM_neg : coeff uM < 0 := by
    simp only [coeff, ↓reduceIte, if_neg huM_ne_uP, sub_zero]
    have hf1 : (Finset.univ.filter fun x => (1 + T x) / 2 = uM) =
        Finset.univ.filter fun x => T x = -ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uM]; constructor <;> intro h <;> linarith
    have hf2 : (Finset.univ.filter fun x => (1 - T x) / 2 = uM) =
        Finset.univ.filter fun x => T x = ρ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, uM]; constructor <;> intro h <;> linarith
    rw [hf1, hf2, add_comm, ← add_div]
    have hlt' : (((Finset.univ.filter fun x => T x = ρ).card +
        (Finset.univ.filter fun x => T x = -ρ).card : ℕ) : ℝ) < (2 : ℝ) ^ N := by
      exact_mod_cast hcard_lt
    push_cast at hlt'
    rw [sub_neg, div_lt_one h2N]
    exact hlt'
  -- Build the sorted list `L`.
  let sortedU : List ℝ := bases.sort (· ≤ ·)
  let L : List (ℝ × ℝ) := sortedU.map fun u => (coeff u, Real.log u)
  have hsortedLT : sortedU.Pairwise (· < ·) := (Finset.sortedLT_sort bases).pairwise
  have hV : ValidExpList L := by
    constructor
    · intro p hp
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      have hub : u ∈ bases := (Finset.mem_sort (· ≤ ·)).mp hu
      by_cases hP : u = uP
      · rw [hP]; exact hcoeff_uP_neg.ne
      · by_cases hM : u = uM
        · rw [hM]; exact hcoeff_uM_neg.ne
        · exact (hcoeff_pos u hub hP hM).ne'
    · have hmap : L.map Prod.snd = sortedU.map Real.log := by
        simp [L, List.map_map, Function.comp_def]
      rw [hmap, List.pairwise_map]
      refine hsortedLT.imp_of_mem ?_
      intro a b ha _hb hab
      have ha' := hbases_pos a ((Finset.mem_sort (· ≤ ·)).mp ha)
      exact Real.log_lt_log ha' hab
  have hbases_ne : bases.Nonempty := ⟨uP, by simp [bases]⟩
  have hsorted_ne : sortedU ≠ [] := by
    intro h
    have hlen := Finset.length_sort (s := bases) (r := (· ≤ ·))
    rw [show bases.sort (· ≤ ·) = [] from h] at hlen
    exact (Finset.card_pos.mpr hbases_ne).ne hlen
  have hne : L ≠ [] := by
    simp [L, hsorted_ne]
  -- Count negative entries in `L.map Prod.fst`: at most `2` (only `uP` and `uM`).
  have hcountNeg : (L.map Prod.fst).countP (fun c => decide (c < 0)) ≤ 2 := by
    have hmap : L.map Prod.fst = sortedU.map coeff := by
      simp [L, List.map_map, Function.comp_def]
    rw [hmap, List.countP_map]
    have hsub : sortedU.countP (fun u => decide (coeff u < 0)) ≤
        sortedU.countP (fun u => decide (u = uP ∨ u = uM)) := by
      refine List.countP_mono_left ?_
      intro u hu hneg
      simp only [decide_eq_true_eq] at hneg ⊢
      by_contra hneither
      push Not at hneither
      have hpos := hcoeff_pos u ((Finset.mem_sort (· ≤ ·)).mp hu) hneither.1 hneither.2
      linarith
    have hcard_le : sortedU.countP (fun u => decide (u = uP ∨ u = uM)) ≤ 2 := by
      have hnodup : sortedU.Nodup := Finset.sort_nodup bases (· ≤ ·)
      have hfilt : (sortedU.filter (fun u => decide (u = uP ∨ u = uM))).toFinset ⊆ {uP, uM} := by
        intro u hu
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
        simp [hu.2]
      calc sortedU.countP (fun u => decide (u = uP ∨ u = uM))
          = (sortedU.filter (fun u => decide (u = uP ∨ u = uM))).length := by rw [List.countP_eq_length_filter]
        _ = (sortedU.filter (fun u => decide (u = uP ∨ u = uM))).toFinset.card :=
            (List.toFinset_card_of_nodup (hnodup.filter _)).symm
        _ ≤ ({uP, uM} : Finset ℝ).card := Finset.card_le_card hfilt
        _ ≤ 2 := Finset.card_le_two
    exact hsub.trans hcard_le
  have hsc : signChanges (L.map Prod.fst) ≤ 4 := by
    have hne_fst : ∀ c ∈ L.map Prod.fst, c ≠ 0 := by
      intro c hc; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact hV.1 p hp
    have := signChanges_le_two_mul_countNeg hne_fst
    omega
  -- Verify `expSum L q = delta f ρ q`.
  have heval : ∀ q : ℝ, expSum L q = delta f ρ q := by
    intro q
    have hsum_list : expSum L q = ∑ u ∈ bases, coeff u * u ^ q := by
      unfold expSum
      have h1 : (L.map fun p => p.1 * Real.exp (p.2 * q)) =
          sortedU.map (fun u => coeff u * Real.exp (Real.log u * q)) := by
        simp [L, List.map_map, Function.comp_def]
      rw [h1]
      have h2 : (sortedU.map fun u => coeff u * Real.exp (Real.log u * q)).sum =
          ∑ u ∈ bases, coeff u * Real.exp (Real.log u * q) := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe]
        have hsort : (sortedU : Multiset ℝ) = bases.val := Finset.sort_eq bases (· ≤ ·)
        rw [hsort]
        rfl
      rw [h2]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Real.rpow_def_of_pos (hbases_pos u hu)]
    rw [hsum_list]
    -- Split the sum over `bases` into the 4 components of `coeff`.
    have hsplit_term : ∀ u ∈ bases, coeff u * u ^ q =
        (((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q +
        (((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q -
        (if u = uP then 1 else 0) * u ^ q -
        (if u = uM then 1 else 0) * u ^ q := fun u _ => by dsimp [coeff]; ring
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hsumP : ∑ u ∈ bases,
        (((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q =
        (∑ x : Fin N → Bool, ((1 + T x) / 2) ^ q) / 2 ^ N := by
      have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)), (1 + T x) / 2 ∈ bases := by
        intro x _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfib : ∑ x ∈ Finset.univ.filter (fun x => (1 + T x) / 2 = u), ((1 + T x) / 2) ^ q =
          ((Finset.univ.filter fun x => (1 + T x) / 2 = u).card : ℝ) * u ^ q := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hfib, div_mul_eq_mul_div]
    have hsumM : ∑ u ∈ bases,
        (((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) / 2 ^ N) * u ^ q =
        (∑ x : Fin N → Bool, ((1 - T x) / 2) ^ q) / 2 ^ N := by
      have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin N → Bool)), (1 - T x) / 2 ∈ bases := by
        intro x _
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hfib : ∑ x ∈ Finset.univ.filter (fun x => (1 - T x) / 2 = u), ((1 - T x) / 2) ^ q =
          ((Finset.univ.filter fun x => (1 - T x) / 2 = u).card : ℝ) * u ^ q := by
        rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
          Finset.sum_const, nsmul_eq_mul]
      rw [hfib, div_mul_eq_mul_div]
    have huP_mem : uP ∈ bases := by simp [bases]
    have huM_mem : uM ∈ bases := by simp [bases]
    have hsum_uP : ∑ u ∈ bases, (if u = uP then (1 : ℝ) else 0) * u ^ q = uP ^ q := by
      simp [huP_mem]
    have hsum_uM : ∑ u ∈ bases, (if u = uM then (1 : ℝ) else 0) * u ^ q = uM ^ q := by
      simp [huM_mem]
    rw [hsumP, hsumM, hsum_uP, hsum_uM]
    unfold delta expect Sq
    rw [Finset.sum_add_distrib, add_div]
    dsimp [T, uP, uM]
    ring
  -- Check head & last coefficients when `∃ x, ρ < (abs (T x))`.
  have hends : (∃ x, ρ < (abs (T x))) → 0 < (L.head hne).1 ∧ 0 < (L.getLast hne).1 := by
    rintro ⟨x₀, hx₀⟩
    have hmin_mem : (1 - (abs (T x₀))) / 2 ∈ bases := by
      rcases le_or_gt 0 (T x₀) with h | h
      · rw [abs_of_nonneg h]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
      · rw [abs_of_neg h, sub_neg_eq_add]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
    have hmax_mem : (1 + (abs (T x₀))) / 2 ∈ bases := by
      rcases le_or_gt 0 (T x₀) with h | h
      · rw [abs_of_nonneg h]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
      · rw [abs_of_neg h, ← sub_eq_add_neg]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x₀)))
    have hlen_pos : 0 < sortedU.length := List.length_pos_of_ne_nil hsorted_ne
    have hhead_eq : sortedU.head hsorted_ne = bases.min' hbases_ne := by
      rw [List.head_eq_getElem_zero]
      exact Finset.sorted_zero_eq_min'
    have hlast_eq : sortedU.getLast hsorted_ne = bases.max' hbases_ne := by
      rw [List.getLast_eq_getElem]
      exact Finset.sorted_last_eq_max'_aux bases (Nat.sub_lt hlen_pos Nat.one_pos) hbases_ne
    constructor
    · have h1 : (L.head hne).1 = coeff (bases.min' hbases_ne) := by
        simp only [L, List.head_map, hhead_eq]
      rw [h1]
      have hmin_le : bases.min' hbases_ne ≤ (1 - (abs (T x₀))) / 2 := Finset.min'_le bases _ hmin_mem
      have hmin_lt_uM : bases.min' hbases_ne < uM := by dsimp [uM]; linarith
      have hmin_lt_uP : bases.min' hbases_ne < uP := hmin_lt_uM.trans huM_lt_uP
      exact hcoeff_pos _ (Finset.min'_mem bases hbases_ne) hmin_lt_uP.ne hmin_lt_uM.ne
    · have h1 : (L.getLast hne).1 = coeff (bases.max' hbases_ne) := by
        simp only [L, List.getLast_map, hlast_eq]
      rw [h1]
      have hmax_ge : (1 + (abs (T x₀))) / 2 ≤ bases.max' hbases_ne := Finset.le_max' bases _ hmax_mem
      have huP_lt_max : uP < bases.max' hbases_ne := by dsimp [uP]; linarith
      have huM_lt_max : uM < bases.max' hbases_ne := huM_lt_uP.trans huP_lt_max
      exact hcoeff_pos _ (Finset.max'_mem bases hbases_ne) huP_lt_max.ne' huM_lt_max.ne'
  exact ⟨L, hV, hne, hsc, heval, hends⟩

/-! ## Part 5: Root-Counting Consequences (Stage H0 + `q = 9` Endpoint-to-Interval) -/

/-- Helper: appending a strictly larger witness preserves `RootWitness` and adds multiplicities. -/
lemma rootWitness_append {F : ℝ → ℝ} {l₁ l₂ : List (ℝ × ℕ)}
    (h₁ : RootWitness F l₁) (h₂ : RootWitness F l₂)
    (hlt : ∀ p ∈ l₁, ∀ q ∈ l₂, p.1 < q.1) :
    RootWitness F (l₁ ++ l₂) := by
  constructor
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h₁.1, h₂.1, ?_⟩
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact hlt p hp q hq
  · intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact h₁.2 p hp1
    · exact h₂.2 p hp2

lemma totalMult_append (l₁ l₂ : List (ℝ × ℕ)) :
    totalMult (l₁ ++ l₂) = totalMult l₁ + totalMult l₂ := by
  simp [totalMult, List.map_append, List.sum_append]

/-- Helper: simple zero witness condition. -/
lemma simple_zero_cond {F : ℝ → ℝ} {r : ℝ} (hr : F r = 0) :
    1 ≤ (r, 1).2 ∧ ∀ k < (r, 1).2, deriv^[k] F (r, 1).1 = 0 := by
  refine ⟨le_rfl, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0
  exact hr

/-- Helper: if `F` is smooth with `F 0 = 0`, `F (1/2) > 0`, and `F L_neg > 0` for some `L_neg < 0`,
then `F` admits a root witness in `(-∞, 1/2)` of total multiplicity at least `2`. -/
lemma exists_left_roots {F : ℝ → ℝ} (hF : Smooth F)
    (h0 : F 0 = 0) (hhalf : 0 < F (1 / 2)) {Lneg : ℝ} (hLneg : Lneg < 0) (hFLneg : 0 < F Lneg) :
    ∃ ls : List (ℝ × ℕ), RootWitness F ls ∧ (∀ p ∈ ls, p.1 < 1 / 2) ∧ 2 ≤ totalMult ls := by
  have hcont : Continuous F := (hF 0).continuous
  have hd0 : HasDerivAt F (deriv F 0) 0 := (hF 0 0).hasDerivAt
  rcases lt_trichotomy (deriv F 0) 0 with hdlt | hdeq | hdgt
  · -- `F'(0) < 0`: `F(t) < 0` for small `t > 0`, so IVT gives a zero in `(0, 1/2)`.
    have hslope := hd0.tendsto_slope_zero_right
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (F (0 + t) - F 0) < 0 := by
      simpa only [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hdlt)
    have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    rw [zero_add, h0, sub_zero] at ht1
    have hFt_neg : F t < 0 := by
      have htpos : 0 < t⁻¹ := inv_pos.mpr ht2.1
      nlinarith
    have hmem0 : (0 : ℝ) ∈ Set.Icc (F t) (F (1 / 2)) := ⟨hFt_neg.le, hhalf.le⟩
    obtain ⟨r, hr_mem, hFr⟩ := intermediate_value_Icc ht2.2.le hcont.continuousOn hmem0
    have hr_pos : 0 < r := lt_of_lt_of_le ht2.1 hr_mem.1
    have hr_lt : r < 1 / 2 := lt_of_le_of_ne hr_mem.2 (fun h => by rw [h] at hFr; linarith)
    refine ⟨[(0, 1), (r, 1)], ⟨?_, ?_⟩, ?_, by simp [totalMult]⟩
    · simp [hr_pos]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact simple_zero_cond h0
      · exact simple_zero_cond hFr
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> linarith
  · -- `F'(0) = 0`: `0` has multiplicity `≥ 2`.
    refine ⟨[(0, 2)], ⟨by simp, ?_⟩, ?_, by simp [totalMult]⟩
    · intro p hp
      rw [List.mem_singleton.mp hp]
      refine ⟨by omega, fun k hk => ?_⟩
      interval_cases k
      · exact h0
      · exact hdeq
    · intro p hp
      rw [List.mem_singleton.mp hp]
      norm_num
  · -- `F'(0) > 0`: `F(t) < 0` for small `t < 0`, so IVT gives a zero in `(Lneg, 0)`.
    have hslope := hd0.tendsto_slope_zero_left
    have hev1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 < t⁻¹ * (F (0 + t) - F 0) := by
      simpa only [smul_eq_mul] using hslope.eventually (Ioi_mem_nhds hdgt)
    have hev2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ Set.Ioo Lneg 0 := Ioo_mem_nhdsLT hLneg
    obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
    rw [zero_add, h0, sub_zero] at ht1
    have hFt_neg : F t < 0 := by
      have htneg : t⁻¹ < 0 := inv_lt_zero.mpr ht2.2
      nlinarith
    have hmem0 : (0 : ℝ) ∈ Set.Icc (F t) (F Lneg) := ⟨hFt_neg.le, hFLneg.le⟩
    obtain ⟨r, hr_mem, hFr⟩ := intermediate_value_Icc' ht2.1.le hcont.continuousOn hmem0
    have hr_neg : r < 0 := lt_of_le_of_lt hr_mem.2 ht2.2
    refine ⟨[(r, 1), (0, 1)], ⟨?_, ?_⟩, ?_, by simp [totalMult]⟩
    · simp [hr_neg]
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact simple_zero_cond hFr
      · exact simple_zero_cond h0
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> linarith

/-- Master non-dictator Descartes package: for any balanced Boolean non-dictator `f` and
`0 < ρ < 1`, proves simultaneously:
1. `Δ(q) > 0` for all `q ∈ [1/2, 1)`,
2. Strict Balanced Courtade–Kumar: `h_2((1 + ρ)/2) < E[h_2((1 + T_ρ f)/2)]`,
3. `Δ(q) < 0` for all `q ∈ (1, 2]`,
4. Endpoint-to-interval strictness: `Δ(9) < 0 → ∀ q ∈ (1, 9], Δ(q) < 0`,
5. Endpoint-to-interval nonpositivity: `Δ(9) ≤ 0 → ∀ q ∈ [1, 9], Δ(q) ≤ 0`. -/
theorem descartes_master_non_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ q : ℝ, 1 / 2 ≤ q → q < 1 → 0 < delta f ρ q) ∧
    (h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))) ∧
    (∀ q : ℝ, 1 < q → q ≤ 2 → delta f ρ q < 0) ∧
    (delta f ρ 9 < 0 → ∀ q : ℝ, 1 < q → q ≤ 9 → delta f ρ q < 0) ∧
    (delta f ρ 9 ≤ 0 → ∀ q : ℝ, 1 ≤ q → q ≤ 9 → delta f ρ q ≤ 0) := by
  -- Split into Case A (`∀ x, (abs (T_ρ f x)) ≤ ρ`, handled pointwise) and Case B (`∃ x, ρ < (abs (T_ρ f x))`).
  by_cases hmax : ∃ x, ρ < (abs (noiseOp ρ f x))
  · -- Case B: `max_x (abs (T_ρ f x)) > ρ`. Use Exponential Descartes with `V ≤ 4`.
    obtain ⟨L, hV, hne, hsc, heval, hends⟩ := delta_eq_expSum hbal hB hnd hρ0 hρ1
    obtain ⟨hhead_pos, hlast_pos⟩ := hends hmax
    have hF_eq : delta f ρ = expSum L := funext fun q => (heval q).symm
    have hF_smooth : Smooth (delta f ρ) := by rw [hF_eq]; exact smooth_expSum L
    have hF_cont : Continuous (delta f ρ) := (hF_smooth 0).continuous
    have hbound : ∀ rs, RootWitness (delta f ρ) rs → totalMult rs ≤ 4 := fun rs hW => by
      rw [hF_eq] at hW
      exact (exp_descartes _ L rs hV hne rfl hW).trans hsc
    have h0 : delta f ρ 0 = 0 := delta_zero f ρ
    have hhalf : 0 < delta f ρ (1 / 2) := by
      unfold delta
      linarith [sq_half_lt_expect_boolean_of_not_dictator hbal hB hnd hρ0 hρ1]
    have h1 : delta f ρ 1 = 0 := delta_one f ρ
    have h2neg : delta f ρ 2 < 0 := delta_two_neg hbal hB hnd hρ0 hρ1
    obtain ⟨Lneg, hLneg_lt, hLneg_pos⟩ := exists_expSum_pos_neg_large hV hne hhead_pos 0
    rw [heval Lneg] at hLneg_pos
    obtain ⟨ls, hW_ls, hls_lt, hls_mult⟩ := exists_left_roots hF_smooth h0 hhalf hLneg_lt hLneg_pos
    -- Helper: whenever `Δ(M) < 0`, there is a root `r > M`.
    have exists_root_gt : ∀ M : ℝ, delta f ρ M < 0 → ∃ r : ℝ, M < r ∧ delta f ρ r = 0 := by
      intro M hM
      obtain ⟨R, hRM, hRpos⟩ := exists_expSum_pos_large hV hne hlast_pos M
      rw [heval R] at hRpos
      obtain ⟨r, hr_mem, hFr⟩ :=
        intermediate_value_Icc hRM.le hF_cont.continuousOn ⟨hM.le, hRpos.le⟩
      have hr_gt : M < r := lt_of_le_of_ne hr_mem.1 (fun h => by rw [← h] at hFr; linarith)
      exact ⟨r, hr_gt, hFr⟩
    obtain ⟨r2, hr2_gt, hFr2⟩ := exists_root_gt 2 h2neg
    -- 1. No root in `[1/2, 1)`, hence `Δ(q) > 0` on `[1/2, 1)`.
    have hno_half_one : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 → delta f ρ q ≠ 0 := by
      intro q hq1 hq2 hFq
      have hW_right : RootWitness (delta f ρ) [(q, 1), (1, 1), (r2, 1)] := by
        refine ⟨?_, ?_⟩
        · simp [hq2, show (1 : ℝ) < r2 by linarith, show q < r2 by linarith]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact simple_zero_cond hFq
          · exact simple_zero_cond h1
          · exact simple_zero_cond hFr2
      have hW_all := rootWitness_append hW_ls hW_right (fun p hp q' hq' => by
        have hlt := hls_lt p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl <;> linarith)
      have hb := hbound _ hW_all
      rw [totalMult_append] at hb
      have hr_mult : totalMult [(q, 1), (1, 1), (r2, 1)] = 3 := by simp [totalMult]
      omega
    have hpos_half_one : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 → 0 < delta f ρ q := by
      intro q hq1 hq2
      by_contra hle
      push Not at hle
      have hlt : delta f ρ q < 0 := lt_of_le_of_ne hle (hno_half_one q hq1 hq2)
      obtain ⟨r, hr_mem, hFr⟩ :=
        intermediate_value_Icc' hq1 hF_cont.continuousOn ⟨hlt.le, hhalf.le⟩
      exact hno_half_one r hr_mem.1 (lt_of_le_of_lt hr_mem.2 hq2) hFr
    -- 2. Strict Balanced Courtade–Kumar: `deriv Δ 1 < 0`.
    have hd1_eq : deriv (delta f ρ) 1 =
        h2 ((1 + ρ) / 2) - expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) :=
      (hasDerivAt_delta_one hbal hB hρ0 hρ1).deriv
    have hd1_ne : deriv (delta f ρ) 1 ≠ 0 := by
      intro hd1_zero
      have hW_right : RootWitness (delta f ρ) [(1, 2), (r2, 1)] := by
        refine ⟨by simp [show (1 : ℝ) < r2 by linarith], ?_⟩
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨by omega, fun k hk => ?_⟩
          interval_cases k
          · exact h1
          · exact hd1_zero
        · exact simple_zero_cond hFr2
      have hW_all := rootWitness_append hW_ls hW_right (fun p hp q' hq' => by
        have hlt := hls_lt p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl <;> linarith)
      have hb := hbound _ hW_all
      rw [totalMult_append] at hb
      have hr_mult : totalMult [(1, 2), (r2, 1)] = 3 := by simp [totalMult]
      omega
    have hd1_le : deriv (delta f ρ) 1 ≤ 0 := by
      have hslope := (hasDerivAt_delta_one hbal hB hρ0 hρ1).tendsto_slope_zero_left
      rw [← hd1_eq] at hslope
      have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (delta f ρ (1 + t) - delta f ρ 1) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
        have hpos := hpos_half_one (1 + t) (by linarith [ht.1]) (by linarith [ht.2])
        rw [h1, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht.2).le hpos.le
      exact le_of_tendsto (by simpa only [smul_eq_mul] using hslope) hev
    have hck : h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) := by
      have hlt : deriv (delta f ρ) 1 < 0 := lt_of_le_of_ne hd1_le hd1_ne
      linarith [hd1_eq]
    -- Helper: if there is a root `r_hi` with `B ≤ r_hi`, no root in `(1, B)`.
    have hneg_on_open : ∀ B : ℝ, 2 ≤ B → (∃ rhi : ℝ, B ≤ rhi ∧ delta f ρ rhi = 0) →
        ∀ q : ℝ, 1 < q → q < B → delta f ρ q < 0 := by
      intro B hB2 ⟨rhi, hBrhi, hFrhi⟩
      have hno : ∀ q : ℝ, 1 < q → q < B → delta f ρ q ≠ 0 := by
        intro q hq1 hqB hFq
        have hW_right : RootWitness (delta f ρ) [(1, 1), (q, 1), (rhi, 1)] := by
          refine ⟨?_, ?_⟩
          · simp [hq1, show q < rhi by linarith, show (1 : ℝ) < rhi by linarith]
          · intro p hp
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl
            · exact simple_zero_cond h1
            · exact simple_zero_cond hFq
            · exact simple_zero_cond hFrhi
        have hW_all := rootWitness_append hW_ls hW_right (fun p hp q' hq' => by
          have hlt := hls_lt p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl <;> linarith)
        have hb := hbound _ hW_all
        rw [totalMult_append] at hb
        have hr_mult : totalMult [(1, 1), (q, 1), (rhi, 1)] = 3 := by simp [totalMult]
        omega
      intro q hq1 hqB
      by_contra hge
      push Not at hge
      have hpos : 0 < delta f ρ q := lt_of_le_of_ne hge (hno q hq1 hqB).symm
      rcases le_or_gt q 2 with hq2 | hq2
      · obtain ⟨r, hr_mem, hFr⟩ :=
          intermediate_value_Icc' hq2 hF_cont.continuousOn ⟨h2neg.le, hpos.le⟩
        have hr1 : 1 < r := lt_of_lt_of_le hq1 hr_mem.1
        have hrB : r < B := by
          rcases lt_or_eq_of_le hB2 with hBgt | rfl
          · exact lt_of_le_of_lt hr_mem.2 hBgt
          · exact lt_of_le_of_ne hr_mem.2 (fun h => by rw [h] at hFr; linarith)
        exact hno r hr1 hrB hFr
      · obtain ⟨r, hr_mem, hFr⟩ :=
          intermediate_value_Icc hq2.le hF_cont.continuousOn ⟨h2neg.le, hpos.le⟩
        exact hno r (by linarith [hr_mem.1]) (lt_of_le_of_lt hr_mem.2 hqB) hFr
    -- 3. `Δ(q) < 0` on `(1, 2]`.
    have hneg_one_two : ∀ q : ℝ, 1 < q → q ≤ 2 → delta f ρ q < 0 := by
      intro q hq1 hq2
      rcases eq_or_lt_of_le hq2 with rfl | hqlt
      · exact h2neg
      · exact hneg_on_open 2 le_rfl ⟨r2, hr2_gt.le, hFr2⟩ q hq1 hqlt
    -- 4. `Δ(9) < 0 → ∀ q ∈ (1, 9], Δ(q) < 0`.
    have hneg_one_nine : delta f ρ 9 < 0 → ∀ q : ℝ, 1 < q → q ≤ 9 → delta f ρ q < 0 := by
      intro h9neg q hq1 hq9
      rcases eq_or_lt_of_le hq9 with rfl | hqlt
      · exact h9neg
      · obtain ⟨r9, hr9_gt, hFr9⟩ := exists_root_gt 9 h9neg
        exact hneg_on_open 9 (by norm_num) ⟨r9, hr9_gt.le, hFr9⟩ q hq1 hqlt
    -- 5. `Δ(9) ≤ 0 → ∀ q ∈ [1, 9], Δ(q) ≤ 0`.
    have hnonpos_one_nine : delta f ρ 9 ≤ 0 → ∀ q : ℝ, 1 ≤ q → q ≤ 9 → delta f ρ q ≤ 0 := by
      intro h9le q hq1 hq9
      rcases eq_or_lt_of_le hq1 with rfl | hq1gt
      · exact h1.le
      · rcases eq_or_lt_of_le hq9 with rfl | hq9lt
        · exact h9le
        · rcases eq_or_lt_of_le h9le with h9eq | h9lt
          · exact (hneg_on_open 9 (by norm_num) ⟨9, le_rfl, h9eq⟩ q hq1gt hq9lt).le
          · exact (hneg_one_nine h9lt q hq1gt hq9).le
    exact ⟨hpos_half_one, hck, hneg_one_two, hneg_one_nine, hnonpos_one_nine⟩
  · -- Case A: `∀ x, (abs (T_ρ f x)) ≤ ρ` (pointwise strict inequalities everywhere!).
    push Not at hmax
    obtain ⟨x₀, hx₀_ne⟩ := exists_abs_noiseOp_ne_rho hbal hB hnd hρ0 hρ1
    have hx₀_lt : (abs (noiseOp ρ f x₀)) < ρ := lt_of_le_of_ne (hmax x₀) hx₀_ne
    have hmem_T : ∀ x, (abs (noiseOp ρ f x)) ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨abs_nonneg _, (hmax x).trans hρ1.le⟩
    have hmem_ρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ0.le, hρ1.le⟩
    have hpos_half_one : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 → 0 < delta f ρ q := by
      intro q hq1 hq2
      unfold delta
      have hanti := strictAntiOn_Sq (by linarith) hq2
      have hlt : Sq q ρ < expect (fun x => Sq q (noiseOp ρ f x)) := by
        rw [← expect_const (N := N) (Sq q ρ)]
        refine expect_lt_of_le_of_lt (fun x => ?_) x₀ ?_
        · rw [← Sq_abs q (noiseOp ρ f x)]
          exact hanti.antitoneOn (hmem_T x) hmem_ρ (hmax x)
        · rw [← Sq_abs q (noiseOp ρ f x₀)]
          exact hanti (hmem_T x₀) hmem_ρ hx₀_lt
      linarith
    have hck : h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) := by
      rw [← expect_const (N := N) (h2 ((1 + ρ) / 2))]
      refine expect_lt_of_le_of_lt (fun x => ?_) x₀ ?_
      · rw [← h2_half_abs (noiseOp ρ f x)]
        exact strictAntiOn_h2_half.antitoneOn (hmem_T x) hmem_ρ (hmax x)
      · rw [← h2_half_abs (noiseOp ρ f x₀)]
        exact strictAntiOn_h2_half (hmem_T x₀) hmem_ρ hx₀_lt
    have hneg_all_gt1 : ∀ q : ℝ, 1 < q → delta f ρ q < 0 := by
      intro q hq
      unfold delta
      have hmono := strictMonoOn_Sq hq
      have hlt : expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
        rw [← expect_const (N := N) (Sq q ρ)]
        refine expect_lt_of_le_of_lt (fun x => ?_) x₀ ?_
        · rw [← Sq_abs q (noiseOp ρ f x)]
          exact hmono.monotoneOn (hmem_T x) hmem_ρ (hmax x)
        · rw [← Sq_abs q (noiseOp ρ f x₀)]
          exact hmono (hmem_T x₀) hmem_ρ hx₀_lt
      linarith
    refine ⟨hpos_half_one, hck, fun q hq _ => hneg_all_gt1 q hq,
      fun _ q hq _ => hneg_all_gt1 q hq, fun _ q hq1 _ => ?_⟩
    rcases eq_or_lt_of_le hq1 with rfl | hqgt
    · exact (delta_one f ρ).le
    · exact (hneg_all_gt1 q hqgt).le

/-! ## Clean Exported Theorems for Downstream Modules -/

/-- **Strict `q ∈ [1/2, 1)` for balanced Boolean non-dictators at `0 < ρ < 1`.** -/
theorem delta_pos_Ico_half_one {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ q : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq1 : 1 / 2 ≤ q) (hq2 : q < 1) :
    Sq q ρ < expect (fun x => Sq q (noiseOp ρ f x)) := by
  have h := (descartes_master_non_dictator hbal hB hnd hρ0 hρ1).1 q hq1 hq2
  unfold delta at h
  linarith

/-- **Strict Balanced Courtade–Kumar (`q = 1`) for balanced Boolean non-dictators at `0 < ρ < 1`.** -/
theorem ck_strict_boolean {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    h2 ((1 + ρ) / 2) < expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) :=
  (descartes_master_non_dictator hbal hB hnd hρ0 hρ1).2.1

/-- **Strict `q ∈ (1, 2]` for balanced Boolean non-dictators at `0 < ρ < 1`.** -/
theorem delta_neg_Ioc_one_two {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ q : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  have h := (descartes_master_non_dictator hbal hB hnd hρ0 hρ1).2.2.1 q hq1 hq2
  unfold delta at h
  linarith

/-- **Strict `q = 9` endpoint-to-interval theorem:** if `E[S_9(T_ρ f)] < S_9(ρ)` for balanced
Boolean non-dictator `f` and `0 < ρ < 1`, then `E[S_q(T_ρ f)] < S_q(ρ)` for all `q ∈ (1, 9]`. -/
theorem delta_neg_Ioc_one_nine_of_nine_neg {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hnd : ¬ IsDictator f)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h9 : expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) :
    ∀ q : ℝ, 1 < q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) < Sq q ρ := by
  intro q hq1 hq9
  have h := (descartes_master_non_dictator hbal hB hnd hρ0 hρ1).2.2.2.1 (by unfold delta; linarith) q hq1 hq9
  unfold delta at h
  linarith

/-- **Weak `q = 9` endpoint-to-interval theorem:** if `E[S_9(T_ρ f)] ≤ S_9(ρ)` for balanced
Boolean `f` and `0 < ρ < 1`, then `E[S_q(T_ρ f)] ≤ S_q(ρ)` for all `q ∈ [1, 9]`. -/
theorem delta_nonpos_Icc_one_nine_of_nine_nonpos {N : ℕ} {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hbal : IsBalanced f) (hB : IsBoolean f) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h9 : expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 ρ) :
    ∀ q : ℝ, 1 ≤ q → q ≤ 9 → expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q ρ := by
  intro q hq1 hq9
  by_cases hd : IsDictator f
  · rw [expect_noiseOp_dictator (Sq_neg q) hd ρ, abs_of_pos hρ0]
  · have h := (descartes_master_non_dictator hbal hB hd hρ0 hρ1).2.2.2.2 (by unfold delta; linarith) q hq1 hq9
    unfold delta at h
    linarith

end YuQ9.Reduction.Descartes
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Reduction.SortHull`: Endpoints, Sign Reflection, Monotone Rearrangement, and Convex-Hull Lifts

Provides:
1. Endpoint lemmas (`N = 0`, `N = 1`, `ρ = 0`, `(abs ρ) = 1`) and sign-reflection symmetry (`ρ < 0 ↦ (abs ρ)`)
   for arbitrary even potentials (`Sq q`, `F9`, `h2 ((1 + ·)/2)`).
2. Coordinate monotone rearrangement for `F9` via `QStab.Compression.compression_general` applied to
   `-F9`, preserving strict non-dictator separation (because equality forces `g = f ∘ reflectMask m`,
   which preserves `IsDictator`).
3. General convex-hull bounded lifts (`hull_concave_ineq`, `hull_concave_strict`, `hull_convex_ineq`,
   `hull_convex_strict`) reusing `QStab.Hull` geometry, packaged into clean master combinators
   `even_strictConcave_bounded_and_eq` and `even_strictConvex_bounded_and_eq`.
4. The clean master reduction `stageH1H2_of_monotoneQ9Strict` reducing all 7 headlines of Stage H1
   and Stage H2 (`YuQ9AtNineBoolean`, `YuQ9AtNineBounded`, `YuQ9AtNineBoundedEq`,
   `YuQ9Interval29Boolean`, `YuQ9Interval19Boolean`, `YuQ9Interval19Bounded`,
   `YuQ9Interval19BoundedEq`) to the single monotone-Boolean `q = 9` proposition `MonotoneQ9Strict`.
-/

namespace YuQ9.Reduction.SortHull

open YuQ9.Spec
open YuQ9.SpecSanity
open YuQ9.Bridge
open YuQ9.Reduction.Descartes

/-! ## Part 1: Endpoints and Sign-Reflection Symmetry for Even Potentials -/

/-- At `ρ = 0`, any balanced `f` satisfies `E[Ψ(T_0 f)] = Ψ(0)`. -/
theorem expect_noiseOp_zero_of_isBalanced {N : ℕ} (Ψ : ℝ → ℝ) {f : (Fin N → Bool) → ℝ}
    (hbal : IsBalanced f) :
    expect (fun x => Ψ (noiseOp 0 f x)) = Ψ 0 := by
  have hpt : ∀ x, Ψ (noiseOp 0 f x) = Ψ 0 := fun x => by
    rw [noiseOp_zero_of_isBalanced hbal x]
  simp_rw [hpt]
  exact expect_const (Ψ 0)

/-- At `(abs ρ) = 1`, `E[Ψ(T_ρ f)] = E[Ψ(f)]` for any `Ψ : ℝ → ℝ`. -/
theorem expect_noiseOp_abs_one {N : ℕ} (Ψ : ℝ → ℝ) {f : (Fin N → Bool) → ℝ} {ρ : ℝ}
    (hρ : (abs ρ) = 1) :
    expect (fun x => Ψ (noiseOp ρ f x)) = expect (fun x => Ψ (f x)) := by
  rw [expect_noiseOp_abs_rho Ψ ρ f, hρ]
  congr 1
  funext x
  rw [noiseOp_one]

/-- At `(abs ρ) = 1`, any Boolean `f` and even `Ψ` satisfy `E[Ψ(T_ρ f)] = Ψ(1)`. -/
theorem expect_noiseOp_abs_one_of_isBoolean {N : ℕ} {Ψ : ℝ → ℝ} (heven : ∀ t, Ψ (-t) = Ψ t)
    {f : (Fin N → Bool) → ℝ} (hB : IsBoolean f) {ρ : ℝ} (hρ : (abs ρ) = 1) :
    expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 1 := by
  rw [expect_noiseOp_abs_one Ψ hρ]
  have hpt : ∀ x, Ψ (f x) = Ψ 1 := by
    intro x
    rcases hB x with h | h
    · rw [h]
    · rw [h, heven]
  simp_rw [hpt]
  exact expect_const (Ψ 1)

/-- Sign-reflection via `f̃(x) = f(-x)`: `(T_{-ρ} f)(x) = (T_ρ f̃)(x)` and `f̃` preserves
balancedness, Booleanness, boundedness, and dictatorship. -/
theorem noiseOp_neg_rho_eq_tilde {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ (fun y => f (fun i => !y i)) x := by
  rw [noiseOp_neg_rho, noiseOp_eq_qstab, noiseOp_eq_qstab]
  have hmask : (fun y : Fin N → Bool => f (fun i => !y i)) =
      fun y => f (QStab.reflectMask (fun _ => true) y) := by
    funext y; congr 1; funext i; simp [QStab.reflectMask]
  rw [hmask, QStab.T_comp_reflectMask]
  congr 1
  funext i
  simp [QStab.reflectMask]

/-! ## Part 2: General Convex-Hull Bounded Lift (`ConcaveOn` and `ConvexOn`) -/

section GeneralHull

variable {N : ℕ}

private lemma E_psi_comb {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ : ℝ} (hρ : (abs ρ) ≤ 1) {f₁ f₂ : (Fin N → Bool) → ℝ} (h₁ : QStab.IsBounded f₁)
    (h₂ : QStab.IsBounded f₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) ≤
      QStab.E (fun x => Ψ (QStab.T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  rw [← QStab.E_smul, ← QStab.E_smul, ← QStab.E_add]
  apply QStab.E_mono
  intro x
  rw [QStab.Hull.T_comb]
  have hx1 : QStab.T ρ f₁ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (QStab.abs_T_le_one hρ h₁ x)
  have hx2 : QStab.T ρ f₂ x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (QStab.abs_T_le_one hρ h₂ x)
  simpa only [smul_eq_mul] using hΨ.2 hx1 hx2 ha hb hab

private lemma E_psi_comb_strict {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ : ℝ} (hρ : (abs ρ) ≤ 1) (hρ0 : ρ ≠ 0) {f₁ f₂ : (Fin N → Bool) → ℝ} (h₁ : QStab.IsBounded f₁)
    (h₂ : QStab.IsBounded f₂) (hne : f₁ ≠ f₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) <
      QStab.E (fun x => Ψ (QStab.T ρ (fun y => a * f₁ y + b * f₂ y) x)) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, QStab.T ρ f₁ x ≠ QStab.T ρ f₂ x := by
    by_contra h
    exact hne (QStab.T_injective hρ0 fun x => not_not.mp (not_exists.mp h x))
  have hI : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBounded g → ∀ x, QStab.T ρ g x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun g hg x => abs_le.mp (QStab.abs_T_le_one hρ hg x)
  rw [← QStab.E_smul, ← QStab.E_smul, ← QStab.E_add]
  refine QStab.E_lt_of_le_of_lt (fun x => ?_) x₀ ?_
  · rw [QStab.Hull.T_comb]
    simpa only [smul_eq_mul] using
      hΨ.concaveOn.2 (hI f₁ h₁ x) (hI f₂ h₂ x) ha.le hb.le hab
  · rw [QStab.Hull.T_comb]
    simpa only [smul_eq_mul] using hΨ.2 (hI f₁ h₁ x₀) (hI f₂ h₂ x₀) hx₀ ha hb hab

private lemma hull_concave_aux [Nonempty (Fin N)] {Ψ : ℝ → ℝ}
    (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ) {ρ B : ℝ} (hρ : (abs ρ) ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, QStab.IsBoolean g → QStab.E g = 0 →
      B ≤ QStab.E (fun x => Ψ (QStab.T ρ g x))) :
    ∀ n : ℕ, ∀ f : (Fin N → Bool) → ℝ, QStab.IsBounded f → QStab.E f = 0 →
      (QStab.Hull.fracPts f).card ≤ n → B ≤ QStab.E (fun x => Ψ (QStab.T ρ f x)) := by
  intro n
  induction n with
  | zero =>
    intro f hf hbal hn
    exact hBool f (QStab.Hull.isBoolean_of_fracPts_eq_empty hf
      (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))) hbal
  | succ n ih =>
    intro f hf hbal hn
    by_cases h1 : (QStab.Hull.fracPts f).card ≤ 1
    · have h0 : (QStab.Hull.fracPts f).card = 0 := by
        have := QStab.Hull.card_fracPts_ne_one hf hbal
        omega
      exact hBool f (QStab.Hull.isBoolean_of_fracPts_eq_empty hf (Finset.card_eq_zero.mp h0)) hbal
    · replace h1 : 1 < (QStab.Hull.fracPts f).card := not_le.mp h1
      obtain ⟨f₁, f₂, hf₁, hb₁, hs₁, hf₂, hb₂, hs₂, -, a, b, ha, hb, hab, hcomb⟩ :=
        QStab.Hull.exists_split hf hbal h1
      have e₁ := ih f₁ hf₁ hb₁ (by have := Finset.card_lt_card hs₁; omega)
      have e₂ := ih f₂ hf₂ hb₂ (by have := Finset.card_lt_card hs₂; omega)
      have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
      rw [hfeq]
      calc B = a * B + b * B := by rw [← add_mul, hab, one_mul]
        _ ≤ a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
        _ ≤ _ := E_psi_comb hΨ hρ hf₁ hf₂ ha.le hb.le hab

/-- **Concave convex-hull lift (inequality):** for `N > 0`, `(abs ρ) ≤ 1`, and concave `Ψ` on `[-1, 1]`,
a lower bound `B ≤ E[Ψ(T_ρ g)]` for all balanced Boolean `g` extends to all balanced bounded `f`. -/
theorem hull_concave_ineq (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : (abs ρ) ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x)))
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) :
    B ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [expect_eq_qstab]
  refine hull_concave_aux hΨ hρ (fun g hgB hgE => ?_) _ f hbd
    ((isBalanced_iff_qstab f).mp hbal) le_rfl
  rw [← expect_eq_qstab]
  exact hBool g ((isBalanced_iff_qstab g).mpr hgE) hgB

/-- **Concave convex-hull lift (strictness):** for `N > 0`, `(abs ρ) ≤ 1`, `ρ ≠ 0`, and strictly concave
`Ψ` on `[-1, 1]`, any non-Boolean balanced bounded `f` strictly exceeds `B`. -/
theorem hull_concave_strict (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : (abs ρ) ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      B ≤ expect (fun x => Ψ (noiseOp ρ g x)))
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) (hnb : ¬ IsBoolean f) :
    B < expect (fun x => Ψ (noiseOp ρ f x)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hbalE : QStab.E f = 0 := (isBalanced_iff_qstab f).mp hbal
  have h1 : 1 < (QStab.Hull.fracPts f).card := by
    have hne : (QStab.Hull.fracPts f).card ≠ 0 := fun h0 =>
      hnb (QStab.Hull.isBoolean_of_fracPts_eq_empty hbd (Finset.card_eq_zero.mp h0))
    have := QStab.Hull.card_fracPts_ne_one hbd hbalE
    omega
  obtain ⟨f₁, f₂, hf₁, hb₁, -, hf₂, hb₂, -, hne, a, b, ha, hb, hab, hcomb⟩ :=
    QStab.Hull.exists_split hbd hbalE h1
  have e₁ : B ≤ QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) := by
    rw [← expect_eq_qstab]
    exact hull_concave_ineq hN hΨ.concaveOn hρ hBool ((isBalanced_iff_qstab f₁).mpr hb₁) hf₁
  have e₂ : B ≤ QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) := by
    rw [← expect_eq_qstab]
    exact hull_concave_ineq hN hΨ.concaveOn hρ hBool ((isBalanced_iff_qstab f₂).mpr hb₂) hf₂
  have hfeq : f = fun y => a * f₁ y + b * f₂ y := funext hcomb
  rw [expect_eq_qstab, hfeq]
  calc B = a * B + b * B := by rw [← add_mul, hab, one_mul]
    _ ≤ a * QStab.E (fun x => Ψ (QStab.T ρ f₁ x)) + b * QStab.E (fun x => Ψ (QStab.T ρ f₂ x)) :=
      add_le_add (mul_le_mul_of_nonneg_left e₁ ha.le) (mul_le_mul_of_nonneg_left e₂ hb.le)
    _ < _ := E_psi_comb_strict hΨ hρ hρ0 hf₁ hf₂ hne ha hb hab

/-- **Convex convex-hull lift (inequality):** upper bound `E[Ψ(T_ρ g)] ≤ B` extends from balanced
Boolean to balanced bounded inputs when `Ψ` is convex on `[-1, 1]`. -/
theorem hull_convex_ineq (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : (abs ρ) ≤ 1)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      expect (fun x => Ψ (noiseOp ρ g x)) ≤ B)
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) :
    expect (fun x => Ψ (noiseOp ρ f x)) ≤ B := by
  have h := hull_concave_ineq hN (Ψ := fun t => -Ψ t) hΨ.neg hρ (B := -B) (fun g hgb hgB => by
    rw [expect_neg]; linarith [hBool g hgb hgB]) hbal hbd
  rw [expect_neg] at h
  linarith

/-- **Convex convex-hull lift (strictness):** for `ρ ≠ 0` and strictly convex `Ψ` on `[-1, 1]`,
any non-Boolean balanced bounded `f` is strictly below `B`. -/
theorem hull_convex_strict (hN : 0 < N) {Ψ : ℝ → ℝ} (hΨ : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    {ρ B : ℝ} (hρ : (abs ρ) ≤ 1) (hρ0 : ρ ≠ 0)
    (hBool : ∀ g : (Fin N → Bool) → ℝ, IsBalanced g → IsBoolean g →
      expect (fun x => Ψ (noiseOp ρ g x)) ≤ B)
    {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hbd : IsBounded f) (hnb : ¬ IsBoolean f) :
    expect (fun x => Ψ (noiseOp ρ f x)) < B := by
  have h := hull_concave_strict hN (Ψ := fun t => -Ψ t) hΨ.neg hρ hρ0 (B := -B) (fun g hgb hgB => by
    rw [expect_neg]; linarith [hBool g hgb hgB]) hbal hbd hnb
  rw [expect_neg] at h
  linarith

end GeneralHull

/-! ## Part 3: Master Even-Potential Bounded + Equality Combinators -/

/-- For any even strictly concave `Ψ` on `[-1, 1]`, strict inequality for balanced Boolean
non-dictators at `0 < ρ < 1` implies the full bounded inequality across `(abs ρ) ≤ 1` AND full
dictator-only equality characterization across `0 < (abs ρ) < 1`. -/
theorem even_strictConcave_bounded_and_eq {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) Ψ)
    (hpos : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        Ψ ρ < expect (fun x => Ψ (noiseOp ρ f x))) :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → (abs ρ) ≤ 1 →
        Ψ (abs ρ) ≤ expect (fun x => Ψ (noiseOp ρ f x))) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < (abs ρ) → (abs ρ) < 1 →
        (expect (fun x => Ψ (noiseOp ρ f x)) = Ψ (abs ρ) ↔ IsDictator f)) := by
  have hanti := strictAntiOn_of_even_strictConcaveOn heven hconc
  -- First establish the Boolean inequality for all `(abs ρ) ≤ 1`.
  have hBoolAll : ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced g → IsBoolean g → (abs ρ) ≤ 1 →
        Ψ (abs ρ) ≤ expect (fun x => Ψ (noiseOp ρ g x)) := by
    intro N g ρ hbal hB hρ1
    rcases (abs_nonneg ρ).eq_or_lt with hρ0 | hρ0
    · have hzero : ρ = 0 := abs_eq_zero.mp hρ0.symm
      subst hzero
      rw [abs_zero, expect_noiseOp_zero_of_isBalanced Ψ hbal]
    · rcases hρ1.eq_or_lt with hρeq | hρlt
      · rw [expect_noiseOp_abs_one_of_isBoolean heven hB hρeq, hρeq]
      · rw [expect_noiseOp_abs_rho Ψ ρ g]
        by_cases hd : IsDictator g
        · rw [expect_noiseOp_dictator heven hd (abs ρ), abs_abs]
        · exact (hpos N g (abs ρ) hbal hB hd hρ0 hρlt).le
  -- Lift to bounded functions across all `N` and `(abs ρ) ≤ 1`.
  have hBdd : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → (abs ρ) ≤ 1 →
        Ψ (abs ρ) ≤ expect (fun x => Ψ (noiseOp ρ f x)) := by
    intro N f ρ hbal hbd hρ1
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
        intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
      have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
        intro x; have h := hbal; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
      have hexp : expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
        rw [expect, huniv Fin.elim0, Finset.sum_singleton]; norm_num [noiseOp, h0]
      rw [hexp]
      exact hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨abs_nonneg ρ, hρ1⟩ (abs_nonneg ρ)
    · exact hull_concave_ineq hN hconc.concaveOn hρ1
        (fun g hgb hgB => hBoolAll N g ρ hgb hgB hρ1) hbal hbd
  refine ⟨hBdd, ?_⟩
  intro N f ρ hbal hbd hρ0 hρ1
  refine ⟨fun heq => ?_, fun hd => expect_noiseOp_dictator heven hd ρ⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
      intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
    have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
      intro x; have h := hbal; rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
    have hexp : expect (fun x => Ψ (noiseOp ρ f x)) = Ψ 0 := by
      rw [expect, huniv Fin.elim0, Finset.sum_singleton]; norm_num [noiseOp, h0]
    have hlt := hanti ⟨le_rfl, zero_le_one⟩ ⟨hρ0.le, hρ1.le⟩ hρ0
    linarith
  · by_cases hB : IsBoolean f
    · by_contra hnd
      rw [expect_noiseOp_abs_rho Ψ ρ f] at heq
      have hlt := hpos N f (abs ρ) hbal hB hnd hρ0 hρ1
      linarith
    · have hρne : ρ ≠ 0 := abs_pos.mp hρ0
      have hlt := hull_concave_strict hN hconc hρ1.le hρne
        (fun g hgb hgB => hBoolAll N g ρ hgb hgB hρ1.le) hbal hbd hB
      linarith

/-- Dual combinator for any even strictly convex `Ψ` on `[-1, 1]`. -/
theorem even_strictConvex_bounded_and_eq {Ψ : ℝ → ℝ}
    (heven : ∀ t, Ψ (-t) = Ψ t) (hconv : StrictConvexOn ℝ (Set.Icc (-1) 1) Ψ)
    (hneg : ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => Ψ (noiseOp ρ f x)) < Ψ ρ) :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → (abs ρ) ≤ 1 →
        expect (fun x => Ψ (noiseOp ρ f x)) ≤ Ψ (abs ρ)) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < (abs ρ) → (abs ρ) < 1 →
        (expect (fun x => Ψ (noiseOp ρ f x)) = Ψ (abs ρ) ↔ IsDictator f)) := by
  have h := even_strictConcave_bounded_and_eq (Ψ := fun t => -Ψ t)
    (fun t => by rw [heven]) hconv.neg (fun N f ρ hbal hB hnd h0 h1 => by
      rw [expect_neg]; linarith [hneg N f ρ hbal hB hnd h0 h1])
  refine ⟨fun N f ρ hbal hbd hρ1 => ?_, fun N f ρ hbal hbd hρ0 hρ1 => ?_⟩
  · have h1 := h.1 N f ρ hbal hbd hρ1
    rw [expect_neg] at h1
    linarith
  · have h2 := h.2 N f ρ hbal hbd hρ0 hρ1
    rw [expect_neg, neg_inj] at h2
    exact h2

/-! ## Part 4: Coordinate Monotone Rearrangement for `F9` & Stage H1/H2 Master Reduction -/

/-- Dictatorship is preserved under coordinate reflections `reflectMask m`. -/
theorem isDictator_of_comp_reflectMask {N : ℕ} {f g : (Fin N → Bool) → ℝ} (m : Fin N → Bool)
    (hfg : ∀ x, g x = f (QStab.reflectMask m x)) (hg : IsDictator g) : IsDictator f := by
  obtain ⟨i, hi | hi⟩ := hg
  · refine ⟨i, ?_⟩
    cases hm : m i
    · left
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      simp [QStab.reflectMask, hm]
    · right
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      cases hx : x i <;> simp [QStab.reflectMask, hm, hx]
  · refine ⟨i, ?_⟩
    cases hm : m i
    · right
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      simp [QStab.reflectMask, hm]
    · left
      intro x
      have h1 := hfg (QStab.reflectMask m x)
      rw [QStab.reflectMask_reflectMask] at h1
      rw [← h1, hi (QStab.reflectMask m x)]
      cases hx : x i <;> simp [QStab.reflectMask, hm, hx]

/-- Coordinate monotone rearrangement for `F9` (with equality characterization via reflections). -/
theorem compression_F9 {N : ℕ} {f : (Fin N → Bool) → ℝ} (hbal : IsBalanced f) (hB : IsBoolean f)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ g : (Fin N → Bool) → ℝ,
      IsBalanced g ∧ IsBoolean g ∧ IsMonotone g ∧
      expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) ∧
      (0 < ρ → ρ < 1 →
        expect (fun x => F9 (noiseOp ρ f x)) = expect (fun x => F9 (noiseOp ρ g x)) →
        ∃ m : Fin N → Bool, ∀ x, g x = f (QStab.reflectMask m x)) := by
  have hconc : StrictConcaveOn ℝ (Set.Icc (-1) 1) (fun t => -F9 t) := strictConvexOn_F9_Icc.neg
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ :=
    QStab.Compression.compression_general hconc.concaveOn hB hρ0 hρ1
  have hgbal : IsBalanced g := (isBalanced_iff_qstab g).mpr (hgE.trans ((isBalanced_iff_qstab f).mp hbal))
  have hle : expect (fun x => F9 (noiseOp ρ f x)) ≤ expect (fun x => F9 (noiseOp ρ g x)) := by
    simp_rw [← noiseOp_eq_qstab] at hgle
    rw [← expect_eq_qstab, ← expect_eq_qstab, expect_neg, expect_neg] at hgle
    linarith
  refine ⟨g, hgbal, hgB, hgM, hle, ?_⟩
  intro h0 h1 heq
  apply hgeq hconc h0 h1
  simp_rw [← noiseOp_eq_qstab]
  rw [← expect_eq_qstab, ← expect_eq_qstab, expect_neg, expect_neg, heq]

/-- **Single core monotone-Boolean `q = 9` proposition:**
every balanced monotone Boolean non-dictator `g` and `0 < ρ < 1` satisfy `E[F_9(T_ρ g)] < F_9(ρ)`. -/
def MonotoneQ9Strict : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced g → IsBoolean g → IsMonotone g → ¬ IsDictator g → 0 < ρ → ρ < 1 →
      expect (fun x => F9 (noiseOp ρ g x)) < F9 ρ

/-- Strict `q = 9` inequality for ALL balanced Boolean non-dictators from `MonotoneQ9Strict`. -/
theorem boolean_F9_strict_of_monotone (hM : MonotoneQ9Strict) :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ := by
  intro N f ρ hbal hB hnd hρ0 hρ1
  obtain ⟨g, hgbal, hgB, hgM, hle, hgeq⟩ := compression_F9 hbal hB hρ0.le hρ1.le
  by_cases hgd : IsDictator g
  · have hgval : expect (fun x => F9 (noiseOp ρ g x)) = F9 ρ := by
      rw [expect_noiseOp_dictator F9_neg hgd ρ, abs_of_pos hρ0]
    refine lt_of_le_of_ne (hle.trans_eq hgval) ?_
    intro heq
    obtain ⟨m, hm⟩ := hgeq hρ0 hρ1 (heq.trans hgval.symm)
    exact hnd (isDictator_of_comp_reflectMask m hm hgd)
  · exact lt_of_le_of_lt hle (hM N g ρ hgbal hgB hgM hgd hρ0 hρ1)

/-- Strict `S_9` inequality for all balanced Boolean non-dictators from `MonotoneQ9Strict`. -/
theorem boolean_Sq9_strict_of_monotone (hM : MonotoneQ9Strict) :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < ρ → ρ < 1 →
        expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ := by
  intro N f ρ hbal hB hnd hρ0 hρ1
  have hF9 := boolean_F9_strict_of_monotone hM N f ρ hbal hB hnd hρ0 hρ1
  have hrew : expect (fun x => Sq 9 (noiseOp ρ f x)) =
      (expect (fun x => F9 (noiseOp ρ f x)) + 1) / 256 := by
    have hpt : (fun x => Sq 9 (noiseOp ρ f x)) =
        fun x => (1 / 256 : ℝ) * (F9 (noiseOp ρ f x) + 1) := by
      funext x; rw [Sq_nine_eq]; ring
    rw [hpt, expect_smul, expect_add, expect_const]
    ring
  rw [hrew, Sq_nine_eq]
  linarith

/-- Reduction to **H1b (`YuQ9AtNineBounded`)** and **H1c (`YuQ9AtNineBoundedEq`)**. -/
theorem yuQ9AtNine_of_monotone (hM : MonotoneQ9Strict) :
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq := by
  have h := even_strictConvex_bounded_and_eq F9_neg strictConvexOn_F9_Icc
    (boolean_F9_strict_of_monotone hM)
  refine ⟨fun N f ρ hbal hB hρ => h.1 N f ρ hbal (isBounded_of_isBoolean hB) hρ, h.1, h.2⟩

/-- Reduction to **H2c (`YuQ9Interval19Bounded`)** and **H2d (`YuQ9Interval19BoundedEq`)**
(and hence **H2a** and **H2b**). -/
theorem yuQ9Interval19_of_monotone (hM : MonotoneQ9Strict) :
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq := by
  have hq_strict : ∀ q : ℝ, 1 < q → q ≤ 9 →
      (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBounded f → (abs ρ) ≤ 1 →
          expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q (abs ρ)) ∧
      (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
        IsBalanced f → IsBounded f → 0 < (abs ρ) → (abs ρ) < 1 →
          (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q (abs ρ) ↔ IsDictator f)) := by
    intro q hq1 hq9
    refine even_strictConvex_bounded_and_eq (Sq_neg q) (strictConvexOn_Sq hq1) ?_
    intro N f ρ hbal hB hnd hρ0 hρ1
    exact delta_neg_Ioc_one_nine_of_nine_neg hbal hB hnd hρ0 hρ1
      (boolean_Sq9_strict_of_monotone hM N f ρ hbal hB hnd hρ0 hρ1) q hq1 hq9
  have h19Bd : YuQ9Interval19Bounded := by
    intro N f ρ q hbal hbd hρ hq1 hq9
    rcases eq_or_lt_of_le hq1 with rfl | hq1gt
    · simp_rw [Sq_one_exp]
      rw [expect_const]
    · exact (hq_strict q hq1gt hq9).1 N f ρ hbal hbd hρ
  have h19Eq : YuQ9Interval19BoundedEq := by
    intro N f ρ q hbal hbd hρ0 hρ1 hq1 hq9
    exact (hq_strict q hq1 hq9).2 N f ρ hbal hbd hρ0 hρ1
  have h19Bool : YuQ9Interval19Boolean := fun N f ρ q hbal hB hρ hq1 hq9 =>
    h19Bd N f ρ q hbal (isBounded_of_isBoolean hB) hρ hq1 hq9
  have h29Bool : YuQ9Interval29Boolean := fun N f ρ q hbal hB hρ hq2 hq9 =>
    h19Bool N f ρ q hbal hB hρ (by linarith) hq9
  exact ⟨h29Bool, h19Bool, h19Bd, h19Eq⟩

/-- **Master Reduction Theorem (Stages H1 + H2):**
All 7 Stage H1 and Stage H2 headline statements of `YuQ9.Spec` follow unconditionally from
`MonotoneQ9Strict`. -/
theorem stageH1H2_of_monotoneQ9Strict (hM : MonotoneQ9Strict) :
    YuQ9AtNineBoolean ∧ YuQ9AtNineBounded ∧ YuQ9AtNineBoundedEq ∧
    YuQ9Interval29Boolean ∧ YuQ9Interval19Boolean ∧
    YuQ9Interval19Bounded ∧ YuQ9Interval19BoundedEq := by
  obtain ⟨h9Bool, h9Bd, h9Eq⟩ := yuQ9AtNine_of_monotone hM
  obtain ⟨h29Bool, h19Bool, h19Bd, h19Eq⟩ := yuQ9Interval19_of_monotone hM
  exact ⟨h9Bool, h9Bd, h9Eq, h29Bool, h19Bool, h19Bd, h19Eq⟩

end YuQ9.Reduction.SortHull
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.HeadlineH0`: All Six Stage H0 Headline Theorems (Complete, Zero `sorry`)

Exports complete, unconditional, `sorry`-free proofs of all six Stage H0 headline `Prop` statements
in `YuQ9/Spec.lean`, across all dimensions `N ≥ 0`, all balanced bounded `f : {-1, 1}^N → [-1, 1]`,
and all correlations `ρ ∈ [-1, 1]`:

* **H0a (`yuBalancedCKBounded : YuBalancedCKBounded`):**
  Balanced Courtade–Kumar (`q = 1`): `h_2((1 + (abs ρ))/2) ≤ E[h_2((1 + T_ρ f)/2)]`.
* **H0b (`yuBalancedCKBoundedEq : YuBalancedCKBoundedEq`):**
  For `0 < (abs ρ) < 1`, equality holds iff `f` is a signed dictator.
* **H0c (`yuQHalfToOneBounded : YuQHalfToOneBounded`):**
  For `1/2 ≤ q ≤ 1`, `S_q((abs ρ)) ≤ E[S_q(T_ρ f)]`.
* **H0d (`yuQHalfToOneBoundedEq : YuQHalfToOneBoundedEq`):**
  For `1/2 ≤ q < 1` and `0 < (abs ρ) < 1`, equality holds iff `f` is a signed dictator.
* **H0e (`yuQOneToTwoBounded : YuQOneToTwoBounded`):**
  For `1 ≤ q ≤ 2`, `E[S_q(T_ρ f)] ≤ S_q((abs ρ))`.
* **H0f (`yuQOneToTwoBoundedEq : YuQOneToTwoBoundedEq`):**
  For `1 < q ≤ 2` and `0 < (abs ρ) < 1`, equality holds iff `f` is a signed dictator.

All six follow directly from the already-verified `q = 1/2` theorem (`YuHalf.Headline`), the
exponential Descartes rule of signs with multiplicities (`YuQ9.Reduction.Descartes`), and
convex-hull extremality (`YuQ9.Reduction.SortHull`).
-/

namespace YuQ9

open YuQ9.Spec
open YuQ9.SpecSanity
open YuQ9.Bridge
open YuQ9.Reduction.Descartes
open YuQ9.Reduction.SortHull

private theorem ck_both : YuBalancedCKBounded ∧ YuBalancedCKBoundedEq :=
  even_strictConcave_bounded_and_eq h2_half_neg strictConcaveOn_h2_half
    (fun _ _ _ hbal hB hnd hρ0 hρ1 => ck_strict_boolean hbal hB hnd hρ0 hρ1)

/-- **H0a (Balanced Courtade–Kumar, bounded):**
For every `N ≥ 0`, balanced bounded `f : {-1, 1}^N → [-1, 1]`, and `(abs ρ) ≤ 1`,
`h_2((1 + (abs ρ))/2) ≤ E[h_2((1 + T_ρ f)/2)]`. -/
theorem yuBalancedCKBounded : YuBalancedCKBounded :=
  ck_both.1

/-- **H0b (Balanced Courtade–Kumar equality cases):**
For `0 < (abs ρ) < 1`, equality holds iff `f` is a signed dictator. -/
theorem yuBalancedCKBoundedEq : YuBalancedCKBoundedEq :=
  ck_both.2

/-- **H0c (`q ∈ [1/2, 1]` bounded inequality):**
For every `N ≥ 0`, balanced bounded `f`, `(abs ρ) ≤ 1`, and `1/2 ≤ q ≤ 1`,
`S_q((abs ρ)) ≤ E[S_q(T_ρ f)]`. -/
theorem yuQHalfToOneBounded : YuQHalfToOneBounded := by
  intro N f ρ q hbal hbd hρ hqhalf hq1
  rcases eq_or_lt_of_le hq1 with rfl | hqlt
  · simp_rw [Sq_one_exp]
    rw [expect_const]
  · have h := even_strictConcave_bounded_and_eq (Sq_neg q) (strictConcaveOn_Sq (by linarith) hqlt)
      (fun _ _ _ hgb hgB hnd h0 h1 => delta_pos_Ico_half_one hgb hgB hnd h0 h1 hqhalf hqlt)
    exact h.1 N f ρ hbal hbd hρ

/-- **H0d (`q ∈ [1/2, 1)` bounded equality cases):**
For `1/2 ≤ q < 1` and `0 < (abs ρ) < 1`, equality holds iff `f` is a signed dictator. -/
theorem yuQHalfToOneBoundedEq : YuQHalfToOneBoundedEq := by
  intro N f ρ q hbal hbd hρ0 hρ1 hqhalf hqlt
  have h := even_strictConcave_bounded_and_eq (Sq_neg q) (strictConcaveOn_Sq (by linarith) hqlt)
    (fun _ _ _ hgb hgB hnd h0 h1 => delta_pos_Ico_half_one hgb hgB hnd h0 h1 hqhalf hqlt)
  exact h.2 N f ρ hbal hbd hρ0 hρ1

/-- **H0e (`q ∈ [1, 2]` bounded inequality):**
For every `N ≥ 0`, balanced bounded `f`, `(abs ρ) ≤ 1`, and `1 ≤ q ≤ 2`,
`E[S_q(T_ρ f)] ≤ S_q((abs ρ))`. -/
theorem yuQOneToTwoBounded : YuQOneToTwoBounded := by
  intro N f ρ q hbal hbd hρ hq1 hq2
  rcases eq_or_lt_of_le hq1 with rfl | hqgt
  · simp_rw [Sq_one_exp]
    rw [expect_const]
  · have h := even_strictConvex_bounded_and_eq (Sq_neg q) (strictConvexOn_Sq hqgt)
      (fun _ _ _ hgb hgB hnd h0 h1 => delta_neg_Ioc_one_two hgb hgB hnd h0 h1 hqgt hq2)
    exact h.1 N f ρ hbal hbd hρ

/-- **H0f (`q ∈ (1, 2]` bounded equality cases):**
For `1 < q ≤ 2` and `0 < (abs ρ) < 1`, equality holds iff `f` is a signed dictator. -/
theorem yuQOneToTwoBoundedEq : YuQOneToTwoBoundedEq := by
  intro N f ρ q hbal hbd hρ0 hρ1 hqgt hq2
  have h := even_strictConvex_bounded_and_eq (Sq_neg q) (strictConvexOn_Sq hqgt)
    (fun _ _ _ hgb hgB hnd h0 h1 => delta_neg_Ioc_one_two hgb hgB hnd h0 h1 hqgt hq2)
  exact h.2 N f ρ hbal hbd hρ0 hρ1

end YuQ9


