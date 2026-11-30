-- Prove2me | Definitions.hex_88.hex_ff.Def_DetPermanentApprox_P_06_algeval
-- name    : DetPermanentApprox_P_06_algeval
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:20:11.396108+00:00
-- url     : https://prove2.me/theorems/88ff0b3d-233a-4d31-9d75-eb1bdeaa41f2
-- title:
--   Exact evaluation of the surrogate: enumeration identities and parameter bounds
-- statement:
--   Identities relating the surrogate polynomial of Theorem 3.1 and its vertex derivatives to matching enumeration sums and scalar recurrences (`DetPermanentApprox_Alg_Eval`), the derivation rules of vertex Euler derivatives, and bounds on the truncation degree $m\le146K\log(2K/\eta)$ and $m\le3\cdot10^6\,4^s(s+1)^3$.
--
--   **Formalization Note** This file is part of a verified library (proofs included) for the real-RAM implementation of the algorithm behind Theorem 1.1.
-- source:
--   Infrastructure for Dong–Jain, STOC 2027 #704, Theorem 1.1

import Mathlib
import Definitions.hex_4c.hex_80.Def_DetPermanentApprox_Alg_Eval
import Definitions.hex_7a.hex_6a.Def_DetPermanentApprox_Main_Surrogate
import Definitions.hex_d5.hex_ac.Def_DetPermanentApprox_Main_Numerical

-- ===== Sol_ALGEVAL_deriv =====
section

/-! Algebra of `vertexDerivative` (a derivation) and of `evalQ` (a ring hom). -/

namespace DetPermanentApprox.AlgEval

open DetPermanentApprox.Main DetPermanentApprox.Alg MvPolynomial
open scoped BigOperators

section deriv
variable {V E : Type} [Fintype E] [DecidableEq E] (G : Main.Graph V E) (z : V)

open Classical in
/-- `vertexDerivative G z` packaged as a derivation. -/
noncomputable def vD : Derivation ℚ (Main.Poly E) (Main.Poly E) :=
  ∑ e, if Incident G z e then (X e : Main.Poly E) • pderiv e else 0

theorem vertexDerivative_eq_vD (P : Main.Poly E) : vertexDerivative G z P = vD G z P := by
  classical
  unfold vertexDerivative vD
  have h : ∀ D : Derivation ℚ (Main.Poly E) (Main.Poly E), D P =
      Derivation.coeFnAddMonoidHom D P := fun _ => rfl
  rw [h, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [Derivation.coeFnAddMonoidHom_apply]

theorem vD_add (P Q : Main.Poly E) :
    vertexDerivative G z (P + Q) = vertexDerivative G z P + vertexDerivative G z Q := by
  simp [vertexDerivative_eq_vD]

theorem vD_sub (P Q : Main.Poly E) :
    vertexDerivative G z (P - Q) = vertexDerivative G z P - vertexDerivative G z Q := by
  simp [vertexDerivative_eq_vD]

theorem vD_mul (P Q : Main.Poly E) :
    vertexDerivative G z (P * Q) =
      vertexDerivative G z P * Q + P * vertexDerivative G z Q := by
  simp only [vertexDerivative_eq_vD, Derivation.leibniz, smul_eq_mul]; ring

theorem vD_C (a : ℚ) : vertexDerivative G z (C a) = 0 := by
  simp [vertexDerivative_eq_vD]

theorem vD_zero : vertexDerivative G z 0 = 0 := by
  simp [vertexDerivative_eq_vD]

theorem vD_C_mul (a : ℚ) (P : Main.Poly E) :
    vertexDerivative G z (C a * P) = C a * vertexDerivative G z P := by
  rw [vD_mul, vD_C]; ring

theorem vD_sum {ι : Type} (s : Finset ι) (f : ι → Main.Poly E) :
    vertexDerivative G z (∑ i ∈ s, f i) = ∑ i ∈ s, vertexDerivative G z (f i) := by
  simp [vertexDerivative_eq_vD]

open Classical in
theorem vD_X (e : E) :
    vertexDerivative G z (X e) = if Incident G z e then X e else 0 := by
  unfold vertexDerivative
  rw [Finset.sum_eq_single e]
  · split_ifs <;> simp
  · intro b _ hb
    split_ifs <;> simp [pderiv_X, hb.symm]
  · simp

end deriv

section evalQ
variable {E : Type}

theorem evalQ_add (P Q : Main.Poly E) (w : E → ℚ) : evalQ (P + Q) w = evalQ P w + evalQ Q w := by
  simp [evalQ]
theorem evalQ_sub (P Q : Main.Poly E) (w : E → ℚ) : evalQ (P - Q) w = evalQ P w - evalQ Q w := by
  simp [evalQ]
theorem evalQ_mul (P Q : Main.Poly E) (w : E → ℚ) : evalQ (P * Q) w = evalQ P w * evalQ Q w := by
  simp [evalQ]
theorem evalQ_C (a : ℚ) (w : E → ℚ) : evalQ (C a : Main.Poly E) w = a := by simp [evalQ]
theorem evalQ_X (e : E) (w : E → ℚ) : evalQ (X e : Main.Poly E) w = w e := by simp [evalQ]
theorem evalQ_zero (w : E → ℚ) : evalQ (0 : Main.Poly E) w = 0 := by simp [evalQ]
theorem evalQ_sum {ι : Type} (s : Finset ι) (f : ι → Main.Poly E) (w : E → ℚ) :
    evalQ (∑ i ∈ s, f i) w = ∑ i ∈ s, evalQ (f i) w := by simp [evalQ]
theorem evalQ_prod {ι : Type} (s : Finset ι) (f : ι → Main.Poly E) (w : E → ℚ) :
    evalQ (∏ i ∈ s, f i) w = ∏ i ∈ s, evalQ (f i) w := by simp [evalQ]

/-- Real evaluation of a rational polynomial at rational points is the cast of `evalQ`. -/
theorem evaluate_cast (P : Main.Poly E) (w : E → ℚ) :
    evaluate P (fun e => (w e : ℝ)) = (evalQ P w : ℝ) := by
  unfold evaluate evalQ
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p e hp => simp [hp]

end evalQ

end DetPermanentApprox.AlgEval

end

-- ===== Sol_ALGEVAL_numeric =====
section

/-! Numeric recurrences for the surrogate polynomial and its vertex derivatives. -/

namespace DetPermanentApprox.AlgEval

open DetPermanentApprox.Main DetPermanentApprox.Alg MvPolynomial
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Main.Graph V E) (z : V)

open Classical in
theorem vD_prod_X (S : Finset E) :
    vertexDerivative G z (∏ e ∈ S, (X e : Main.Poly E)) =
      C ((S.filter (fun e => Incident G z e)).card : ℚ) * ∏ e ∈ S, (X e : Main.Poly E) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ← C_1, vD_C]; simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, vD_mul, ih, vD_X, Finset.filter_insert]
    by_cases h : Incident G z a
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp [ha])]
      push_cast; rw [C_add, C_1]; ring
    · rw [if_neg h, if_neg h, zero_mul, zero_add]; ring

open Classical in
theorem vD_matching_monomial (M : Matching G) :
    vertexDerivative G z (∏ e ∈ M.val, (X e : Main.Poly E)) =
      if ∃ e ∈ M.val, Incident G z e then ∏ e ∈ M.val, (X e : Main.Poly E) else 0 := by
  rw [vD_prod_X]
  have hcard : (M.val.filter (fun e => Incident G z e)).card =
      if ∃ e ∈ M.val, Incident G z e then 1 else 0 := by
    split_ifs with h
    · obtain ⟨e, he, hz⟩ := h
      rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hzf⟩
        by_contra hne
        exact M.property f hf e he hne z hzf hz
      · rintro rfl; exact ⟨he, hz⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he hz; exact h ⟨e, he, hz⟩
  rw [hcard]; split_ifs <;> simp

open Classical in
/-- Evaluated vertex derivative of the matching polynomial: total weight of the size-`j`
matchings covering `z`. -/
theorem evalQ_vD_matchingPolynomial (j : ℕ) (w : E → ℚ) :
    evalQ (vertexDerivative G z (matchingPolynomial G j)) w =
      ∑ M : Matching G, if M.val.card = j ∧ ∃ e ∈ M.val, Incident G z e then
        ∏ e ∈ M.val, w e else 0 := by
  unfold matchingPolynomial
  rw [vD_sum, evalQ_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs with h1 h2 h2
  · rw [vD_matching_monomial, if_pos h2.2, evalQ_prod]; simp [evalQ_X]
  · rw [vD_matching_monomial, if_neg (fun h => h2 ⟨h1, h⟩), evalQ_zero]
  · exact absurd h2.1 h1
  · rw [vD_zero, evalQ_zero]

theorem evalQ_matchingPolynomial (j : ℕ) (w : E → ℚ) :
    evalQ (matchingPolynomial G j) w =
      ∑ M : Matching G, if M.val.card = j then ∏ e ∈ M.val, w e else 0 := by
  unfold matchingPolynomial
  rw [evalQ_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  split_ifs
  · rw [evalQ_prod]; simp [evalQ_X]
  · exact evalQ_zero w

/-! ### Recurrences -/

theorem evalQ_sCoefficient (K : ℚ) (l : ℕ) (w : E → ℚ) :
    evalQ (sCoefficient G K l) w = numericS K (fun j => evalQ (matchingPolynomial G j) w) l := by
  unfold sCoefficient numericS
  rw [evalQ_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalQ_mul, evalQ_C]

theorem evalQ_vD_sCoefficient (K : ℚ) (l : ℕ) (w : E → ℚ) :
    evalQ (vertexDerivative G z (sCoefficient G K l)) w =
      numericS K (fun j => evalQ (vertexDerivative G z (matchingPolynomial G j)) w) l := by
  unfold sCoefficient numericS
  rw [vD_sum, evalQ_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vD_C_mul, evalQ_mul, evalQ_C]

theorem getD_map_evalQ (L : List (Main.Poly E)) (j : ℕ) (f : Main.Poly E → ℚ) (hf : f 0 = 0) :
    (L.map f).getD j 0 = f (L.getD j 0) := by
  rw [← hf, List.getD_map]

theorem length_lambdaCoefficients (K : ℚ) (l : ℕ) : (lambdaCoefficients G K l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [lambdaCoefficients, ih]

/-- The evaluated list of `λ`'s satisfies the numeric recurrence. -/
theorem map_evalQ_lambdaCoefficients (K : ℚ) (w : E → ℚ) (l : ℕ) :
    (lambdaCoefficients G K l).map (fun P => evalQ P w) =
      numericLambdas (fun l => evalQ (sCoefficient G K l) w) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [lambdaCoefficients, numericLambdas, List.map_append, List.map_cons, List.map_nil,
      ih.symm]
    congr 2
    rw [evalQ_sub, evalQ_mul, evalQ_C, evalQ_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [evalQ_mul, evalQ_mul, evalQ_C, getD_map_evalQ _ _ (fun P => evalQ P w) (evalQ_zero w)]

/-- The evaluated vertex derivatives of the `λ`'s satisfy the differentiated recurrence. -/
theorem map_evalQ_vD_lambdaCoefficients (K : ℚ) (w : E → ℚ) (l : ℕ) :
    (lambdaCoefficients G K l).map (fun P => evalQ (vertexDerivative G z P) w) =
      numericDLambdas (fun l => evalQ (sCoefficient G K l) w)
        (fun l => evalQ (vertexDerivative G z (sCoefficient G K l)) w) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [lambdaCoefficients, numericDLambdas, List.map_append, List.map_cons, List.map_nil,
      ih.symm, (map_evalQ_lambdaCoefficients G K w l).symm]
    congr 2
    rw [vD_sub, vD_C_mul, vD_sum, evalQ_sub, evalQ_mul, evalQ_C, evalQ_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [vD_mul, vD_C, evalQ_add, evalQ_mul, evalQ_zero, evalQ_C,
      getD_map_evalQ _ _ (fun P => evalQ P w) (evalQ_zero w),
      getD_map_evalQ _ _ (fun P => evalQ (vertexDerivative G z P) w) (by simp [vD_zero, evalQ_zero])]
    ring

theorem evalQ_taylorPolynomial (K : ℚ) (m : ℕ) (w : E → ℚ) :
    evalQ (taylorPolynomial G K m) w =
      numericTaylor K m (numericLambdas (fun l => evalQ (sCoefficient G K l) w) m) := by
  unfold taylorPolynomial numericTaylor
  rw [evalQ_sum, ← map_evalQ_lambdaCoefficients]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalQ_mul, evalQ_C, getD_map_evalQ _ _ (fun P => evalQ P w) (evalQ_zero w)]

theorem evalQ_vD_taylorPolynomial (K : ℚ) (m : ℕ) (w : E → ℚ) :
    evalQ (vertexDerivative G z (taylorPolynomial G K m)) w =
      numericTaylor K m (numericDLambdas (fun l => evalQ (sCoefficient G K l) w)
        (fun l => evalQ (vertexDerivative G z (sCoefficient G K l)) w) m) := by
  unfold taylorPolynomial numericTaylor
  rw [vD_sum, evalQ_sum, ← map_evalQ_vD_lambdaCoefficients]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vD_C_mul, evalQ_mul, evalQ_C,
    getD_map_evalQ _ _ (fun P => evalQ (vertexDerivative G z P) w) (by simp [vD_zero, evalQ_zero])]

/-- **Numeric value of the surrogate.** -/
theorem evalQ_surrogate (K : ℚ) (η : ℝ) (w : E → ℚ) :
    evalQ (surrogate G K η) w =
      numericSurrogate K (truncationDegree K η) (decide (Fintype.card E = 0))
        (fun j => evalQ (matchingPolynomial G j) w) (∑ e, w e) := by
  unfold surrogate numericSurrogate
  by_cases h : Fintype.card E = 0
  · simp [h, evalQ_zero]
  · simp only [h, if_false, decide_false, Bool.false_eq_true]
    rw [evalQ_add, evalQ_mul, evalQ_C, evalQ_sum, evalQ_taylorPolynomial]
    congr 2
    · congr 1; funext l; exact evalQ_sCoefficient G K l w
    · simp [evalQ_X]

open Classical in
/-- **Numeric value of the vertex derivative of the surrogate.** -/
theorem evalQ_vD_surrogate (K : ℚ) (η : ℝ) (w : E → ℚ) :
    evalQ (vertexDerivative G z (surrogate G K η)) w =
      numericDSurrogate K (truncationDegree K η) (decide (Fintype.card E = 0))
        (fun j => evalQ (matchingPolynomial G j) w)
        (fun j => evalQ (vertexDerivative G z (matchingPolynomial G j)) w)
        (∑ e, if Incident G z e then w e else 0) := by
  unfold surrogate numericDSurrogate
  by_cases h : Fintype.card E = 0
  · simp [h, vD_zero, evalQ_zero]
  · simp only [h, if_false, decide_false, Bool.false_eq_true]
    rw [vD_add, vD_C_mul, vD_sum, evalQ_add, evalQ_mul, evalQ_C, evalQ_sum,
      evalQ_vD_taylorPolynomial]
    congr 2
    · congr 1
      · funext l; exact evalQ_sCoefficient G K l w
      · funext l; exact evalQ_vD_sCoefficient G z K l w
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [vD_X]; split_ifs
      · exact evalQ_X e w
      · exact evalQ_zero w

end DetPermanentApprox.AlgEval

end

-- ===== Sol_ALGEVAL_enum =====
section

/-! Nested-loop enumeration of the matchings of the support graph of `C`. -/

namespace DetPermanentApprox.AlgEval

open DetPermanentApprox.Main DetPermanentApprox.Alg MvPolynomial
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ)

/-- The support edge `(i,c)`. -/
def mkE (i c : Fin n) (h : 0 < C i c) : Support (realMatrix C) :=
  ⟨(i, c), by simpa [realMatrix] using h⟩

/-- Edge sets of size `j`, rows `≥ r`, columns outside `U`, distinct rows and columns. -/
def Good (j r : ℕ) (U : Finset (Fin n)) (S : Finset (Support (realMatrix C))) : Prop :=
  S.card = j ∧ (∀ e ∈ S, r ≤ e.val.1.val ∧ e.val.2 ∉ U) ∧
    (∀ e ∈ S, ∀ f ∈ S, e ≠ f → e.val.1 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2)

open Classical in
noncomputable def goodSet (j r : ℕ) (U : Finset (Fin n)) :
    Finset (Finset (Support (realMatrix C))) :=
  Finset.univ.filter (Good C j r U)

theorem mem_goodSet {j r : ℕ} {U : Finset (Fin n)} {S : Finset (Support (realMatrix C))} :
    S ∈ goodSet C j r U ↔ Good C j r U S := by
  classical
  simp [goodSet]

theorem goodSet_zero (r : ℕ) (U : Finset (Fin n)) : goodSet C 0 r U = {∅} := by
  ext S
  rw [mem_goodSet, Finset.mem_singleton]
  constructor
  · rintro ⟨h, -, -⟩; exact Finset.card_eq_zero.mp h
  · rintro rfl; exact ⟨rfl, by simp, by simp⟩

theorem notMem_of_good {j : ℕ} {i c : Fin n} {U : Finset (Fin n)} (h : 0 < C i c)
    {S : Finset (Support (realMatrix C))} (hS : Good C j (i.val + 1) U S) :
    mkE C i c h ∉ S := by
  intro hm
  have := (hS.2.1 _ hm).1
  simp [mkE] at this

/-- One step of the enumeration: split off the edge with the smallest row. -/
theorem sum_goodSet_succ (F : Finset (Support (realMatrix C)) → ℚ) (j r : ℕ)
    (U : Finset (Fin n)) :
    ∑ S ∈ goodSet C (j + 1) r U, F S =
      ∑ i : Fin n, if r ≤ i.val then ∑ c : Fin n,
        (if h : c ∉ U ∧ 0 < C i c then
          ∑ S' ∈ goodSet C j (i.val + 1) (insert c U), F (insert (mkE C i c h.2) S')
        else 0) else 0 := by
  classical
  -- rewrite the right side as a sum over support edges
  have hR : (∑ i : Fin n, if r ≤ i.val then ∑ c : Fin n,
        (if h : c ∉ U ∧ 0 < C i c then
          ∑ S' ∈ goodSet C j (i.val + 1) (insert c U), F (insert (mkE C i c h.2) S')
        else 0) else 0) =
      ∑ e : Support (realMatrix C), if r ≤ e.val.1.val ∧ e.val.2 ∉ U then
        ∑ S' ∈ goodSet C j (e.val.1.val + 1) (insert e.val.2 U), F (insert e S') else 0 := by
    let g : Fin n × Fin n → ℚ := fun x =>
      if h : 0 < realMatrix C x.1 x.2 then
        (if r ≤ x.1.val ∧ x.2 ∉ U then
          ∑ S' ∈ goodSet C j (x.1.val + 1) (insert x.2 U), F (insert ⟨x, h⟩ S') else 0)
      else 0
    have h1 : (∑ e : Support (realMatrix C), if r ≤ e.val.1.val ∧ e.val.2 ∉ U then
        ∑ S' ∈ goodSet C j (e.val.1.val + 1) (insert e.val.2 U), F (insert e S') else 0) =
        ∑ x, g x := by
      symm
      rw [← Finset.sum_filter_of_ne (s := Finset.univ) (f := g)
        (p := fun x : Fin n × Fin n => 0 < realMatrix C x.1 x.2)
        (fun x _ hx => by by_contra hp; simp only [g, dif_neg hp] at hx; exact hx rfl)]
      rw [Finset.sum_subtype (p := fun x : Fin n × Fin n => 0 < realMatrix C x.1 x.2) _
        (fun x => by simp)]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [g, dif_pos e.2]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hr
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [g]
      by_cases hc : 0 < C i c
      · have hc' : 0 < realMatrix C i c := by simpa [realMatrix] using hc
        by_cases hU : c ∈ U
        · simp [hU, hc']
        · simp [hU, hc, hc', hr, mkE]
      · have hc' : ¬ 0 < realMatrix C i c := by simpa [realMatrix] using hc
        simp [hc, hc']
    · symm
      refine Finset.sum_eq_zero fun c _ => ?_
      simp only [g]
      split_ifs with h1 h2
      · exact absurd h2.1 hr
      · rfl
      · rfl
  rw [hR]
  have hR2 : (∑ e : Support (realMatrix C), if r ≤ e.val.1.val ∧ e.val.2 ∉ U then
        ∑ S' ∈ goodSet C j (e.val.1.val + 1) (insert e.val.2 U), F (insert e S') else 0) =
      ∑ x ∈ (Finset.univ.filter (fun e : Support (realMatrix C) =>
          r ≤ e.val.1.val ∧ e.val.2 ∉ U)).sigma
          (fun e => goodSet C j (e.val.1.val + 1) (insert e.val.2 U)),
        F (insert x.1 x.2) := by
    rw [Finset.sum_sigma, Finset.sum_filter]
  rw [hR2]
  symm
  refine Finset.sum_bij (fun x _ => insert x.1 x.2) ?_ ?_ ?_ ?_
  · -- maps into good sets
    rintro ⟨e, S'⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨⟨hr, hU⟩, hS'⟩ := hx
    rw [mem_goodSet] at hS' ⊢
    obtain ⟨hc, hb, hp⟩ := hS'
    have heS : e ∉ S' := by
      intro hm; have := (hb e hm).1; omega
    refine ⟨by rw [Finset.card_insert_of_notMem heS, hc], ?_, ?_⟩
    · intro f hf
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hf
      · exact ⟨hr, hU⟩
      · have := hb f hf
        exact ⟨by omega, fun h => this.2 (Finset.mem_insert_of_mem h)⟩
    · intro f hf g hg hfg
      rw [Finset.mem_insert] at hf hg
      have key : ∀ f ∈ S', e.val.1 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2 := by
        intro f hf
        have := hb f hf
        refine ⟨fun h => ?_, fun h => this.2 (by rw [← h]; exact Finset.mem_insert_self _ _)⟩
        rw [← h] at this; omega
      rcases hf with rfl | hf <;> rcases hg with rfl | hg
      · exact absurd rfl hfg
      · exact key g hg
      · exact ⟨(key f hf).1.symm, (key f hf).2.symm⟩
      · exact hp f hf g hg hfg
  · -- injective
    rintro ⟨e, S'⟩ hx ⟨e2, S2⟩ hx2 heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, mem_goodSet]
      at hx hx2
    simp only at heq
    have hb := hx.2.2.1
    have hb2 := hx2.2.2.1
    have hee : e = e2 := by
      by_contra hne
      have h1 : e2 ∈ S' := by
        have : e2 ∈ insert e S' := by rw [heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h.symm hne
        · exact h
      have h2 : e ∈ S2 := by
        have : e ∈ insert e2 S2 := by rw [← heq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hne
        · exact h
      have := (hb e2 h1).1
      have := (hb2 e h2).1
      omega
    subst hee
    have h1 : e ∉ S' := fun hm => by have := (hb e hm).1; omega
    have h2 : e ∉ S2 := fun hm => by have := (hb2 e hm).1; omega
    have : S' = S2 := by
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, heq]
    rw [this]
  · -- surjective
    intro S hS
    rw [mem_goodSet] at hS
    obtain ⟨hc, hb, hp⟩ := hS
    have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image S (fun f => f.val.1.val) hne
    refine ⟨⟨e, S.erase e⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, mem_goodSet]
      refine ⟨hb e he, ?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem he, hc]; rfl
      · intro f hf
        obtain ⟨hfe, hfS⟩ := Finset.mem_erase.mp hf
        have hp' := hp f hfS e he hfe
        have hm := hmin f hfS
        refine ⟨?_, ?_⟩
        · have : f.val.1.val ≠ e.val.1.val := fun h => hp'.1 (Fin.ext h)
          omega
        · rw [Finset.mem_insert, not_or]
          exact ⟨hp'.2, (hb f hfS).2⟩
      · intro f hf g hg hfg
        exact hp f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg) hfg
    · exact Finset.insert_erase he
  · intro x hx; rfl

/-- Total weight of good edge sets. -/
theorem enumSum_eq (w : Fin n → Fin n → ℚ) (j : ℕ) :
    ∀ (r : ℕ) (U : Finset (Fin n)), enumSum C w j r U =
      ∑ S ∈ goodSet C j r U, ∏ e ∈ S, w e.val.1 e.val.2 := by
  induction j with
  | zero => intro r U; simp [enumSum, goodSet_zero]
  | succ j ih =>
    intro r U
    rw [sum_goodSet_succ, enumSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hr
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : c ∉ U ∧ 0 < C i c
      · rw [if_pos h, dif_pos h, ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S' hS' => ?_
        rw [mem_goodSet] at hS'
        rw [Finset.prod_insert (notMem_of_good C h.2 hS')]
        rfl
      · rw [if_neg h, dif_neg h]
    · rfl

open Classical in
/-- Total weight of good edge sets covering `z`. -/
theorem enumCov_eq (w : Fin n → Fin n → ℚ) (z : Vertex n) (j : ℕ) :
    ∀ (r : ℕ) (U : Finset (Fin n)), enumCov C w z j r U =
      ∑ S ∈ goodSet C j r U,
        if ∃ e ∈ S, z ∈ (supportGraph (realMatrix C)).ends e then
          ∏ e ∈ S, w e.val.1 e.val.2 else 0 := by
  induction j with
  | zero => intro r U; simp [enumCov, goodSet_zero]
  | succ j ih =>
    intro r U
    rw [sum_goodSet_succ, enumCov]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hr
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : c ∉ U ∧ 0 < C i c
      · rw [if_pos h, dif_pos h, ih, enumSum_eq, mul_add]
        rw [show (if z = Sum.inl i ∨ z = Sum.inr c then
            ∑ S ∈ goodSet C j (i.val + 1) (insert c U), ∏ e ∈ S, w e.val.1 e.val.2 else 0) =
            ∑ S ∈ goodSet C j (i.val + 1) (insert c U),
              (if z = Sum.inl i ∨ z = Sum.inr c then ∏ e ∈ S, w e.val.1 e.val.2 else 0) by
          split_ifs <;> simp]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S' hS' => ?_
        rw [mem_goodSet] at hS'
        have hnm := notMem_of_good C h.2 hS'
        rw [Finset.prod_insert hnm]
        have hends : ∀ f : Support (realMatrix C),
            (supportGraph (realMatrix C)).ends f = s(Sum.inl f.val.1, Sum.inr f.val.2) :=
          fun _ => rfl
        have hz : z ∈ (supportGraph (realMatrix C)).ends (mkE C i c h.2) ↔
            (z = Sum.inl i ∨ z = Sum.inr c) := by
          rw [hends]; simp [mkE]
        by_cases hzc : z = Sum.inl i ∨ z = Sum.inr c
        · -- `z` is covered by the new edge, hence not by `S'`
          have hnot : ¬ ∃ e ∈ S', z ∈ (supportGraph (realMatrix C)).ends e := by
            rintro ⟨f, hf, hzf⟩
            rw [hends, Sym2.mem_iff] at hzf
            have hb := hS'.2.1 f hf
            rcases hzc with rfl | rfl <;> rcases hzf with h1 | h1
            · have := congrArg (fun v => match v with | Sum.inl a => a.val | Sum.inr _ => 0) h1
              simp at this; omega
            · cases h1
            · cases h1
            · have : f.val.2 = c := by cases h1; rfl
              exact hb.2 (by rw [this]; exact Finset.mem_insert_self _ _)
          have hcov : ∃ e ∈ insert (mkE C i c h.2) S', z ∈ (supportGraph (realMatrix C)).ends e :=
            ⟨_, Finset.mem_insert_self _ _, hz.mpr hzc⟩
          rw [if_pos hcov, if_pos hzc, if_neg hnot, mul_zero, add_zero]; rfl
        · have hiff : (∃ e ∈ insert (mkE C i c h.2) S', z ∈ (supportGraph (realMatrix C)).ends e)
              ↔ ∃ e ∈ S', z ∈ (supportGraph (realMatrix C)).ends e := by
            constructor
            · rintro ⟨f, hf, hzf⟩
              rcases Finset.mem_insert.mp hf with rfl | hf
              · exact absurd (hz.mp hzf) hzc
              · exact ⟨f, hf, hzf⟩
            · rintro ⟨f, hf, hzf⟩; exact ⟨f, Finset.mem_insert_of_mem hf, hzf⟩
          rw [if_neg hzc, mul_zero, zero_add]
          by_cases hc2 : ∃ e ∈ S', z ∈ (supportGraph (realMatrix C)).ends e
          · rw [if_pos (hiff.mpr hc2), if_pos hc2]; rfl
          · rw [if_neg (fun h => hc2 (hiff.mp h)), if_neg hc2, mul_zero]
      · rw [if_neg h, dif_neg h]
    · rfl

end DetPermanentApprox.AlgEval

end

-- ===== Sol_ALGEVAL_matrix =====
section

/-! The surrogate of a rational matrix, evaluated by enumeration and numeric recurrences. -/

namespace DetPermanentApprox.AlgEval

open DetPermanentApprox.Main DetPermanentApprox.Alg MvPolynomial
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ)

theorem sum_support (g : Fin n → Fin n → ℚ) :
    ∑ e : Support (realMatrix C), g e.val.1 e.val.2 =
      ∑ i : Fin n, ∑ c : Fin n, if 0 < C i c then g i c else 0 := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun i c => if 0 < C i c then g i c else 0)]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun x : Fin n × Fin n => 0 < realMatrix C x.1 x.2)
    _ (fun x => by simp [realMatrix])]

theorem noEdgesQ_eq : noEdgesQ C = decide (Fintype.card (Support (realMatrix C)) = 0) := by
  have h : Fintype.card (Support (realMatrix C)) = 0 ↔ ∀ i c : Fin n, C i c ≤ 0 := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    · intro h i c
      by_contra hc
      exact h.false (mkE C i c (lt_of_not_ge hc))
    · intro h
      refine ⟨fun e => ?_⟩
      have := e.property
      simp only [realMatrix, Rat.cast_pos] at this
      exact absurd (h _ _) (not_le.mpr this)
  unfold noEdgesQ
  rw [Bool.eq_iff_iff, decide_eq_true_iff, h]
  simp [List.all_eq_true]

theorem isMatching_support_iff (S : Finset (Support (realMatrix C))) :
    EdmondsMatching65.Polyhedron.IsMatching (supportGraph (realMatrix C)) S ↔
      ∀ e ∈ S, ∀ f ∈ S, e ≠ f → e.val.1 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2 := by
  unfold EdmondsMatching65.Polyhedron.IsMatching
  have hends : ∀ f : Support (realMatrix C),
      (supportGraph (realMatrix C)).ends f = s(Sum.inl f.val.1, Sum.inr f.val.2) := fun _ => rfl
  constructor
  · intro h e he f hf hef
    have h1 := h e he f hf hef (Sum.inl e.val.1) (by rw [hends]; simp)
    have h2 := h e he f hf hef (Sum.inr e.val.2) (by rw [hends]; simp)
    rw [hends] at h1 h2
    simp at h1 h2
    exact ⟨h1, h2⟩
  · intro h e he f hf hef v hv hv'
    rw [hends, Sym2.mem_iff] at hv hv'
    have := h e he f hf hef
    rcases hv with rfl | rfl <;> rcases hv' with h1 | h1
    · exact this.1 (Sum.inl_injective h1)
    · cases h1
    · cases h1
    · exact this.2 (Sum.inr_injective h1)

theorem good_zero_iff (j : ℕ) (S : Finset (Support (realMatrix C))) :
    Good C j 0 ∅ S ↔
      EdmondsMatching65.Polyhedron.IsMatching (supportGraph (realMatrix C)) S ∧ S.card = j := by
  rw [isMatching_support_iff]
  unfold Good
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h3, h1⟩
  · rintro ⟨h3, h1⟩; exact ⟨h1, fun e _ => ⟨Nat.zero_le _, by simp⟩, h3⟩

/-- **Enumeration of matchings (total weight).** For any edge weights `w`, the value of
`M_j` (the `j`-th matching polynomial of the support graph) is computed by `enumSum`. -/
theorem evalQ_matchingPolynomial_eq_enumSum (w : Fin n → Fin n → ℚ) (j : ℕ) :
    evalQ (matchingPolynomial (supportGraph (realMatrix C)) j) (fun e => w e.val.1 e.val.2) =
      enumSum C w j 0 ∅ := by
  classical
  rw [evalQ_matchingPolynomial, enumSum_eq]
  rw [← Finset.sum_subtype (Finset.univ.filter
      (EdmondsMatching65.Polyhedron.IsMatching (supportGraph (realMatrix C))))
      (fun x => by simp) (fun S => if S.card = j then ∏ e ∈ S, w e.val.1 e.val.2 else 0)]
  unfold goodSet
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [good_zero_iff]
  by_cases h1 : EdmondsMatching65.Polyhedron.IsMatching (supportGraph (realMatrix C)) S <;>
    by_cases h2 : S.card = j <;> simp [h1, h2]

open Classical in
/-- **Enumeration of matchings covering a vertex.** -/
theorem evalQ_vD_matchingPolynomial_eq_enumCov (w : Fin n → Fin n → ℚ) (z : Vertex n) (j : ℕ) :
    evalQ (vertexDerivative (supportGraph (realMatrix C)) z
        (matchingPolynomial (supportGraph (realMatrix C)) j)) (fun e => w e.val.1 e.val.2) =
      enumCov C w z j 0 ∅ := by
  rw [evalQ_vD_matchingPolynomial, enumCov_eq]
  rw [← Finset.sum_subtype (Finset.univ.filter
      (EdmondsMatching65.Polyhedron.IsMatching (supportGraph (realMatrix C))))
      (fun x => by simp) (fun S => if S.card = j ∧ ∃ e ∈ S, Incident (supportGraph (realMatrix C)) z e
        then ∏ e ∈ S, w e.val.1 e.val.2 else 0)]
  unfold goodSet
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [good_zero_iff]
  unfold Incident
  by_cases h1 : EdmondsMatching65.Polyhedron.IsMatching (supportGraph (realMatrix C)) S <;>
    by_cases h2 : S.card = j <;> simp [h1, h2]

theorem sum_fieldWeights (w : Fin n → Fin n → ℚ) :
    ∑ e : Support (realMatrix C), w e.val.1 e.val.2 = totalW C w := sum_support C w

open Classical in
theorem degree_fieldWeights (w : Fin n → Fin n → ℚ) (z : Vertex n) :
    (∑ e : Support (realMatrix C),
      if Incident (supportGraph (realMatrix C)) z e then w e.val.1 e.val.2 else 0) =
      degW C w z := by
  rw [show (∑ e : Support (realMatrix C),
      if Incident (supportGraph (realMatrix C)) z e then w e.val.1 e.val.2 else 0) =
      ∑ e : Support (realMatrix C), (fun i c => if z = Sum.inl i ∨ z = Sum.inr c then w i c else 0)
        e.val.1 e.val.2 from Finset.sum_congr rfl fun e _ => by
          have hI : Incident (supportGraph (realMatrix C)) z e ↔
              (z = Sum.inl e.val.1 ∨ z = Sum.inr e.val.2) := by
            unfold Incident
            rw [show (supportGraph (realMatrix C)).ends e = s(Sum.inl e.val.1, Sum.inr e.val.2)
              from rfl, Sym2.mem_iff]
          by_cases h : z = Sum.inl e.val.1 ∨ z = Sum.inr e.val.2
          · rw [if_pos (hI.mpr h)]; exact (if_pos h).symm
          · rw [if_neg (fun h' => h (hI.mp h'))]; exact (if_neg h).symm]
  rw [sum_support C (fun i c => if z = Sum.inl i ∨ z = Sum.inr c then w i c else 0)]
  · unfold degW
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h1 : 0 < C i c <;> by_cases h2 : z = Sum.inl i ∨ z = Sum.inr c <;> simp [h1, h2]

/-- **Numeric value of the matrix surrogate** at arbitrary edge weights. -/
theorem evalQ_matrixSurrogate_eq (s : ℕ) (w : Fin n → Fin n → ℚ) :
    evalQ (matrixSurrogate C s) (fun e => w e.val.1 e.val.2) = surrogateValue C s w := by
  unfold matrixSurrogate surrogateValue
  rw [evalQ_surrogate, noEdgesQ_eq, sum_fieldWeights]
  unfold matrixDegree
  congr 1
  funext j; exact evalQ_matchingPolynomial_eq_enumSum C w j

/-- **Numeric value of the vertex derivative of the matrix surrogate** at arbitrary edge weights. -/
theorem evalQ_vD_matrixSurrogate_eq (s : ℕ) (w : Fin n → Fin n → ℚ) (z : Vertex n) :
    evalQ (vertexDerivative (supportGraph (realMatrix C)) z (matrixSurrogate C s))
      (fun e => w e.val.1 e.val.2) = surrogateDerivValue C s w z := by
  classical
  unfold matrixSurrogate surrogateDerivValue
  rw [evalQ_vD_surrogate, noEdgesQ_eq, degree_fieldWeights]
  unfold matrixDegree
  congr 1
  · funext j; exact evalQ_matchingPolynomial_eq_enumSum C w j
  · funext j; exact evalQ_vD_matchingPolynomial_eq_enumCov C w z j

theorem fieldWeightsQ_eq (x : Vertex n → ℚ) :
    fieldWeightsQ C x = fun e => edgeW C x e.val.1 e.val.2 := rfl

/-- Specialization to the phase-B weights `C_ic x_i x_c`. -/
theorem evalQ_matrixSurrogate_fieldWeightsQ (s : ℕ) (x : Vertex n → ℚ) :
    evalQ (matrixSurrogate C s) (fieldWeightsQ C x) = surrogateValue C s (edgeW C x) :=
  evalQ_matrixSurrogate_eq C s (edgeW C x)

theorem evalQ_vD_matrixSurrogate_fieldWeightsQ (s : ℕ) (x : Vertex n → ℚ) (z : Vertex n) :
    evalQ (vertexDerivative (supportGraph (realMatrix C)) z (matrixSurrogate C s))
      (fieldWeightsQ C x) = surrogateDerivValue C s (edgeW C x) z :=
  evalQ_vD_matrixSurrogate_eq C s (edgeW C x) z

end DetPermanentApprox.AlgEval

end

-- ===== Sol_CVX_m =====
section

namespace DetPermanentApprox.Main.CVX

lemma beta_real (K : ℚ) (hK : 1 ≤ K) (j : ℕ) :
    (beta K j : ℝ) = 400 * (K : ℝ) * (8 * K + 1) * (8 * (K : ℝ) / (8 * K + 1)) ^ (j + 1) := by
  have hK' : (0 : ℝ) < 8 * K + 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  unfold beta qratio
  push_cast
  field_simp
  ring

lemma beta_nonneg (K : ℚ) (hK : 1 ≤ K) (j : ℕ) : 0 ≤ (beta K j : ℝ) := by
  rw [beta_real K hK]
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  positivity

lemma q_le_exp (K : ℝ) (hK : 1 ≤ K) (j : ℕ) :
    (8 * K / (8 * K + 1)) ^ j ≤ Real.exp (-(j : ℝ) / (8 * K + 1)) := by
  have h8 : (0 : ℝ) < 8 * K + 1 := by linarith
  have hq : 8 * K / (8 * K + 1) = 1 + (-(1 / (8 * K + 1))) := by field_simp; ring
  have h1 : 8 * K / (8 * K + 1) ≤ Real.exp (-(1 / (8 * K + 1))) := by
    rw [hq, add_comm]; exact Real.add_one_le_exp _
  have h0 : 0 ≤ 8 * K / (8 * K + 1) := by positivity
  calc (8 * K / (8 * K + 1)) ^ j ≤ (Real.exp (-(1 / (8 * K + 1)))) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = Real.exp (-(j : ℝ) / (8 * K + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- The explicit good index. -/
lemma exists_good (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ j : ℕ, 2 * (beta K j : ℝ) * K ≤ η ∧ (j : ℝ) ≤ 146 * K * Real.log (2 * K / η) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set k : ℝ := (K : ℝ) with hkdef
  set L := Real.log (2 * k / η) with hL
  have h2K : 2 ≤ 2 * k / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have hlog2 : Real.log 2 > 1 / 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLpos : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2K
  refine ⟨⌈16 * (8 * k + 1) * L⌉₊, ?_, ?_⟩
  · set j := ⌈16 * (8 * k + 1) * L⌉₊
    have hj : 16 * (8 * k + 1) * L ≤ (j : ℝ) := Nat.le_ceil _
    rw [beta_real K hK]
    have h8 : (0 : ℝ) < 8 * k + 1 := by linarith
    have hq := q_le_exp k hK1 (j + 1)
    have hexp : Real.exp (-((j + 1 : ℕ) : ℝ) / (8 * k + 1)) ≤ Real.exp (-(16 * L)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ h8]; push_cast; nlinarith
    have hx : Real.exp (-(16 * L)) = (η / (2 * k)) ^ 16 := by
      rw [show -(16 * L) = (16 : ℕ) * (-L) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
        hL, Real.exp_log (by positivity)]
      congr 1; field_simp
    set x := η / (2 * k) with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by rw [hxdef, div_le_iff₀ (by positivity)]; nlinarith
    have hkx : k * x = η / 2 := by rw [hxdef]; field_simp
    have hbig : 2 * (400 * k * (8 * k + 1) * (8 * k / (8 * k + 1)) ^ (j + 1)) * k ≤
        800 * k ^ 2 * (8 * k + 1) * x ^ 16 := by
      have : (8 * k / (8 * k + 1)) ^ (j + 1) ≤ x ^ 16 := hq.trans (hexp.trans hx.le)
      have hc : 0 ≤ 800 * k ^ 2 * (8 * k + 1) := by positivity
      nlinarith
    refine hbig.trans ?_
    -- 800 k^2 (8k+1) x^16 ≤ 7200 k^3 x^16 = 7200 (kx)^3 x^13 ≤ 900 η^3 / 2^13 ≤ η
    have hk3 : 800 * k ^ 2 * (8 * k + 1) ≤ 7200 * k ^ 3 := by nlinarith
    have hx13 : x ^ 13 ≤ (1 / 2) ^ 13 := pow_le_pow_left₀ hx0.le hx1 13
    calc 800 * k ^ 2 * (8 * k + 1) * x ^ 16 ≤ 7200 * k ^ 3 * x ^ 16 := by
          have : 0 ≤ x ^ 16 := by positivity
          nlinarith
      _ = 7200 * (k * x) ^ 3 * x ^ 13 := by ring
      _ ≤ 7200 * (η / 2) ^ 3 * (1 / 2) ^ 13 := by
          rw [hkx]; gcongr
      _ ≤ η := by
          have : η ^ 3 ≤ η := by
            have : η ^ 2 ≤ 1 := by nlinarith
            nlinarith
          nlinarith
  · have hj : (⌈16 * (8 * k + 1) * L⌉₊ : ℝ) ≤ 16 * (8 * k + 1) * L + 1 :=
      (Nat.ceil_lt_add_one (by nlinarith)).le
    refine hj.trans ?_
    nlinarith

lemma trunc_spec (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    2 * (beta K (truncationDegree K η) : ℝ) * K ≤ η ∧
    (truncationDegree K η : ℝ) ≤ 146 * K * Real.log (2 * K / η) ∧
    1 ≤ truncationDegree K η := by
  obtain ⟨j, hj, hjb⟩ := exists_good K hK η hη hη1
  have hne : ({j : ℕ | 2 * (beta K j : ℝ) * (K : ℝ) ≤ η} : Set ℕ).Nonempty := ⟨j, hj⟩
  have hmem := Nat.sInf_mem hne
  have hle : truncationDegree K η ≤ j := Nat.sInf_le hj
  refine ⟨hmem, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hle).trans hjb
  · by_contra h0
    push Not at h0
    have h0' : truncationDegree K η = 0 := by omega
    have := hmem
    simp only [Set.mem_ofPred_eq] at this
    unfold truncationDegree at h0'
    rw [h0'] at this
    rw [beta_real K hK] at this
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h8 : (0 : ℝ) < 8 * K + 1 := by linarith
    have : 400 * (K : ℝ) * (8 * K + 1) * (8 * K / (8 * K + 1)) ^ (0 + 1) = 3200 * K ^ 2 := by
      rw [zero_add, pow_one, show 400 * (K : ℝ) * (8 * K + 1) * (8 * K / (8 * K + 1)) =
        400 * K * ((8 * K + 1) * (8 * K / (8 * K + 1))) by ring, mul_div_cancel₀ _ h8.ne']
      ring
    nlinarith

end DetPermanentApprox.Main.CVX

end

-- ===== Sol_TOP_mdeg =====
section

namespace DetPermanentApprox.Alg.TOP

open DetPermanentApprox.Main

theorem degreeCutoff_eq (s : ℕ) : degreeCutoff s = 1024 * 4 ^ s * ((s : ℚ) + 1) ^ 2 := by
  simp only [degreeCutoff, delta, eta, alpha]
  have : (4 : ℚ) ^ s = (2 ^ s) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]; field_simp; ring

theorem one_le_degreeCutoff (s : ℕ) : 1 ≤ degreeCutoff s := by
  rw [degreeCutoff_eq]
  have h1 : (1 : ℚ) ≤ 4 ^ s := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℚ) ≤ ((s : ℚ) + 1) ^ 2 := one_le_pow₀ (by simp)
  nlinarith

theorem eta_pos (s : ℕ) : (0 : ℝ) < (eta s : ℝ) := by simp [eta, alpha]

theorem eta_le_one (s : ℕ) : (eta s : ℝ) ≤ 1 := by
  simp only [eta, alpha]; push_cast
  have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  rw [div_div, div_le_one (by positivity)]; linarith

/-- `m = matrixDegree s ≤ 3·10⁶ · 4^s · (s+1)³`. -/
theorem matrixDegree_le (s : ℕ) :
    (matrixDegree s : ℝ) ≤ 3000000 * 4 ^ s * ((s : ℝ) + 1) ^ 3 := by
  obtain ⟨-, h, -⟩ := DetPermanentApprox.Main.CVX.trunc_spec (degreeCutoff s) (one_le_degreeCutoff s) _ (eta_pos s) (eta_le_one s)
  set K : ℝ := ((degreeCutoff s : ℚ) : ℝ) with hK
  have hKe : K = 1024 * 4 ^ s * ((s : ℝ) + 1) ^ 2 := by
    rw [hK, degreeCutoff_eq]; push_cast; ring
  have hη : ((eta s : ℚ) : ℝ) = 1 / (16 * 2 ^ s) := by
    simp only [eta, alpha]; push_cast; field_simp
  have hs1 : (s : ℝ) + 1 ≤ 2 ^ s := by
    have := Nat.lt_two_pow_self (n := s)
    have : ((s + 1 : ℕ) : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have harg : 2 * K / ((eta s : ℚ) : ℝ) ≤ (2 : ℝ) ^ (15 + 5 * s) := by
    rw [hη, hKe]
    have h4 : (4 : ℝ) ^ s = 2 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
    have hp : (2 : ℝ) ^ (15 + 5 * s) = 32768 * (2 ^ s) ^ 5 := by
      rw [pow_add, pow_mul']; norm_num
    rw [hp, h4]
    have h0 : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 2 ^ s := by positivity
    rw [div_le_iff₀ (by positivity)]
    field_simp
    have := mul_le_mul hs1 hs1 h0 h2.le
    have h3 : ((s : ℝ) + 1) ^ 2 ≤ (2 ^ s) ^ 2 := by nlinarith
    nlinarith [pow_pos h2 3, pow_pos h2 4]
  have hlog : Real.log (2 * K / ((eta s : ℚ) : ℝ)) ≤ 15 * ((s : ℝ) + 1) := by
    have hpos : 0 < 2 * K / ((eta s : ℚ) : ℝ) := by
      have := eta_pos s
      rw [hKe]; positivity
    calc Real.log (2 * K / ((eta s : ℚ) : ℝ)) ≤ Real.log ((2 : ℝ) ^ (15 + 5 * s)) :=
          Real.log_le_log hpos harg
      _ = (15 + 5 * s) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ 15 * ((s : ℝ) + 1) := by
          have := Real.log_two_lt_d9
          have h0 : (0 : ℝ) ≤ s := by positivity
          nlinarith
  have hK0 : 0 ≤ K := by rw [hKe]; positivity
  calc (matrixDegree s : ℝ) ≤ 146 * K * Real.log (2 * K / ((eta s : ℚ) : ℝ)) := h
    _ ≤ 146 * K * (15 * ((s : ℝ) + 1)) := by gcongr
    _ = 2242560 * 4 ^ s * ((s : ℝ) + 1) ^ 3 := by rw [hKe]; ring
    _ ≤ 3000000 * 4 ^ s * ((s : ℝ) + 1) ^ 3 := by gcongr; norm_num

end DetPermanentApprox.Alg.TOP

end


