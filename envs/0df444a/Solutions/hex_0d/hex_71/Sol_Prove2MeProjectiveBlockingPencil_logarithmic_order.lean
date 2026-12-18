-- Prove2me | solution 1 for Prove2MeProjectiveBlockingPencil.logarithmic_order
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:38:52.120621+00:00
-- url     : https://prove2.me/submissions/7e12247d-24ba-4788-a90d-44992556496c

import Definitions.hex_d6.hex_03.Def_Prove2MeProjectiveBlockingPencil

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/AsgarliGhiocaYipLines.lean, lean/Conjectures/AsgarliGhiocaYipSeed.lean, lean/Conjectures/AsgarliGhiocaYipRootLabels.lean, lean/Conjectures/AsgarliGhiocaYipOrderedRoots.lean, lean/Conjectures/AsgarliGhiocaYipBlockingPencil.lean, lean/Conjectures/AsgarliGhiocaYipPlaneFactor.lean, lean/Conjectures/AsgarliGhiocaYipIntersectionFamily.lean, lean/Conjectures/AsgarliGhiocaYipPlaneBudget.lean, lean/Conjectures/AsgarliGhiocaYipSeparator.lean, lean/Conjectures/AsgarliGhiocaYipResolventFiber.lean, lean/Conjectures/AsgarliGhiocaYipSymmetricBlocks.lean, lean/Conjectures/AsgarliGhiocaYipWeighted.lean, lean/Conjectures/AsgarliGhiocaYipUniversalResolvent.lean, lean/Conjectures/AsgarliGhiocaYipTwistFibers.lean, lean/Conjectures/AsgarliGhiocaYipExceptionalFibers.lean, lean/Conjectures/AsgarliGhiocaYipTwistComponents.lean, lean/Conjectures/AsgarliGhiocaYipTwistCount.lean, lean/Conjectures/AsgarliGhiocaYipTwistMass.lean, lean/Conjectures/AGYStepanov.BivariateWeightedDegree.lean, lean/Conjectures/AGYStepanov.CurveDerivation.lean, lean/Conjectures/AGYStepanov.PowerSeriesBranch.lean, lean/Conjectures/AGYStepanov.ResultantWeightedDegree.lean, lean/Conjectures/AGYStepanov.PlaneCurveIntersection.lean, lean/Conjectures/AGYStepanov.OrderOfDerivative.lean, lean/Conjectures/AGYStepanov.FrobeniusIndependence.lean, lean/Conjectures/AGYStepanov.StepanovUpperBound.lean, lean/Conjectures/AGYStepanov.PlaneCurvePointUpperBound.lean, lean/Conjectures/AsgarliGhiocaYipPlaneDegree.lean, lean/Conjectures/AsgarliGhiocaYipTwistUpper.lean, lean/Conjectures/AsgarliGhiocaYipTwistedModel.lean, lean/Conjectures/AsgarliGhiocaYipComplete.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.AsgarliGhiocaYipLines.lean

/-! # From root-free parameters to distinct missing projective lines -/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] {ι : Type*}

/-- Value of the homogenized graph polynomial of degree `d` in its two coordinates. -/
noncomputable def homogeneousValue (g : K[X]) (d : ℕ) (x z : K) : K :=
  MvPolynomial.eval ![x, z] (g.homogenize d)

private theorem at_infinity (g : K[X]) (d : ℕ) (x : K) :
    homogeneousValue g d x 0 = g.coeff d * x ^ d := by
  simp only [homogeneousValue, homogenize, MvPolynomial.eval_sum]
  rw [sum_eq_single (d, 0)]
  · simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · rintro ⟨i,j⟩ hij hne
    have he := mem_antidiagonal.mp hij
    have hj : j ≠ 0 := by intro hz; apply hne; subst j; simpa using he
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, hj]
  · simp

/-- Nonzero parameters at which all the normalized graph–line polynomials have no
rational zero. Multiplication by the common leading coefficient does not affect roots. -/
noncomputable def goodScales [Fintype K] (g : ι → K[X]) (d : ℕ) (u a : K) : Finset K :=
  univ.filter fun t ↦ t ≠ 0 ∧ ∀ i y, homogeneousValue (g i) d y t + u * y - a ≠ 0

theorem mem_goodScales [Fintype K] {g : ι → K[X]} {d : ℕ} {u a t : K} :
    t ∈ goodScales g d u a ↔ t ≠ 0 ∧ ∀ i y, homogeneousValue (g i) d y t + u * y - a ≠ 0 := by
  simp only [goodScales, mem_filter, mem_univ, true_and]

/-- Each pair `(m,b)` represents the distinct rational line `Y = mX + bZ`. -/
noncomputable def missingLines [Fintype K] (g : ι → K[X]) (d : ℕ) : Finset (K × K) :=
  univ.filter fun l ↦ ∀ i (x y z : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → y = l.1 * x + l.2 * z →
    y * z ^ (d - 1) ≠ homogeneousValue (g i) d x z

theorem mem_missingLines [Fintype K] {g : ι → K[X]} {d : ℕ} {l : K × K} :
    l ∈ missingLines g d ↔ ∀ i (x y z : K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → y = l.1 * x + l.2 * z →
      y * z ^ (d - 1) ≠ homogeneousValue (g i) d x z := by
  simp only [missingLines, mem_filter, mem_univ, true_and]

theorem mem_missingLines_iff [Fintype K] {g : ι → K[X]} {d : ℕ} (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d) (m b : K) :
    (m,b) ∈ missingLines g d ↔ ∀ i x, (g i).eval x ≠ m * x + b := by
  constructor
  · intro h i x he
    apply (mem_filter.mp h).2 i x (m*x+b) 1 (by simp) (by simp)
    simpa [homogeneousValue, eval_homogenize (hg i).le] using he.symm
  intro h
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro i x y z hn hline hgraph
  change y = m * x + b * z at hline
  have hg0 : g i ≠ 0 := fun h ↦ by have := hg i; simp [h] at this; omega
  by_cases hz : z = 0
  · subst z
    rw [at_infinity, show (g i).coeff d = (g i).leadingCoeff by rw [← hg i, coeff_natDegree]] at hgraph
    simp only [zero_pow (by omega : d - 1 ≠ 0), mul_zero] at hgraph
    have hx : x = 0 := by
      rcases mul_eq_zero.mp hgraph.symm with h | h
      · exact (leadingCoeff_ne_zero.mpr hg0 h).elim
      · exact eq_zero_of_pow_eq_zero h
    have hy : y = 0 := by simpa only [hx, mul_zero, add_zero] using hline
    simp only [hx, hy, ne_self_iff_false, or_self] at hn
  · have hzd : z ^ d = z ^ (d - 1) * z := by rw [← pow_succ, show d - 1 + 1 = d by omega]
    have evalh (X Z : K) (hZ : Z ≠ 0) : homogeneousValue (g i) d X Z =
        (g i).eval (X / Z) * Z ^ d := eval_homogenize (hg i).le _ hZ
    rw [evalh _ _ hz, hzd] at hgraph
    have hy : y = (g i).eval (x / z) * z := by
      apply mul_right_cancel₀ (pow_ne_zero (d - 1) hz); linear_combination hgraph
    apply h i (x / z)
    rw [← (div_eq_iff hz).mpr hy, hline]
    field_simp

private def line (d : ℕ) (u : K) (at' : K × K) : K × K :=
  (-u / at'.2 ^ (d - 1), at'.1 / at'.2 ^ d)

private theorem line_misses [Fintype K] {g : ι → K[X]} {d : ℕ} (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d) {a t u : K} (ht : t ∈ goodScales g d u a) :
    line d u (a,t) ∈ missingLines g d := by
  obtain ⟨ht0, hfree⟩ := (mem_filter.mp ht).2
  apply (mem_missingLines_iff hd hg _ _).mpr
  intro i x hx
  apply hfree i (t*x)
  have htd : t ^ d = t ^ (d - 1) * t := by rw [← pow_succ, show d - 1 + 1 = d by omega]
  simp only [homogeneousValue, eval_homogenize (hg i).le _ (by simpa : ![t*x,t] 1 ≠ 0),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_div_cancel_left₀ _ ht0,
    hx, htd]
  field_simp; ring

private theorem fiber_le {d : ℕ} (hd : 2 ≤ d) {u : K} (hu : u ≠ 0) (P : Finset (K × K))
    (hP : ∀ p ∈ P, p.2 ≠ 0) (l : K × K) :
    (P.filter fun p ↦ line d u p = l).card ≤ d - 1 := by
  classical
  let R := nthRootsFinset (d - 1) (-u / l.1)
  have fiber (p : K × K) (hp : p ∈ P.filter fun w ↦ line d u w = l) :
      p.2 ∈ R ∧ p.1 = l.2 * p.2 ^ d := by
    obtain ⟨hmem, he⟩ := mem_filter.mp hp
    have ht := hP p hmem
    have hm : -u / p.2 ^ (d - 1) = l.1 := congrArg Prod.fst he
    have hb : p.1 / p.2 ^ d = l.2 := congrArg Prod.snd he
    have hl : l.1 ≠ 0 := hm ▸ div_ne_zero (neg_ne_zero.mpr hu) (pow_ne_zero _ ht)
    refine ⟨(mem_nthRootsFinset (by omega) _).mpr ((eq_div_iff hl).mpr ?_),
      (div_eq_iff (pow_ne_zero _ ht)).mp hb⟩
    simpa [mul_comm] using ((div_eq_iff (pow_ne_zero _ ht)).mp hm).symm
  calc
    _ ≤ R.card := by
      apply card_le_card_of_injOn Prod.snd (fun p hp ↦ (fiber p hp).1)
      intro p hp w hw he
      exact Prod.ext (by rw [(fiber p hp).2, (fiber w hw).2, he]) he
    _ ≤ _ := by rw [show R = _ from nthRootsFinset_def ..]; exact
                  (Multiset.toFinset_card_le _).trans (card_nthRoots ..)

/-- A lower bound for each seed's number of good scales gives the claimed line count.
All cardinalities use cleared denominators; `D` is the geometric degree bound. -/
theorem missing_lines_of_good_scales [Fintype K] (g : ι → K[X]) {d D : ℕ} (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d) {u : K} (hu : u ≠ 0) (A : Finset K)
    (ha : Fintype.card K ≤ 4 * d * A.card)
    (ht : ∀ a ∈ A, Fintype.card K ≤ 2 * D * (goodScales g d u a).card) :
    Fintype.card K ^ 2 ≤ 8 * d * (d - 1) * D * (missingLines g d).card := by
  classical
  let P := (A ×ˢ (univ : Finset K)).filter fun p ↦ p.2 ∈ goodScales g d u p.1
  have hP (p : K × K) (hp : p ∈ P) : p.1 ∈ A ∧ p.2 ∈ goodScales g d u p.1 := by
    simpa [P] using hp
  have hcount := card_le_mul_card_image_of_maps_to (s := P) (t := missingLines g d)
    (f := line d u) (fun p hp ↦ line_misses hd hg (hP p hp).2) (d - 1)
    (fun l _ ↦ fiber_le hd hu P (fun p hp ↦ (mem_filter.mp (hP p hp).2).2.1) l)
  have hsize : P.card = ∑ a ∈ A, (goodScales g d u a).card := by
    rw [card_eq_sum_card_fiberwise (s := P) (f := Prod.fst) (t := A) (fun p hp ↦ (hP p hp).1)]
    apply sum_congr rfl; intro a hA
    have eq : (P.filter fun p ↦ p.1 = a) = {a} ×ˢ goodScales g d u a := by
      ext ⟨x,t⟩; simp [P]; aesop
    simp [eq]
  have hsum := sum_le_sum ht
  simp only [sum_const, nsmul_eq_mul, ← mul_sum, ← hsize] at hsum
  calc
    _ ≤ (4 * d) * (A.card * Fintype.card K) := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_right _ ha
    _ ≤ 4 * d * (2 * D * P.card) := Nat.mul_le_mul_left _ hsum
    _ ≤ 4 * d * (2 * D * ((d - 1) * (missingLines g d).card)) := by gcongr
    _ = _ := by ring

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipSeed.lean

/-! # A common regular root-free specialization

Counting ordered collisions for `c X^d + u X` gives many omitted values for one
nonzero slope. Discarding the images of the geometric critical points gives separable
root-free specializations even when the characteristic divides `d`.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K]

/-- The common polynomial before subtracting its specialization value. -/
noncomputable def seed (c u : K) (d : ℕ) : K[X] := C c * X ^ d + C u * X

theorem seed_degree {c : K} (hc : c ≠ 0) (u : K) {d : ℕ} (hd : 2 ≤ d) :
    (seed c u d).natDegree = d := by
  rw [seed, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul hc, natDegree_X_pow]
  rw [natDegree_C_mul hc, natDegree_X_pow]
  have h := natDegree_mul_le (p := C u) (q := X)
  simp only [natDegree_C, natDegree_X, zero_add] at h
  omega

variable [Fintype K]

private theorem fiber_bound [DecidableEq K] (p : K[X]) (hp : 0 < p.natDegree) (a : K) :
    (univ.filter fun x : K ↦ p.eval x = a).card ≤ p.natDegree := by
  have hp' : 0 < p.degree := lt_of_lt_of_le (WithBot.coe_lt_coe.mpr hp)
    (le_of_eq (degree_eq_natDegree (fun h ↦ by simp [h] at hp)).symm)
  have he : (univ.filter fun x : K ↦ p.eval x = a) = (p - C a).roots.toFinset := by
    ext; simp [mem_roots_sub_C hp']
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (card_roots_sub_C' hp')

private noncomputable def collisions (f : K → K) : Finset (K × K) := by
  classical exact univ.offDiag.filter fun xy ↦ f xy.1 = f xy.2

omit [Field K] in
private theorem collisions_le [DecidableEq K] (f : K → K) (d : ℕ)
    (h : ∀ a, (univ.filter fun x ↦ f x = a).card ≤ d) :
    (collisions f).card ≤ d * (univ.image f)ᶜ.card := by
  classical
  let I := univ.image f
  let F (a : K) := univ.filter fun x ↦ f x = a
  have hpart : (collisions f).card = ∑ a ∈ I, (F a).offDiag.card := by
    rw [card_eq_sum_card_fiberwise (f := fun xy : K × K ↦ f xy.1)
      (t := I) (s := collisions f) (fun xy _ ↦ mem_image_of_mem _ (mem_univ xy.1))]
    apply sum_congr rfl; intro a _; congr 1; ext xy
    simp [collisions, F, mem_offDiag]; grind
  have hsum : ∑ a ∈ I, (F a).card = Fintype.card K :=
    (card_eq_sum_card_fiberwise (s := univ) (t := I) (f := f)
      (fun x hx ↦ mem_image_of_mem f hx)).symm
  have hpoint (a : K) (ha : a ∈ I) : (F a).offDiag.card + d ≤ d * (F a).card := by
    obtain ⟨x, _, hx⟩ := mem_image.mp ha
    have hpos : 0 < (F a).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    rw [offDiag_card, ← Nat.mul_sub_one]
    have he : (F a).card - 1 + 1 = (F a).card := by omega
    calc
      _ ≤ d * ((F a).card - 1) + d := by gcongr; exact h a
      _ = _ := by nth_rw 2 [← he]; ring
  have hh := sum_le_sum hpoint
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← hpart, ← mul_sum, hsum] at hh
  have he := congrArg (d * ·) I.card_compl_add_card
  change _ ≤ d * Iᶜ.card
  simp only [mul_add, mul_comm d I.card] at he
  have hh' : (collisions f).card + I.card * d ≤ d * Fintype.card K := by simpa using hh
  exact Nat.le_of_add_le_add_right (hh'.trans_eq he.symm)

private theorem exists_many_collisions {c : K} (hc : c ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (hq : 2 * d ≤ Fintype.card K) : ∃ u : K, u ≠ 0 ∧
      Fintype.card K - d ≤ (collisions (fun x ↦ (seed c u d).eval x)).card := by
  classical
  let P : K[X] := C c * X ^ d
  have hP : P.natDegree = d := by simp [P, natDegree_C_mul hc]
  let pairs := (univ : Finset (K × K)).filter fun xy ↦ P.eval xy.1 ≠ P.eval xy.2
  have hsize : Fintype.card K * (Fintype.card K - d) ≤ pairs.card := by
    rw [card_eq_sum_card_fiberwise (s := pairs) (t := univ) (f := Prod.snd)
      (fun _ _ ↦ mem_univ _)]
    calc _ = ∑ _y : K, (Fintype.card K - d) := by simp
         _ ≤ _ := by
           apply sum_le_sum; intro y _
           let T := univ.filter fun x : K ↦ P.eval x = P.eval y
           have hT : T.card ≤ d := hP ▸ fiber_bound P (by omega) (P.eval y)
           have hcomp := T.card_compl_add_card
           have hmap : Tᶜ.card ≤ (pairs.filter fun xy ↦ xy.2 = y).card := by
             apply card_le_card_of_injOn (fun x ↦ (x, y))
             · intro x hx; simpa [pairs, T] using hx
             · intro x _ z _ h; exact congrArg Prod.fst h
           omega
  let slope (xy : K × K) := (P.eval xy.2 - P.eval xy.1) / (xy.1 - xy.2)
  obtain ⟨u, _, hu⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (f := slope)
    (t := univ) (fun _ _ ↦ mem_univ _) univ_nonempty hsize
  have hs (xy : K × K) (hxy : xy ∈ pairs) : xy.1 ≠ xy.2 ∧ slope xy ≠ 0 := by
    have hne := (mem_filter.mp hxy).2
    have hdiff : xy.1 ≠ xy.2 := fun he ↦ hne (congrArg P.eval he)
    exact ⟨hdiff, div_ne_zero (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hdiff)⟩
  obtain ⟨w, hw⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < Fintype.card K - d) hu)
  obtain ⟨hwp, hwu⟩ := mem_filter.mp hw
  refine ⟨u, hwu ▸ (hs w hwp).2, hu.trans (card_le_card ?_)⟩
  intro xy hxy
  obtain ⟨hp, he⟩ := mem_filter.mp hxy
  have hn := (hs xy hp).1
  have hm := (div_eq_iff (sub_ne_zero.mpr hn)).mp he
  apply mem_filter.mpr
  refine ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hn⟩, ?_⟩
  change (seed c u d).eval xy.1 = (seed c u d).eval xy.2
  simp [seed, P] at hm ⊢; linear_combination -hm

private theorem critical_value_bound (p : K[X]) (hp : p.derivative ≠ 0) :
    (univ.filter fun a : K ↦ ¬ (p - C a).Separable).card ≤ p.natDegree - 1 := by
  classical
  let E := AlgebraicClosure K
  let D := (p.derivative.aroots E).toFinset
  let B := univ.filter fun a : K ↦ ¬ (p - C a).Separable
  have root (a : B) : ∃ x ∈ D, aeval x p = algebraMap K E a.val := by
    have ha := (mem_filter.mp a.property).2
    change ¬ IsCoprime (p - C a.val) (derivative (p - C a.val)) at ha
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K E (p - C a.val) _] at ha
    push Not at ha
    obtain ⟨x, h1, h2⟩ := ha
    have hr : x ∈ p.derivative.rootSet E := (mem_rootSet_of_ne hp).mpr (by simpa using h2)
    exact ⟨x, hr, sub_eq_zero.mp (by simpa only [map_sub, aeval_C] using h1)⟩
  choose r hr hv using root
  have hle : B.card ≤ D.card := by
    apply card_le_card_of_injective (f := fun a ↦ ⟨r a, hr a⟩)
    intro a b he
    apply Subtype.ext; apply (algebraMap K E).injective
    rw [← hv a, ← hv b, show r a = r b from congrArg Subtype.val he]
  exact hle.trans <| (Multiset.toFinset_card_le _).trans <|
    p.derivative.card_roots_map_le_natDegree.trans (natDegree_derivative_le _)

/-- If `q ≥ 4d²`, one nonzero slope has at least `q/(4d)` regular omitted values.
The cardinality inequality is cleared of denominators, so no rounding is implicit. -/
theorem exists_regular_seeds {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : c ≠ 0)
    (hq : 4 * d ^ 2 ≤ Fintype.card K) : ∃ u : K, u ≠ 0 ∧ ∃ A : Finset K,
      Fintype.card K ≤ 4 * d * A.card ∧ ∀ a ∈ A,
        (seed c u d - C a).Separable ∧ ∀ x : K, (seed c u d - C a).eval x ≠ 0 := by
  classical
  have hqd : 2 * d ≤ Fintype.card K := by nlinarith
  obtain ⟨u, hu, hcoll⟩ := exists_many_collisions hc hd hqd
  let p := seed c u d
  have hp : p.natDegree = d := seed_degree hc u hd
  let M := (univ.image fun x ↦ p.eval x)ᶜ
  let B := univ.filter fun a : K ↦ ¬ (p - C a).Separable
  have hmiss : Fintype.card K - d ≤ d * M.card := hcoll.trans <|
    collisions_le _ _ (fun a ↦ (fiber_bound p (by omega) a).trans hp.le)
  have hder : p.derivative ≠ 0 := by
    intro he; have h0 := congrArg (eval (0 : K)) he
    simp [p, seed, derivative_mul, derivative_X_pow, zero_pow (show d - 1 ≠ 0 by omega), hu] at h0
  have hbad : B.card ≤ d - 1 := by simpa only [hp] using critical_value_bound p hder
  refine ⟨u, hu, M \ B, ?_, ?_⟩
  · have hsplit := card_sdiff_add_card_inter M B
    have hsmall := card_le_card (inter_subset_right (s₁ := M) (s₂ := B))
    have hm : M.card ≤ (M \ B).card + (d - 1) := by omega
    have hb := Nat.mul_le_mul_left d hm
    have hsub : Fintype.card K - d + d = Fintype.card K := by omega
    nlinarith [Nat.sub_le d 1, Nat.mul_le_mul_left d (Nat.sub_le d 1)]
  · intro a ha; obtain ⟨hm, hb⟩ := mem_sdiff.mp ha
    refine ⟨by simpa [B] using hb, ?_⟩
    intro x hx
    exact (mem_compl.mp hm) (mem_image.mpr ⟨x, mem_univ _, sub_eq_zero.mp (by simpa using hx)⟩)

/-- For one arbitrary graph there is no point-counting premise: the secants alone give
at least `q(q-1)/d` missing projective lines. -/
theorem single_graph_missing_lines (g : K[X]) {d : ℕ} (hd : 2 ≤ d) (hg : g.natDegree = d) :
    Fintype.card K * (Fintype.card K - 1) ≤ d * (missingLines (fun _ : Unit ↦ g) d).card := by
  classical
  let p (m : K) := g - C m * X
  let s (z : K × K) := (g.eval z.1 - g.eval z.2) / (z.1 - z.2)
  let miss := missingLines (fun _ : Unit ↦ g) d
  have hm (m : K) : (p m).natDegree = d := by
    dsimp only [p]; rw [natDegree_sub_eq_left_of_natDegree_lt, hg]
    have h := natDegree_mul_le (p := C m) (q := X)
    simp only [natDegree_C, natDegree_X, zero_add] at h
    omega
  have hcollision (m : K) : (univ.offDiag.filter fun z ↦ s z = m) =
      collisions (fun x ↦ (p m).eval x) := by
    ext z
    simp only [collisions, mem_filter, mem_offDiag, mem_univ, true_and, and_congr_right_iff]
    intro hne
    dsimp only [s]; rw [div_eq_iff (sub_ne_zero.mpr hne)]
    simp only [p, eval_sub, eval_mul, eval_C, eval_X]; constructor <;> intro h <;> linear_combination h
  have homit (m : K) : (miss.filter fun l ↦ l.1 = m) =
      {m} ×ˢ (univ.image fun x : K ↦ (p m).eval x)ᶜ := by
    ext ⟨n,b⟩; simp only [mem_filter, mem_product, mem_singleton, mem_compl,
      mem_image, mem_univ, true_and, not_exists, miss, mem_missingLines_iff hd (fun _ ↦ hg),
      forall_const, p, eval_sub, eval_mul, eval_C, eval_X]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, fun x he ↦ h x (by linear_combination he)⟩
    · rintro ⟨rfl,h⟩; exact ⟨fun x he ↦ h x (by linear_combination he), rfl⟩
  have hc (m : K) : (univ.offDiag.filter fun z ↦ s z = m).card ≤
      d * (miss.filter fun l ↦ l.1 = m).card := by
    rw [hcollision, homit, card_product, card_singleton, one_mul]
    exact collisions_le _ d (fun a ↦ (fiber_bound _ (by rw [hm]; omega) a).trans (hm m).le)
  have H := sum_le_sum (s := univ) fun m _ ↦ hc m
  rw [← mul_sum, ← card_eq_sum_card_fiberwise (f := s) (fun _ _ ↦ mem_univ _),
    ← card_eq_sum_card_fiberwise (s := miss) (f := Prod.fst) (fun _ _ ↦ mem_univ _),
    offDiag_card, card_univ, ← Nat.mul_sub_one] at H
  exact H

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipRootLabels.lean

/-! # Frobenius labels for the roots of a regular specialization

Indexing by the seed's geometric roots packages its factor degrees as cycles of
Frobenius. A separable polynomial with the same permutation on its roots is root-free
over the ground field if that permutation has no fixed point.
-/

namespace Conjectures.AsgarliGhiocaYip

open Polynomial Finset

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]

/-- The elements fixed by the cardinality-power Frobenius are in the base field. -/
theorem mem_base_of_pow_card {x : E} (hx : x ^ Fintype.card K = x) :
    x ∈ (algebraMap K E).range := by
  let p : K[X] := X ^ Fintype.card K - X
  have hsplit : p.Splits := by simpa [p, Nat.card_eq_fintype_card] using
    (Polynomial.splits_X_pow_nat_card_sub_X (K := K))
  apply hsplit.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card)
  simp [p, IsRoot.def, hx]

/-- The permutation induced by the cardinality-power Frobenius on the distinct roots. -/
noncomputable def rootPermutation [Algebra.IsAlgebraic K E] (p : K[X]) :
    Equiv.Perm (p.rootSet E) := by
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have mem (e : E ≃ₐ[K] E) {x : E} (h : x ∈ p.rootSet E) : e x ∈ p.rootSet E := by
    obtain ⟨hn, hx⟩ := mem_rootSet.mp h
    refine mem_rootSet.mpr ⟨hn, ?_⟩
    change aeval (e.toAlgHom x) p = 0
    rw [aeval_algHom_apply, hx, map_zero]
  exact ⟨fun x ↦ ⟨F x, mem F x.property⟩, fun x ↦ ⟨F.symm x, mem F.symm x.property⟩,
    fun _ ↦ Subtype.ext (F.symm_apply_apply _), fun _ ↦ Subtype.ext (F.apply_symm_apply _)⟩

/-- At a seed without a rational root, every Frobenius cycle has length at least two. -/
theorem rootPermutation_no_fixed_point [Algebra.IsAlgebraic K E] (p : K[X])
    (hp : ∀ a : K, p.eval a ≠ 0) (x : p.rootSet E) : rootPermutation p x ≠ x := by
  intro he
  have hpow : x.val ^ Fintype.card K = x.val := congrArg Subtype.val he
  obtain ⟨a, ha⟩ := mem_base_of_pow_card hpow
  have hroot := (mem_rootSet.mp x.property).2
  rw [← ha, ← eval_map_algebraMap, eval_map_apply] at hroot
  exact hp a ((algebraMap K E).injective (hroot.trans (map_zero _).symm))

/-- At a regular point of the twisted ordered-root equations, a rational root would
give a fixed label. The factorization and the Frobenius equations are in `E`. -/
theorem no_root_of_frobenius_labels {L : Type*} [Fintype L] (σ : Equiv.Perm L)
    (hσ : ∀ i, σ i ≠ i) (r : L → E) (hr : ∀ i, r (σ i) = r i ^ Fintype.card K)
    (p : K[X]) (hp : p.Separable)
    (hsplit : p.map (algebraMap K E) = ∏ i, (X - C (r i))) :
    ∀ x : K, p.eval x ≠ 0 := by
  classical
  have hs := hp.map (f := algebraMap K E)
  rw [hsplit, separable_prod_X_sub_C_iff] at hs
  intro x hx
  have he : (p.map (algebraMap K E)).eval (algebraMap K E x) = 0 := by simp [hx]
  rw [hsplit, eval_prod, prod_eq_zero_iff] at he
  obtain ⟨i, _, hi⟩ := he
  have hi' : algebraMap K E x = r i := sub_eq_zero.mp (by simpa using hi)
  apply hσ i (hs ?_)
  rw [hr, ← hi', ← map_pow, FiniteField.pow_card]

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipOrderedRoots.lean

/-! # Counting regular points of the twisted ordered-root cover

Over a fixed field element `t`, a rational ordering is a bijection from the labels at
zero to the roots at `t`, commuting with Frobenius, for each graph. Only nonzero `t`
are counted. The bijections automatically exclude fibers with fewer distinct roots.
-/

namespace Conjectures.AsgarliGhiocaYip

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- The intersection polynomial in `Y`, before division by the leading coefficient. -/
noncomputable def intersectionPolynomial (g : K[X]) (d : ℕ) (u a t : K) : K[X] :=
  (∑ j ∈ range (d + 1), C (g.coeff j * t ^ (d - j)) * X ^ j) + C u * X - C a

theorem intersection_at_zero (g : K[X]) {d : ℕ} (hg : g.natDegree = d) (u a : K) :
    intersectionPolynomial g d u a 0 = seed g.leadingCoeff u d - C a := by
  unfold intersectionPolynomial seed; rw [sum_eq_single d]
  · simp [← hg]
  · intro j hj hjd; simp [zero_pow (by have := mem_range.mp hj; omega : d - j ≠ 0)]
  · simp

private theorem eval_intersection (g : K[X]) (d : ℕ) (u a t y : K) :
    (intersectionPolynomial g d u a t).eval y = homogeneousValue g d y t + u*y - a := by
  simp only [intersectionPolynomial, homogeneousValue, homogenize, eval_sub, eval_add,
    eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, MvPolynomial.eval_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.eval_monomial]
  simp [mul_comm, mul_assoc]

private theorem intersection_degree_le (g : K[X]) {d : ℕ} (hd : 2 ≤ d) (u a t : K) :
    (intersectionPolynomial g d u a t).natDegree ≤ d := by
  rw [intersectionPolynomial, natDegree_sub_C]
  apply (natDegree_add_le ..).trans; apply max_le
  · apply natDegree_sum_le_of_forall_le; intro j hj
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow j).le.trans (by have := mem_range.mp hj; omega))
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_le).trans (by omega))

variable [Fintype K]

private abbrev Roots (p : K[X]) := p.rootSet (AlgebraicClosure K)

/-- A rational ordering over one parameter, expressed without choosing extension bases. -/
abbrev Ordering {k : ℕ} (g : Fin k → K[X]) (d : ℕ) (p : K[X]) (u a t : K) :=
  {r : ∀ i, Roots p ≃ Roots (intersectionPolynomial (g i) d u a t) //
    ∀ i x, r i (rootPermutation p x) = rootPermutation _ (r i x)}

/-- Number of simultaneous rational root orderings over all nonzero scales. -/
noncomputable def orderedPointCount {k : ℕ} (g : Fin k → K[X]) (d : ℕ) (p : K[X]) (u a : K) : ℕ :=
  ∑ t ∈ univ.erase 0, Nat.card (Ordering g d p u a t)

/-- The common leading coefficient supplies a rational ordering at zero, although the
definition of `orderedPointCount` deliberately excludes that fiber. -/
theorem seed_ordering_at_zero {k d : ℕ} (g : Fin k → K[X]) (c u a : K)
    (hg : ∀ i, (g i).natDegree = d ∧ (g i).leadingCoeff = c) :
    0 < Nat.card (Ordering g d (seed c u d - C a) u a 0) := by
  classical
  have he (i : Fin k) : intersectionPolynomial (g i) d u a 0 = seed c u d - C a := by
    rw [intersection_at_zero _ (hg i).1, (hg i).2]
  let e (i : Fin k) : Roots (seed c u d - C a) ≃ Roots (intersectionPolynomial (g i) d u a 0) :=
    Equiv.cast (congrArg (fun p : K[X] ↦ ↥(Roots p)) (he i).symm)
  apply Nat.card_pos_iff.mpr
  refine ⟨⟨⟨e, ?_⟩⟩, inferInstance⟩
  intro i x
  -- Both sides of the transport have the same geometric root.
  apply Subtype.ext
  have cast_val {p q : K[X]} (h : p = q) (y : Roots p) :
      (Equiv.cast (congrArg (fun p : K[X] ↦ ↥(Roots p)) h) y).val = y.val := by cases h; rfl
  exact (cast_val (he i).symm _).trans (congrArg (· ^ Fintype.card K) (cast_val (he i).symm x).symm)

private theorem scale_of_ordering {k d : ℕ} {g : Fin k → K[X]} {p : K[X]} {u a t : K}
    (hL : Nonempty (Roots p)) (hp : ∀ x : K, p.eval x ≠ 0) (ht : t ≠ 0) (r : Ordering g d p u a t) :
    t ∈ goodScales g d u a := by
  refine mem_goodScales.mpr ⟨ht, ?_⟩
  intro i y hy
  let f := intersectionPolynomial (g i) d u a t
  have hf : f.IsRoot y := (eval_intersection ..).trans hy
  by_cases hzero : f = 0
  · obtain ⟨x⟩ := hL
    have hmem : ((r.val i x).val) ∈ f.rootSet (AlgebraicClosure K) := (r.val i x).property
    exact (mem_rootSet.mp hmem).1 hzero
  let l : Roots f := ⟨algebraMap K _ y, mem_rootSet.mpr ⟨hzero, by
    rw [← eval_map_algebraMap, eval_map_apply, hf.eq_zero, map_zero]⟩⟩
  let x := (r.val i).symm l
  apply rootPermutation_no_fixed_point p hp x ((r.val i).injective ?_)
  rw [r.property, (r.val i).apply_symm_apply]
  apply Subtype.ext
  change (algebraMap K (AlgebraicClosure K) y) ^ Fintype.card K = _
  rw [← map_pow, FiniteField.pow_card]

private theorem ordering_card_le {k d : ℕ} (g : Fin k → K[X]) (hd : 2 ≤ d) {p : K[X]}
    (hp : Fintype.card (Roots p) = d) (u a t : K) :
    Nat.card (Ordering g d p u a t) ≤ d ^ (d * k) := by
  classical
  let f i := intersectionPolynomial (g i) d u a t
  have h (i : Fin k) : Fintype.card (Roots (f i)) ≤ d := by
    calc
      _ = ((f i).rootSet (AlgebraicClosure K)).ncard := by rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      _ ≤ (f i).natDegree := (f i).ncard_rootSet_le _
      _ ≤ d := intersection_degree_le _ hd ..
  let incl (r : Ordering g d p u a t) : ∀ i, Roots p → Roots (f i) := fun i ↦ r.val i
  have hinj : Function.Injective incl := by
    intro r s he; apply Subtype.ext; funext i; apply Equiv.ext; exact congrFun (congrFun he i)
  rw [Nat.card_eq_fintype_card]
  calc
    _ ≤ _ := Fintype.card_le_of_injective incl hinj
    _ = ∏ i, Fintype.card (Roots (f i)) ^ d := by simp [Fintype.card_pi, hp]
    _ ≤ ∏ _ : Fin k, d ^ d := by gcongr with i; exact h i
    _ = _ := by simp [pow_mul]

/-- The line-count conclusion reduced to a point count on the explicit finite root data.
The geometric lower estimate for `orderedPointCount` is a hypothesis here. -/
theorem missing_lines_of_ordered_point_count {k d : ℕ} (g : Fin k → K[X]) (hd : 2 ≤ d)
    (hg : ∀ i, (g i).natDegree = d) {c : K} (hc : c ≠ 0) (hlarge : 4 * d^2 ≤ Fintype.card K)
    (hpoints : ∀ u : K, u ≠ 0 → ∀ a : K, let p := seed c u d - C a
      p.Separable → (∀ x : K, p.eval x ≠ 0) → Fintype.card K ≤ 2 * orderedPointCount g d p u a) :
    Fintype.card K ^ 2 ≤ 8 * d * (d - 1) * d ^ (d * k) * (missingLines g d).card := by
  obtain ⟨u, hu, A, hA, hseed⟩ := exists_regular_seeds hd hc hlarge
  apply missing_lines_of_good_scales g hd hg hu A hA
  intro a ha
  let p := seed c u d - C a
  obtain ⟨hsep, hfree⟩ := hseed a ha
  have hp : Fintype.card (Roots p) = d := by
    rw [card_rootSet_eq_natDegree (K := AlgebraicClosure K) hsep (IsAlgClosed.splits _), natDegree_sub_C]
    exact seed_degree hc u hd
  calc
    _ ≤ 2 * orderedPointCount g d p u a := hpoints u hu a hsep hfree
    _ ≤ 2 * ((goodScales g d u a).card * d ^ (d*k)) := by
      gcongr 1
      calc
        _ ≤ ∑ t ∈ univ.erase 0, (if t ∈ goodScales g d u a then d ^ (d*k) else 0) := by
          apply sum_le_sum; intro t ht
          split_ifs with h
          · exact ordering_card_le g hd hp u a t
          · have hL : Nonempty (Roots p) := Fintype.card_pos_iff.mp (by omega)
            have : IsEmpty (Ordering g d p u a t) := ⟨fun r ↦ h (scale_of_ordering hL hfree (ne_of_mem_erase ht) r)⟩
            simp
        _ ≤ ∑ t : K, (if t ∈ goodScales g d u a then d ^ (d*k) else 0) := by
          apply sum_le_sum_of_subset (subset_univ _)
        _ = _ := by simp
    _ = _ := by ring

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipBlockingPencil.lean

/-! # Blocking lines with translates of a monomial graph

The upper bound is a count of bad ordered tuples of translates. We use homogeneous
coordinates so that the conclusion includes the vertical lines and the line at infinity.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial

variable {K : Type*} [Field K]

/-- Every rational projective line contains a point of one of the homogeneous curves
`Y Z^(d-1) = X^d - s Z^d`. Lines and points are specified by nonzero triples. -/
def Blocks (d : ℕ) (S : Finset K) : Prop :=
  ∀ A B C : K, A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 → ∃ s ∈ S, ∃ X Y Z : K,
    (X ≠ 0 ∨ Y ≠ 0 ∨ Z ≠ 0) ∧ A * X + B * Y + C * Z = 0 ∧
      Y * Z ^ (d - 1) = X ^ d - s * Z ^ d

private theorem blocks_of_affine {d : ℕ} (hd : 2 ≤ d) {S : Finset K}
    (h : ∀ m b : K, ∃ x : K, x ^ d - m * x - b ∈ S) : Blocks d S := by
  intro A B C _
  by_cases hB : B = 0
  · obtain ⟨x, hx⟩ := h 0 0
    exact ⟨_, hx, 0, 1, 0, by simp, by simp [hB], by
      simp [zero_pow (show d ≠ 0 by omega), zero_pow (show d - 1 ≠ 0 by omega)]⟩
  · let m := -A / B
    let b := -C / B
    obtain ⟨x, hx⟩ := h m b
    refine ⟨_, hx, x, m * x + b, 1, by simp, ?_, ?_⟩
    · dsimp [m, b]; field_simp; ring
    · simp only [one_pow, mul_one]; ring

variable [Fintype K]

private theorem value_bound [DecidableEq K] (m b : K) {d : ℕ} (hd : 2 ≤ d) :
    Fintype.card K ≤ d * (univ.image fun x : K ↦ x ^ d - m * x - b).card := by
  let p : K[X] := (X ^ d + Polynomial.C (-m) * X) - Polynomial.C b
  have hp : p.natDegree = d := by
    dsimp [p]
    rw [natDegree_sub_C, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    have := natDegree_mul_le (p := Polynomial.C (-m)) (q := X)
    simp only [natDegree_C, natDegree_X, zero_add, natDegree_X_pow] at *
    omega
  have hpos : 0 < p.degree := by
    apply lt_of_lt_of_le _ (le_of_eq (degree_eq_natDegree ?_).symm)
    · rw [hp]; exact_mod_cast (show 0 < d by omega)
    · intro hz; simp [hz] at hp; omega
  have hv := FiniteField.card_image_polynomial_eval hpos
  rw [hp] at hv
  simpa [p, sub_eq_add_neg, add_assoc] using hv

/-- Above the union-bound threshold there is a set of at most `k` distinct translates
meeting every rational projective line, over every finite field. -/
theorem exists_blocking_of_pow_lt {d k : ℕ} (hd : 2 ≤ d)
    (hk : (Fintype.card K : ℝ) ^ 2 * (1 - 1 / (d : ℝ)) ^ k < 1) :
    ∃ S : Finset K, S.card ≤ k ∧ Blocks d S := by
  classical
  let q := Fintype.card K
  let miss (l : K × K) := (univ.image fun x : K ↦ x ^ d - l.1 * x - l.2)ᶜ
  let bad (l : K × K) := Fintype.piFinset fun _ : Fin k ↦ miss l
  let allBad := univ.biUnion bad
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : (0 : ℝ) < q := by exact_mod_cast Fintype.card_pos (α := K)
  have hm (l : K × K) : ((miss l).card : ℝ) ≤ q * (1 - 1 / (d : ℝ)) := by
    have hv := value_bound l.1 l.2 hd
    have hc := (univ.image fun x : K ↦ x ^ d - l.1 * x - l.2).card_compl_add_card
    change (miss l).card + _ = q at hc
    have hv' : (q : ℝ) ≤ d * ((univ.image fun x : K ↦ x ^ d - l.1 * x - l.2).card : ℝ) :=
      by exact_mod_cast hv
    have hc' : ((miss l).card : ℝ) + (univ.image fun x : K ↦ x ^ d - l.1 * x - l.2).card = q :=
      by exact_mod_cast hc
    field_simp
    nlinarith [congrArg (fun z : ℝ ↦ z * d) hc']
  have hb : (allBad.card : ℝ) ≤ (q : ℝ) ^ 2 * (q * (1 - 1 / (d : ℝ))) ^ k := calc
    _ ≤ ∑ l : K × K, ((bad l).card : ℝ) := by exact_mod_cast (card_biUnion_le (t := bad))
    _ ≤ ∑ _l : K × K, ((q : ℝ) * (1 - 1 / (d : ℝ))) ^ k := by
      apply sum_le_sum; intro l _
      simp only [bad, Fintype.card_piFinset_const, Nat.cast_pow]
      gcongr; exact hm l
    _ = _ := by simp [q, sq, mul_assoc]
  have hlt : allBad.card < Fintype.card (Fin k → K) := by
    rw [Fintype.card_pi_const]; change _ < q ^ k
    have ht := mul_lt_mul_of_pos_right hk (pow_pos hq k)
    rw [one_mul] at ht
    exact_mod_cast (lt_of_le_of_lt hb (by simpa [q, mul_pow, mul_left_comm, mul_comm,
      mul_assoc] using ht) : (allBad.card : ℝ) < (q : ℝ) ^ k)
  obtain ⟨f, hf⟩ : ∃ f : Fin k → K, f ∉ allBad := by
    by_contra! ha
    have : allBad = univ := eq_univ_of_forall ha
    simp [this] at hlt
  refine ⟨univ.image f, by simpa using card_image_le (s := univ) (f := f), blocks_of_affine hd ?_⟩
  intro m b
  have hnot : f ∉ bad (m, b) := fun h ↦ hf (mem_biUnion.mpr ⟨_, mem_univ _, h⟩)
  simp only [bad, Fintype.mem_piFinset, miss, mem_compl, not_forall, not_not,
    mem_image, mem_univ, true_and] at hnot
  obtain ⟨i, x, hx⟩ := hnot
  exact ⟨x, hx ▸ mem_image_of_mem f (mem_univ i)⟩

/-- The explicit logarithmic upper bound in the written proof. -/
theorem logarithmic_upper_bound {d k : ℕ} (hd : 2 ≤ d)
    (hk : 2 * Real.log (Fintype.card K) / (-Real.log (1 - 1 / (d : ℝ))) < k) :
    ∃ S : Finset K, S.card ≤ k ∧ Blocks d S := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hpos : 0 < 1 - 1 / (d : ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr hd')
  have hneg := Real.log_neg hpos (sub_lt_self 1 (show 0 < 1 / (d : ℝ) by positivity))
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  apply exists_blocking_of_pow_lt hd
  rw [← Real.log_lt_log_iff (by positivity) one_pos, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_one]
  have := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hk
  push_cast; linarith

/-- The pencil minimum, taken over sets of distinct parameters. -/
noncomputable def blockingNumber (K : Type*) [Field K] (d : ℕ) : ℕ :=
  sInf {n | ∃ S : Finset K, S.card = n ∧ Blocks d S}

theorem blockingNumber_attained {d : ℕ} (hd : 2 ≤ d) :
    ∃ S : Finset K, S.card = blockingNumber K d ∧ Blocks d S := by
  apply Nat.sInf_mem (s := {n | ∃ S : Finset K, S.card = n ∧ Blocks d S})
  refine ⟨_, univ, rfl, blocks_of_affine hd ?_⟩
  exact fun _ _ ↦ ⟨0, mem_univ _⟩

theorem blockingNumber_log_upper {d : ℕ} (hd : 2 ≤ d) :
    blockingNumber K d ≤ ⌊2 * Real.log (Fintype.card K) / (-Real.log (1 - 1 / (d : ℝ)))⌋₊ + 1 := by
  obtain ⟨S, hS, hb⟩ := logarithmic_upper_bound (K := K) hd (k := ⌊_⌋₊ + 1)
    (by push_cast; exact Nat.lt_floor_add_one _)
  exact (Nat.sInf_le (s := {n | ∃ S : Finset K, S.card = n ∧ Blocks d S}) ⟨S, rfl, hb⟩).trans hS

private theorem no_missing_if_blocks {d : ℕ} {S : Finset K} (hb : Blocks d S)
    (e : Fin S.card ≃ S) : missingLines (fun i ↦ X ^ d - C (e i : K)) d = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr; intro l hl
  obtain ⟨s, hs, x, y, z, hn, he, hg⟩ := hb (-l.1) 1 (-l.2) (by simp)
  apply mem_missingLines.mp hl (e.symm ⟨s,hs⟩) x y z hn (by linear_combination he)
  simpa [homogeneousValue, homogenize_X_pow, homogenize_C] using hg

/-- A projectively blocking pencil cannot satisfy a positive missing-line lower bound. -/
theorem blockingNumber_log_lower_of_missing_lines {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ (k : ℕ) (s : Fin k → K), 0 < k → (k : ℝ) ≤ Real.log (Fintype.card K) / (8*d*Real.log d) →
      0 < (missingLines (fun i ↦ X ^ d - C (s i)) d).card) :
    Real.log (Fintype.card K) / (8*d*Real.log d) < blockingNumber K d := by
  obtain ⟨S, hS, hb⟩ := blockingNumber_attained (K := K) hd
  by_contra! hn
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  obtain ⟨s, hs, _⟩ := hb 0 1 0 (by simp)
  have hm := h S.card (fun i ↦ (e i : K)) (card_pos.mpr ⟨s,hs⟩) (by rwa [hS])
  simp [no_missing_if_blocks hb e] at hm

/-- The effective geometric estimate needed on this field. The constant is uniform in
the graph family and `k` can grow with the field; this is not a fixed-`k` estimate. -/
def RegularOrderingEstimate (K : Type*) [Field K] [Fintype K] (d : ℕ) : Prop :=
  ∀ (k : ℕ) (g : Fin k → K[X]) (c : K), 0 < k → (d ^ (d*k)) ^ 8 ≤ Fintype.card K →
    c ≠ 0 → (∀ i, (g i).natDegree = d ∧ (g i).leadingCoeff = c) →
    ∀ u : K, u ≠ 0 → ∀ a : K, let p := seed c u d - C a
      p.Separable → (∀ x : K, p.eval x ≠ 0) → Fintype.card K ≤ 2 * orderedPointCount g d p u a

/-- Error budget for `PROOF.md`, including the deleted fibers. For `D = d^(dk)`
the bounds `D ≥ 4` and `dk ≤ D` permit a uniform estimate when `D^8 ≤ q`. -/
theorem point_count_after_exclusions {q D d k N : ℕ} (hd : 2 ≤ d) (hk : 0 < k)
    (hD : D = d ^ (d*k)) (hq : D^8 ≤ q)
    (h : (q : ℝ) - D^2 * Real.sqrt q - 5 * (D : ℝ) ^ (13/3 : ℝ) -
      D * (1 + (k:ℝ)*d*(2*d-2)) ≤ N) : q ≤ 2*N := by
  have hdk : d ≤ d*k := by simpa using Nat.mul_le_mul_left d hk
  have hD4 : 4 ≤ D := calc
    4 = 2^2 := rfl
    _ ≤ d^2 := Nat.pow_le_pow_left hd _
    _ ≤ D := by rw [hD]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hdkn : d*k ≤ D := by
    have grow (n : ℕ) : n + 1 ≤ 2 ^ n := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    rw [hD]; exact (Nat.le_succ _).trans ((grow _).trans (Nat.pow_le_pow_left hd _))
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD4
  have hq' : (D : ℝ)^8 ≤ q := by exact_mod_cast hq
  have hS := Real.sq_sqrt (show (0:ℝ) ≤ q by positivity)
  have hs : (D : ℝ)^4 ≤ Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul, hS]; exact hq'
  have h2 : (4 : ℝ)^2 ≤ (D : ℝ)^2 := by gcongr
  have h3 : (4 : ℝ)^3 ≤ (D : ℝ)^3 := by gcongr
  have hrad : 8 * (D : ℝ)^2 ≤ Real.sqrt q := le_trans (by nlinarith [sq_nonneg ((D:ℝ)^2 - 8)]) hs
  have e₁ : 8 * ((D : ℝ)^2 * Real.sqrt q) ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_right hrad (Real.sqrt_nonneg (q : ℝ))]
  have hpow : (D : ℝ) ^ (13/3 : ℝ) ≤ (D : ℝ)^5 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (D : ℝ)) (by norm_num : (13/3 : ℝ) ≤ 5)
  have e₂ : 8 * (5 * (D : ℝ)^(13/3 : ℝ)) ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ (D : ℝ)^3 by linarith) (by positivity : 0 ≤ (D : ℝ)^5)]
  have hkd : (k:ℝ)*d ≤ D := by exact_mod_cast (mul_comm d k ▸ hdkn)
  have hdd : (d:ℝ) ≤ D := by exact_mod_cast (hdk.trans hdkn)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : (k:ℝ)*d*(2*d-2) ≤ D*(2*D) := mul_le_mul hkd (by linarith) (by linarith) (by positivity)
  have h₅ : (4 : ℝ)^5 ≤ (D : ℝ)^5 := by gcongr
  have e₃ : 8*((D:ℝ)*(1+(k:ℝ)*d*(2*d-2))) ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ D by positivity),
      mul_le_mul_of_nonneg_right (show (24:ℝ) ≤ (D:ℝ)^5 by linarith) (by positivity : 0 ≤ (D:ℝ)^3),
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ (D:ℝ)^2 by linarith) (by positivity : 0 ≤ (D:ℝ))]
  exact_mod_cast (show (q : ℝ) ≤ 2*N by linarith)

/-- Quantitative all-graph lower bound, conditional only on the root-cover estimate. -/
theorem missing_lines_of_ordering_estimate {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k)
    (hq : 4 * d^2 ≤ Fintype.card K) (g : Fin k → K[X]) {c : K} (hc : c ≠ 0)
    (hg : ∀ i, (g i).natDegree = d ∧ (g i).leadingCoeff = c)
    (hlog : (k : ℝ) ≤ Real.log (Fintype.card K) / (8*d*Real.log d))
    (h : RegularOrderingEstimate K d) :
    Fintype.card K ^ 2 ≤ 8 * d * (d-1) * d ^ (d*k) * (missingLines g d).card := by
  apply missing_lines_of_ordered_point_count g hd (fun i ↦ (hg i).1) hc hq
  apply h k g c hk _ hc hg
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hld := Real.log_pos hd'
  have hpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hx := (le_div_iff₀ (show 0 < 8*(d:ℝ)*Real.log d by positivity)).mp hlog
  have hb : (((d : ℝ) ^ (d*k)) ^ 8) ≤ Fintype.card K := by
    apply (Real.log_le_log_iff (by positivity) hpos).mp
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  exact_mod_cast hb

/-- Both explicit bounds for the pencil minimum, with the outstanding point estimate
visible as a hypothesis. -/
theorem pencil_bounds_of_ordering_estimate {d : ℕ} (hd : 2 ≤ d) (hq : 4*d^2 ≤ Fintype.card K)
    (h : RegularOrderingEstimate K d) :
    Real.log (Fintype.card K) / (8*d*Real.log d) < blockingNumber K d ∧
    blockingNumber K d ≤ ⌊2 * Real.log (Fintype.card K) / (-Real.log (1 - 1 / (d : ℝ)))⌋₊ + 1 := by
  refine ⟨blockingNumber_log_lower_of_missing_lines hd ?_, blockingNumber_log_upper hd⟩
  intro k s hk hklog
  have hg (i : Fin k) : (X ^ d - C (s i)).natDegree = d ∧ (X ^ d - C (s i)).leadingCoeff = 1 :=
    ⟨natDegree_X_pow_sub_C, leadingCoeff_X_pow_sub_C (by omega)⟩
  have hm := missing_lines_of_ordering_estimate hd hk hq (fun i ↦ X ^ d - C (s i)) one_ne_zero hg hklog h
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, mul_zero] at hm
  exact (not_le_of_gt (pow_pos Fintype.card_pos 2)) hm

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipPlaneFactor.lean

/-! # Descent of a monic plane factor through a simple rational root

The inner polynomial variable is the parameter `T`; the outer variable is `Z`.
Only the derivative in `Z` is used. A simple rational root of one specialization
identifies an irreducible factor uniquely, so Frobenius must preserve the monic factor.
-/

namespace Conjectures.AsgarliGhiocaYip

open Polynomial

/-- Polynomials in the parameter `T` and the separator value `Z`, in that order. -/
abbrev PlanePolynomial (R : Type*) [Semiring R] := Polynomial (Polynomial R)

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Specialize the parameter of a plane polynomial, leaving the `Z` variable. -/
noncomputable def specialize (t : R) : PlanePolynomial R →+* R[X] :=
  mapRingHom (evalRingHom t)

/-- Evaluate first at `T = t` and then at `Z = z`. -/
noncomputable def planeEval (t z : R) : PlanePolynomial R →+* R :=
  (evalRingHom z).comp (specialize t)

/-- Map the scalar coefficients of a plane polynomial. -/
noncomputable def planeMap (f : R →+* S) : PlanePolynomial R →+* PlanePolynomial S :=
  mapRingHom (mapRingHom f)

theorem specialize_planeMap (f : R →+* S) (t : R) (P : PlanePolynomial R) :
    specialize (f t) (planeMap f P) = (specialize t P).map f := by
  ext n
  simp [specialize, planeMap, eval_map]

theorem planeEval_map (f : R →+* S) (t z : R) (P : PlanePolynomial R) :
    planeEval (f t) (f z) (planeMap f P) = f (planeEval t z P) := by
  simp [planeEval, specialize_planeMap]

theorem derivative_planeMap (f : R →+* S) (P : PlanePolynomial R) :
    (planeMap f P).derivative = planeMap f P.derivative := by
  exact derivative_map P (mapRingHom f)

/-- A factor through a simple zero is itself simple there. In particular, this
proves that its ordinate derivative is nonzero even in finite characteristic. -/
theorem planeEval_derivative_ne_zero_of_dvd {F P : PlanePolynomial R} {t z : R}
    (hdiv : F ∣ P) (hroot : planeEval t z F = 0)
    (hsimple : planeEval t z P.derivative ≠ 0) : planeEval t z F.derivative ≠ 0 := by
  intro hF
  obtain ⟨H, rfl⟩ := hdiv
  apply hsimple
  rw [derivative_mul, map_add, map_mul, map_mul, hroot, hF, zero_mul, zero_mul, add_zero]

end CommRing

private theorem split_monic {R : Type*} [CommRing R] [IsDomain R] {P A B : R[X]}
    (hP : P.Monic) (h : P = A * B) (hA : ¬ IsUnit A) (hB : ¬ IsUnit B) :
    ∃ U V : R[X], U.Monic ∧ V.Monic ∧ ¬ IsUnit U ∧ ¬ IsUnit V ∧ P = U * V := by
  have hcoeff : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← h, hP.leadingCoeff]
  let u : Rˣ := ⟨A.leadingCoeff, B.leadingCoeff, hcoeff, (mul_comm ..).trans hcoeff⟩
  have hunit : IsUnit (C B.leadingCoeff) := (isUnit_C).mpr (u⁻¹).isUnit
  have hunit' : IsUnit (C A.leadingCoeff) := (isUnit_C).mpr u.isUnit
  refine ⟨A * C B.leadingCoeff, B * C A.leadingCoeff, ?_, ?_,
    fun hu ↦ hA (IsUnit.mul_iff.mp hu).1, fun hv ↦ hB (IsUnit.mul_iff.mp hv).1, ?_⟩
  · simp [Monic, hcoeff]
  · simp [Monic, mul_comm B.leadingCoeff, hcoeff]
  · rw [mul_mul_mul_comm, ← map_mul, mul_comm B.leadingCoeff, hcoeff, map_one, mul_one, ← h]

/-- Monic factorization over a domain, using the outer degree as the strictly
decreasing measure. It is not necessary to choose a normalization on `R`. -/
theorem exists_monic_irred_factorization {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} (hP : P.Monic) :
    ∃ s : Multiset R[X], s.prod = P ∧ ∀ F ∈ s, F.Monic ∧ Irreducible F := by
  by_cases hu : IsUnit P
  · refine ⟨0, ?_, by simp⟩
    simpa using ((hP.isUnit_iff.mp hu).symm)
  rcases irreducible_or_factor hu with hi | ⟨A, B, hA, hB, he⟩
  · exact ⟨{P}, by simp, by simpa using And.intro hP hi⟩
  obtain ⟨F, G, hF, hG, hFu, hGu, hFG⟩ := split_monic hP he hA hB
  have hdeg : P.natDegree = F.natDegree + G.natDegree := by rw [hFG, hF.natDegree_mul hG]
  have hFpos := hF.natDegree_pos_of_not_isUnit hFu
  have hGpos := hG.natDegree_pos_of_not_isUnit hGu
  obtain ⟨s, hs, hs'⟩ := exists_monic_irred_factorization hF
  obtain ⟨t, ht, ht'⟩ := exists_monic_irred_factorization hG
  refine ⟨s + t, by rw [Multiset.prod_add, hs, ht, ← hFG], ?_⟩
  intro H hH
  exact (Multiset.mem_add.mp hH).elim (hs' H) (ht' H)
termination_by P.natDegree
decreasing_by all_goals omega

private theorem exists_monic_irred_at_root {R E : Type*} [CommRing R] [IsDomain R] [Field E]
    (e : R[X] →+* E) {P : R[X]} (hP : P.Monic) (hroot : e P = 0) :
    ∃ F : R[X], F.Monic ∧ Irreducible F ∧ F ∣ P ∧ e F = 0 := by
  have hU : ¬ IsUnit P := fun hu ↦ (hu.map e).ne_zero hroot
  rcases irreducible_or_factor hU with hI | ⟨A, B, hA, hB, h⟩
  · exact ⟨P, hP, hI, dvd_rfl, hroot⟩
  obtain ⟨U, V, hUm, hVm, hUn, hVn, hUV⟩ := split_monic hP h hA hB
  have hdeg : P.natDegree = U.natDegree + V.natDegree := by
    rw [hUV, natDegree_mul hUm.ne_zero hVm.ne_zero]
  have hUdeg := hUm.natDegree_pos_of_not_isUnit hUn
  have hVdeg := hVm.natDegree_pos_of_not_isUnit hVn
  have hprod : e U * e V = 0 := by rwa [← map_mul, ← hUV]
  rcases mul_eq_zero.mp hprod with h0 | h0
  · obtain ⟨F, hm, hi, hd, he⟩ := exists_monic_irred_at_root e hUm h0
    exact ⟨F, hm, hi, hd.trans (hUV ▸ dvd_mul_right U V), he⟩
  · obtain ⟨F, hm, hi, hd, he⟩ := exists_monic_irred_at_root e hVm h0
    exact ⟨F, hm, hi, hd.trans (hUV ▸ dvd_mul_left V U), he⟩
termination_by P.natDegree
decreasing_by all_goals omega

private theorem unique_monic_irred_at_simple_root {R E : Type*}
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R[X]] [Field E]
    (e : R[X] →+* E) {P F G : R[X]} (hsimple : e P.derivative ≠ 0)
    (hF : F.Monic) (hFi : Irreducible F) (hFd : F ∣ P) (hF0 : e F = 0)
    (hG : G.Monic) (hGi : Irreducible G) (hGd : G ∣ P) (hG0 : e G = 0) : F = G := by
  obtain ⟨Q, hQ⟩ := hFd
  have hQ0 : e Q ≠ 0 := by
    intro h
    apply hsimple
    rw [hQ, derivative_mul, map_add, map_mul, map_mul, h, hF0, mul_zero, zero_mul, add_zero]
  rcases hGi.prime.dvd_or_dvd (hQ ▸ hGd) with h | ⟨A, hA⟩
  · exact (eq_of_monic_of_associated hG hF (associated_of_dvd_dvd h (hGi.dvd_symm hFi h))).symm
  · exact (hQ0 (by rw [hA, map_mul, hG0, zero_mul])).elim

section Descent

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
variable [Algebra.IsAlgebraic K E]

/-- Coefficientwise Frobenius, fixing both plane variables. -/
noncomputable def planeFrobenius : PlanePolynomial E ≃ₐ[K] PlanePolynomial E :=
  mapAlgEquiv (mapAlgEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K E))

theorem planeFrobenius_apply (P : PlanePolynomial E) :
    planeFrobenius (K := K) P =
      planeMap (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toAlgHom.toRingHom P := rfl

theorem planeFrobenius_lift (P : PlanePolynomial K) :
    planeFrobenius (K := K) (planeMap (algebraMap K E) P) = planeMap (algebraMap K E) P := by
  ext i j
  simp [planeFrobenius_apply, planeMap]

private theorem exists_planeMap_eq_of_fixed {F : PlanePolynomial E}
    (hF : planeFrobenius (K := K) F = F) : ∃ f : PlanePolynomial K, planeMap (algebraMap K E) f = F := by
  apply (mem_lifts (f := mapRingHom (algebraMap K E)) F).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro j
  apply mem_base_of_pow_card
  have he := congrArg (fun P : PlanePolynomial E ↦ (P.coeff i).coeff j) hF
  simp only [planeFrobenius_apply, planeMap, coe_mapRingHom, coeff_map] at he
  change FiniteField.frobeniusAlgEquivOfAlgebraic K E ((F.coeff i).coeff j) = _ at he
  rwa [FiniteField.coe_frobeniusAlgEquivOfAlgebraic] at he

theorem exists_planeMap_eq_of_frobenius_fixed {F : PlanePolynomial E}
    (hF : planeMap (FiniteField.frobeniusAlgEquivOfAlgebraic K E).toAlgHom.toRingHom F = F) :
    ∃ f : PlanePolynomial K, planeMap (algebraMap K E) f = F :=
  exists_planeMap_eq_of_fixed hF

/-- Step 3 of the reduction. A simple rational zero of a monic plane polynomial
pins a monic factor over the ground field that is irreducible over `E`.
Taking `E = AlgebraicClosure K` gives the needed geometric irreducibility. -/
theorem exists_geometric_factor_at_simple_root {P : PlanePolynomial K} (hP : P.Monic)
    {t z : K} (hroot : planeEval t z P = 0) (hsimple : planeEval t z P.derivative ≠ 0) :
    ∃ F : PlanePolynomial K, F.Monic ∧ Irreducible (planeMap (algebraMap K E) F) ∧
      F ∣ P ∧ planeEval t z F = 0 ∧ 0 < F.natDegree ∧ F.natDegree ≤ P.natDegree := by
  let f := algebraMap K E
  let Q := planeMap f P
  let e := planeEval (f t) (f z)
  have hQ : Q.Monic := hP.map _
  have hQ0 : e Q = 0 := by simp [Q, e, planeEval_map, hroot]
  have hQs : e Q.derivative ≠ 0 := by
    change planeEval (f t) (f z) (planeMap f P).derivative ≠ 0
    rw [derivative_planeMap, planeEval_map, ← f.map_zero, f.injective.ne_iff]
    exact hsimple
  obtain ⟨G, hG, hGi, hGd, hG0⟩ := exists_monic_irred_at_root e hQ hQ0
  let φ := planeFrobenius (K := K) (E := E)
  have hφQ : φ Q = Q := planeFrobenius_lift P
  have hφG : φ G = G := by
    have hφG0 : e (φ G) = 0 := by
      let ψ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
      simpa [φ, planeFrobenius_apply, e, f, ψ, AlgEquiv.commutes, hG0] using
        planeEval_map ψ.toAlgHom.toRingHom (f t) (f z) G
    have hφGd : φ G ∣ Q := by
      obtain ⟨H, hH⟩ := hGd
      exact ⟨φ H, hφQ.symm.trans ((congrArg φ hH).trans (map_mul φ G H))⟩
    have hφGi : Irreducible (φ G) := (MulEquiv.irreducible_iff φ.toRingEquiv.toMulEquiv).mpr hGi
    have hφGm : (φ G).Monic := hG.map _
    exact unique_monic_irred_at_simple_root e hQs hφGm hφGi hφGd hφG0 hG hGi hGd hG0
  obtain ⟨F, hF⟩ := exists_planeMap_eq_of_fixed hφG
  obtain ⟨H, hH⟩ := hGd
  have hφH : φ H = H := by
    apply mul_left_cancel₀ hG.ne_zero
    have h := congrArg φ hH
    rw [map_mul, hφG, hφQ, hH] at h
    exact h.symm
  obtain ⟨B, hB⟩ := exists_planeMap_eq_of_fixed hφH
  have hf' : Function.Injective (mapRingHom f) := map_injective f f.injective
  have hf : Function.Injective (planeMap f) := map_injective (mapRingHom f) hf'
  have hFd : F ∣ P := by
    refine ⟨B, hf ?_⟩
    rw [map_mul, hF, hB]; exact hH
  have hFm : F.Monic := monic_of_injective hf' (show (planeMap f F).Monic by rw [hF]; exact hG)
  have hFi : Irreducible (planeMap f F) := hF.symm ▸ hGi
  have hF0 : planeEval t z F = 0 := by
    apply f.injective
    rw [← planeEval_map, hF, hG0, map_zero]
  refine ⟨F, hFm, hFi, hFd, hF0, hFm.natDegree_pos.mpr ?_, natDegree_le_of_dvd hFd hP.ne_zero⟩
  intro h; exact hFi.not_isUnit (by rw [h, map_one]; exact isUnit_one)

end Descent

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipIntersectionFamily.lean

/-! # The intersection equations as a formal monic family -/

namespace Conjectures.AsgarliGhiocaYip

open Polynomial Finset
open scoped Classical

variable {K : Type*} [Field K]

/-- Parameter polynomial in `T`, ordinate polynomial in `Y`. Dividing by the
common leading coefficient supplies a monic polynomial in the ordinate. -/
noncomputable def monicIntersectionFamily (g : K[X]) (d : ℕ) (c u a : K) : PlanePolynomial K :=
  (∑ j ∈ range (d + 1), monomial j (C (g.coeff j * c⁻¹) * X ^ (d - j))) +
    monomial 1 (C (u * c⁻¹)) - monomial 0 (C (a * c⁻¹))

theorem specialize_monicIntersectionFamily (g : K[X]) (d : ℕ) (c u a t : K) :
    specialize t (monicIntersectionFamily g d c u a) = C c⁻¹ * intersectionPolynomial g d u a t := by
  simp only [monicIntersectionFamily, intersectionPolynomial, specialize, coe_mapRingHom, map_sub,
    map_add, Polynomial.map_sum, ← C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, coe_evalRingHom, eval_C, eval_pow, eval_X,
    mul_sub, mul_add, mul_sum, pow_zero, pow_one, mul_one, map_mul]
  have hsum : (∑ j ∈ range (d + 1), C (g.coeff j) * C c⁻¹ * C (t ^ (d - j)) * X ^ j) =
      ∑ j ∈ range (d + 1), C c⁻¹ * (C (g.coeff j) * C (t ^ (d - j)) * X ^ j) := by
    apply sum_congr rfl
    intro j _; ring
  rw [hsum]
  ring

theorem natDegree_coeff_monicIntersectionFamily_le (g : K[X]) (d : ℕ) (c u a : K) (j : ℕ) :
    ((monicIntersectionFamily g d c u a).coeff j).natDegree ≤ d - j := by
  unfold monicIntersectionFamily
  simp only [coeff_add, coeff_sub, finsetSum_coeff, coeff_monomial]
  apply (natDegree_sub_le ..).trans (max_le ?_ ?_)
  · apply (natDegree_add_le ..).trans (max_le ?_ ?_)
    · apply natDegree_sum_le_of_forall_le
      intro m _
      split_ifs with h
      · subst m
        exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
      · simp
    · split_ifs
      · simp only [natDegree_C, Nat.zero_le]
      · simp
  · split_ifs
    · simp only [natDegree_C, Nat.zero_le]
    · simp

theorem monic_monicIntersectionFamily (g : K[X]) {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : c ≠ 0)
    (hg : g.natDegree = d) (hg' : g.leadingCoeff = c) (u a : K) :
    (monicIntersectionFamily g d c u a).Monic ∧ (monicIntersectionFamily g d c u a).natDegree = d := by
  let F := monicIntersectionFamily g d c u a
  have hle : F.natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have hn : j ∉ range (d + 1) := by simp; omega
    simp only [F, monicIntersectionFamily, coeff_sub, coeff_add, finsetSum_coeff]
    rw [sum_eq_zero]
    · rw [coeff_monomial_of_ne _ (show j ≠ 1 by omega), coeff_monomial_of_ne _ (show j ≠ 0 by omega)]
      simp
    · intro m hm
      exact coeff_monomial_of_ne _ (by have := mem_range.mp hm; omega)
  have hcd : F.coeff d = 1 := by
    have hgcoeff : g.coeff d = c := by rw [← hg, coeff_natDegree, hg']
    simp only [F, monicIntersectionFamily, coeff_sub, coeff_add, finsetSum_coeff]
    rw [sum_eq_single d]
    · rw [coeff_monomial_same]
      rw [coeff_monomial_of_ne _ (show d ≠ 1 by omega), coeff_monomial_of_ne _ (show d ≠ 0 by omega)]
      simp [hgcoeff, hc]
    · intro m _ hm; exact coeff_monomial_of_ne _ hm.symm
    · simp
  have hn : F.natDegree = d := le_antisymm hle (le_natDegree_of_ne_zero (hcd.symm ▸ one_ne_zero))
  exact ⟨by rw [Monic, ← coeff_natDegree, hn, hcd], hn⟩

private theorem exists_multiset_enumeration {α : Type*} (M : Multiset α) :
    ∃ v : Fin M.card → α, (univ : Finset (Fin M.card)).val.map v = M := by
  induction M using Quotient.inductionOn with
  | h l =>
    refine ⟨fun i ↦ l[i.val], ?_⟩
    rw [Fin.univ_val_map]
    exact congrArg (fun L : List α ↦ (L : Multiset α)) (List.ofFn_get l)

/-- Enumerate the roots of a monic polynomial with multiplicity over any
algebraically closed field. The same interface works at the generic point. -/
theorem exists_monic_root_factorization {L : Type*} [Field L] [IsAlgClosed L]
    {p : L[X]} (hm : p.Monic) {d : ℕ} (hd : p.natDegree = d) :
    ∃ v : Fin d → L, p = ∏ j, (X - C (v j)) := by
  have hc : p.roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hd
  obtain ⟨v, hv⟩ := exists_multiset_enumeration p.roots
  let e := finCongr hc.symm
  let w : Fin d → L := v ∘ e
  have hw : (univ : Finset (Fin d)).val.map w = p.roots := by
    rw [show w = v ∘ e from rfl, ← Multiset.map_map]
    have he : (univ : Finset (Fin d)).val.map e = (univ : Finset (Fin p.roots.card)).val := by
      change (univ : Finset (Fin d)).val.map e.toEmbedding = _
      rw [← Finset.map_val (f := e.toEmbedding), map_univ_equiv]
    rw [he, hv]
  refine ⟨w, ?_⟩
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hm, ← hw, Multiset.map_map]
  rfl

/-- A degree-sized enumeration that works also at fibers with multiple roots. -/
theorem exists_intersection_enumeration (g : K[X]) {d : ℕ} (hd : 2 ≤ d) {c : K} (hc : c ≠ 0)
    (hg : g.natDegree = d) (hg' : g.leadingCoeff = c) (u a t : K) :
    ∃ v : Fin d → AlgebraicClosure K,
      Set.range v = (intersectionPolynomial g d u a t).rootSet (AlgebraicClosure K) ∧
      (specialize t (monicIntersectionFamily g d c u a)).map (algebraMap K (AlgebraicClosure K)) =
        ∏ j, (X - C (v j)) := by
  let E := AlgebraicClosure K
  let F := monicIntersectionFamily g d c u a
  let Q := (specialize t F).map (algebraMap K E)
  obtain ⟨hF, hFdeg⟩ := monic_monicIntersectionFamily g hd hc hg hg' u a
  have hQ : Q.Monic := (hF.map _).map _
  have hQdeg : Q.natDegree = d := ((hF.map _).natDegree_map _).trans ((hF.natDegree_map _).trans hFdeg)
  have hR : Q.roots.card = d := (IsAlgClosed.card_roots_eq_natDegree).trans hQdeg
  obtain ⟨w, hw⟩ := exists_multiset_enumeration Q.roots
  let e := finCongr hR.symm
  let v : Fin d → E := w ∘ e
  have hv : (univ : Finset (Fin d)).val.map v = Q.roots := by
    rw [show v = w ∘ e from rfl, ← Multiset.map_map]
    have he : (univ : Finset (Fin d)).val.map e = (univ : Finset (Fin Q.roots.card)).val := by
      change (univ : Finset (Fin d)).val.map e.toEmbedding = _
      rw [← Finset.map_val (f := e.toEmbedding), map_univ_equiv]
    rw [he, hw]
  refine ⟨v, ?_, ?_⟩
  · have hs : Q.roots = (intersectionPolynomial g d u a t).aroots E := by
      change ((specialize t F).map (algebraMap K E)).roots = _
      rw [specialize_monicIntersectionFamily, Polynomial.map_mul, Polynomial.map_C, roots_C_mul]
      simpa only [map_zero] using (algebraMap K E).injective.ne (inv_ne_zero hc)
    ext z
    change (∃ j, v j = z) ↔ z ∈ (intersectionPolynomial g d u a t).rootSet E
    rw [Polynomial.rootSet, Finset.mem_coe, Multiset.mem_toFinset, ← hs, ← hv]
    simp only [Multiset.mem_map, Finset.mem_val, mem_univ, true_and]
  · change Q = _
    have hsplit : Q.Splits := IsAlgClosed.splits Q
    rw [hsplit.eq_prod_roots_of_monic hQ, ← hv, Multiset.map_map]
    rfl

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipPlaneBudget.lean

/-! # The uniform error budget for the plane-curve reduction -/

namespace Conjectures.AsgarliGhiocaYip

private theorem factorial_le_pow_pred {d : ℕ} (hd : 1 ≤ d) : d.factorial ≤ d ^ (d - 1) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hz : d = 0
    · subst d; decide
    have hd' : 1 ≤ d := by omega
    have he : d - 1 + 1 = d := by omega
    rw [Nat.factorial_succ, Nat.succ_sub_one, ← he, pow_succ]
    rw [he]
    exact (Nat.mul_le_mul_left _ ((ih hd').trans (Nat.pow_le_pow_left (Nat.le_succ d) _))).trans_eq
      (Nat.mul_comm ..)

theorem twice_factorial_pow_le {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) :
    2 * d.factorial ^ k ≤ d ^ (d * k) := by
  have h : 2 * d.factorial ≤ d ^ d := calc
    _ ≤ d * d ^ (d - 1) := Nat.mul_le_mul hd (factorial_le_pow_pred (by omega))
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (show 1 ≤ d by omega)]
  calc
    _ ≤ 2 ^ k * d.factorial ^ k := Nat.mul_le_mul_right _ (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    _ = (2 * d.factorial) ^ k := (mul_pow ..).symm
    _ ≤ (d ^ d) ^ k := Nat.pow_le_pow_left h _
    _ = _ := (pow_mul ..).symm

theorem four_le_ordering_degree_bound {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k) :
    4 ≤ d ^ (d * k) := by
  have hdk : d ≤ d * k := by simpa using Nat.mul_le_mul_left d hk
  exact (Nat.pow_le_pow_left hd 2).trans (Nat.pow_le_pow_right (by omega) (hd.trans hdk))

theorem plane_bound_threshold {q N D : ℕ} (hN : 0 < N) (hND : 2 * N ≤ D)
    (hD : 4 ≤ D) (hq : D^8 ≤ q) : 9 * (N + 1)^4 < q := by
  have hND' : N + 1 ≤ D := Nat.le_trans (Nat.add_le_add_left hN N) (by omega)
  have h : (9 : ℕ) < D^4 := (by decide : 9 < 4^4).trans_le (Nat.pow_le_pow_left hD _)
  have hp : 0 < D^4 := by positivity
  calc
    _ ≤ 9 * D^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hND' _)
    _ < D^4 * D^4 := Nat.mul_lt_mul_of_pos_right h hp
    _ = D^8 := (pow_add D 4 4).symm
    _ ≤ q := hq

/-- A degree-`N` plane bound and the deletion of at most `(2*N^2+1)*N`
points leave at least half the field, uniformly in the size of the family. -/
theorem point_count_after_plane_exclusions {q N D B : ℕ} (hN : 0 < N) (hND : 2 * N ≤ D)
    (hD : 4 ≤ D) (hq : D^8 ≤ q)
    (hcount : (q : ℝ) - 2 * (N : ℝ)^3 * Real.sqrt q - (2 * (N : ℝ)^2 + 1) * N ≤ B) :
    q ≤ 2 * B := by
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hND' : (2 : ℝ) * N ≤ D := by exact_mod_cast hND
  have hq' : (D : ℝ)^8 ≤ q := by exact_mod_cast hq
  have hS := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
  have hs : (D : ℝ)^4 ≤ Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul, hS]
    exact hq'
  have hN3 : 8 * (N : ℝ)^3 ≤ (D : ℝ)^3 := calc
    _ = (2 * (N : ℝ))^3 := by ring
    _ ≤ _ := by gcongr
  have hD3 : 2 * (D : ℝ)^3 ≤ (D : ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D by linarith) (by positivity : 0 ≤ (D : ℝ)^3)]
  have hroot : 16 * (N : ℝ)^3 ≤ Real.sqrt q := by linarith
  have h₁ : 8 * (2 * (N : ℝ)^3 * Real.sqrt q) ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (q : ℝ))]
  have hk : (1 : ℝ) ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hD5 : (24 : ℝ) ≤ (D : ℝ)^5 := by
    have ht : (4 : ℝ)^5 ≤ (D : ℝ)^5 := by gcongr
    linarith
  have h₂ : 8 * ((2 * (N : ℝ)^2 + 1) * N) ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (N : ℝ)),
      mul_le_mul_of_nonneg_right hD5 (by positivity : 0 ≤ (D : ℝ)^3)]
  exact_mod_cast (show (q : ℝ) ≤ 2 * B by linarith)

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipSeparator.lean

/-! # A separator for simultaneous root orderings

One ground-field scalar suffices to separate all the orderings at the seed.
The coefficients of the collision polynomial are the Vandermonde moments of
the differences of the two orderings.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {k d : ℕ}

/-- A family with one permutation of the `d` root labels per polynomial. -/
abbrev LabelPermutations (k d : ℕ) := Fin k → Equiv.Perm (Fin d)

/-- The parameter-dependent linear function on an array of geometric roots. -/
noncomputable def separatorPolynomial (r : Fin d → E) (v : Fin k → Fin d → E) : E[X] :=
  ∑ e : Fin (k * d),
    let (i, h) := (finProdFinEquiv (m := k) (n := d)).symm e
    monomial e.val (∑ j, v i j * r j ^ h.val)

/-- Evaluate the separator using a scalar in the ground field. -/
noncomputable def separatorValue (r : Fin d → E) (s : K) (v : Fin k → Fin d → E) : E :=
  (separatorPolynomial r v).eval (algebraMap K E s)

private theorem coeff_separatorPolynomial (r : Fin d → E) (v : Fin k → Fin d → E)
    (e : Fin (k * d)) :
    (separatorPolynomial r v).coeff e.val =
      ∑ j, v (finProdFinEquiv.symm e).1 j * r j ^ (finProdFinEquiv.symm e).2.val := by
  rw [separatorPolynomial, finsetSum_coeff, sum_eq_single e]
  · exact coeff_monomial_same ..
  · intro l _ hl
    exact coeff_monomial_of_ne _ (fun h ↦ hl (Fin.ext h.symm))
  · simp

theorem separatorPolynomial_injective {r : Fin d → E} (hr : Function.Injective r) :
    Function.Injective (separatorPolynomial (k := k) r) := by
  intro v w h
  funext i j
  have hm (l : Fin d) : (∑ j', (v i j' - w i j') * r j' ^ l.val) = 0 := by
    have hc := congrArg (fun p : E[X] ↦ p.coeff (finProdFinEquiv (i, l)).val) h
    simp only [coeff_separatorPolynomial, Equiv.symm_apply_apply] at hc
    simpa only [sub_mul, sum_sub_distrib, sub_eq_zero] using hc
  have hz := congrFun (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hr hm) j
  exact sub_eq_zero.mp hz

private theorem natDegree_separatorPolynomial (r : Fin d → E) (v : Fin k → Fin d → E) :
    (separatorPolynomial r v).natDegree ≤ k * d - 1 := by
  unfold separatorPolynomial
  apply natDegree_sum_le_of_forall_le
  intro e _
  exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt e.isLt)

private theorem card_eval_zero_le [Fintype K] [DecidableEq K] [DecidableEq E]
    {p : E[X]} (hp : p ≠ 0) :
    (univ.filter fun s : K ↦ p.eval (algebraMap K E s) = 0).card ≤ p.natDegree := by
  classical
  apply (card_le_card_of_injOn (algebraMap K E) (t := p.roots.toFinset) ?_ ?_).trans
    ((Multiset.toFinset_card_le _).trans (card_roots' p))
  · intro s hs
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp hs).2)
  · exact (algebraMap K E).injective.injOn

/-- A degree-bounded family of distinct polynomials admits one simultaneous
injective evaluation at a base-field element. -/
theorem exists_injective_evaluation [Fintype K] {ι : Type*} [Fintype ι] {f : ι → E[X]}
    (hf : Function.Injective f) {b : ℕ} (hdeg : ∀ i, (f i).natDegree ≤ b)
    (hq : (Fintype.card ι)^2 * b < Fintype.card K) :
    ∃ s : K, Function.Injective (fun i ↦ (f i).eval (algebraMap K E s)) := by
  classical
  let pairs := (univ : Finset (ι × ι)).filter fun p ↦ p.1 ≠ p.2
  let collision (p : ι × ι) := (univ : Finset K).filter fun s ↦
    (f p.1 - f p.2).eval (algebraMap K E s) = 0
  let bad := pairs.biUnion collision
  have hpairs : pairs.card ≤ (Fintype.card ι)^2 := by
    simpa [pow_two] using card_le_card (filter_subset _ (univ : Finset (ι × ι)))
  have hbad : bad.card < Fintype.card K := by
    apply lt_of_le_of_lt ?_ hq
    apply (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ hpairs)
    intro p hp
    refine (card_eval_zero_le (K := K) (p := f p.1 - f p.2) (sub_ne_zero.mpr ?_)).trans ?_
    · exact fun h ↦ (mem_filter.mp hp).2 (hf h)
    · exact (natDegree_sub_le ..).trans (max_le (hdeg _) (hdeg _))
  obtain ⟨s, hs⟩ : ∃ s : K, s ∉ bad := by
    by_contra! h
    simp [eq_univ_of_forall h] at hbad
  refine ⟨s, fun i j h ↦ ?_⟩
  by_contra hij
  refine hs (mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩, ?_⟩)
  apply mem_filter.mpr
  exact ⟨mem_univ _, by simpa only [eval_sub] using sub_eq_zero.mpr h⟩

/-- A point at which no pair of distinct arrays has colliding values. It is enough
to count the ordered pairs, rather than reducing the count by symmetry. -/
theorem exists_separator [Fintype K] {ι : Type*} [Fintype ι] {r : Fin d → E}
    (hr : Function.Injective r) {v : ι → Fin k → Fin d → E} (hv : Function.Injective v)
    (hq : (Fintype.card ι)^2 * (k * d - 1) < Fintype.card K) :
    ∃ s : K, Function.Injective (fun i ↦ separatorValue r s (v i)) :=
  exists_injective_evaluation ((separatorPolynomial_injective hr).comp hv)
    (fun i ↦ natDegree_separatorPolynomial r (v i)) hq

theorem card_labelPermutations : Fintype.card (LabelPermutations k d) = d.factorial ^ k := by
  simp [LabelPermutations, Fintype.card_perm]

omit [Field K] in
theorem label_collision_budget [Fintype K] (hd : 2 ≤ d) (hk : 0 < k)
    (hq : (d ^ (d * k)) ^ 8 ≤ Fintype.card K) :
    (Fintype.card (LabelPermutations k d))^2 * (k * d - 1) < Fintype.card K := by
  let D := d ^ (d * k)
  have hN : Fintype.card (LabelPermutations k d) ≤ D := by
    let f (p : LabelPermutations k d) (i : Fin k) (j : Fin d) : Fin d := p i j
    have hf : Function.Injective f := by
      intro p p' h
      funext i
      apply Equiv.ext; intro j
      exact congrFun (congrFun h i) j
    simpa [D, Fintype.card_pi, pow_mul] using Fintype.card_le_of_injective f hf
  have hD : 1 < D := one_lt_pow₀ (by omega) (by positivity)
  have hgrow (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hkd : k * d - 1 ≤ D := by
    rw [mul_comm k d]
    exact (by omega : d * k - 1 ≤ d * k + 1).trans
      ((hgrow _).trans (Nat.pow_le_pow_left hd _))
  calc
    _ ≤ D^2 * D := Nat.mul_le_mul (Nat.pow_le_pow_left hN _) hkd
    _ = D^3 := (pow_succ _ _).symm
    _ < D^8 := Nat.pow_lt_pow_right hD (by decide)
    _ ≤ _ := hq

/-- Step 1 of the reduction: when every polynomial has the same `d` distinct seed
roots, one scalar from `K` separates all the simultaneous label permutations. -/
theorem exists_seed_separator [Fintype K] (hd : 2 ≤ d) (hk : 0 < k)
    (hq : (d ^ (d * k)) ^ 8 ≤ Fintype.card K) {r : Fin d → E} (hr : Function.Injective r) :
    ∃ s : K, Function.Injective
      (fun p : LabelPermutations k d ↦ separatorValue r s (fun i j ↦ r (p i j))) := by
  apply exists_separator hr
  · intro p p' h
    funext i
    apply Equiv.ext; intro j
    exact hr (congrFun (congrFun h i) j)
  · exact label_collision_budget hd hk hq

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipResolventFiber.lean

/-! # The polynomial of ordering values in one fiber

The product uses permutations of an enumeration with multiplicities. It need
not start with distinct roots: separability of the product forces distinctness.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {k d : ℕ}

/-- The product over all permuted tuples in a specialization of the cover. -/
noncomputable def orderingResolvent (r : Fin d → E) (s : K) (v : Fin k → Fin d → E) : E[X] :=
  ∏ p : LabelPermutations k d, (X - C (separatorValue r s (fun i j ↦ v i (p i j))))

theorem monic_orderingResolvent (r : Fin d → E) (s : K) (v : Fin k → Fin d → E) :
    (orderingResolvent r s v).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

theorem natDegree_orderingResolvent (r : Fin d → E) (s : K) (v : Fin k → Fin d → E) :
    (orderingResolvent r s v).natDegree = d.factorial ^ k := by
  rw [orderingResolvent, natDegree_finsetProd_X_sub_C_eq_card, card_univ, card_labelPermutations]

theorem separable_orderingResolvent_iff (r : Fin d → E) (s : K) (v : Fin k → Fin d → E) :
    (orderingResolvent r s v).Separable ↔ Function.Injective
      (fun p : LabelPermutations k d ↦ separatorValue r s (fun i j ↦ v i (p i j))) :=
  separable_prod_X_sub_C_iff

theorem orderingResolvent_reindex (r : Fin d → E) (s : K) (v : Fin k → Fin d → E)
    (τ : LabelPermutations k d) : orderingResolvent r s (fun i j ↦ v i (τ i j)) = orderingResolvent r s v := by
  exact Equiv.prod_comp (Equiv.mulLeft τ) (fun p : LabelPermutations k d ↦
    X - C (separatorValue r s (fun i j ↦ v i (p i j))))

theorem eval_orderingResolvent_at_value (r : Fin d → E) (s : K) (v : Fin k → Fin d → E)
    (p : LabelPermutations k d) :
    (orderingResolvent r s v).eval (separatorValue r s (fun i j ↦ v i (p i j))) = 0 := by
  classical
  simp only [orderingResolvent, eval_prod, eval_sub, eval_X, eval_C, prod_eq_zero_iff, mem_univ, true_and]
  exact ⟨p, sub_self _⟩

theorem existsUnique_labelPermutations_of_root {r : Fin d → E} {s : K} {v : Fin k → Fin d → E}
    (hsep : (orderingResolvent r s v).Separable) {z : E} (hz : (orderingResolvent r s v).eval z = 0) :
    ∃! p : LabelPermutations k d, separatorValue r s (fun i j ↦ v i (p i j)) = z := by
  classical
  simp only [orderingResolvent, eval_prod, eval_sub, eval_X, eval_C,
    prod_eq_zero_iff, mem_univ, true_and, sub_eq_zero] at hz
  obtain ⟨p, hp⟩ := hz
  exact ⟨p, hp.symm, fun p' hp' ↦ (separable_orderingResolvent_iff r s v).mp hsep (hp'.trans hp)⟩

theorem injective_of_separable_orderingResolvent {r : Fin d → E} {s : K} {v : Fin k → Fin d → E}
    (hsep : (orderingResolvent r s v).Separable) (i : Fin k) : Function.Injective (v i) := by
  classical
  intro a b hab
  let e : LabelPermutations k d := fun _ ↦ Equiv.refl _
  let p : LabelPermutations k d := Function.update e i (Equiv.swap a b)
  have h : (fun i' j ↦ v i' (p i' j)) = fun i' j ↦ v i' (e i' j) := by
    funext i' j
    by_cases hi : i' = i
    · subst i'
      simp only [p, Function.update_self, e, Equiv.refl_apply]
      by_cases haj : j = a
      · subst j; simpa using hab.symm
      by_cases hbj : j = b
      · subst j; simpa using hab
      · rw [Equiv.swap_apply_of_ne_of_ne haj hbj]
    · simp [p, Function.update_of_ne hi]
  have hp : p = e := (separable_orderingResolvent_iff r s v).mp hsep (congrArg (separatorValue r s) h)
  have he := congrArg (fun w : LabelPermutations k d ↦ w i a) hp
  simpa [p, e] using he.symm

theorem map_separatorValue (φ : E ≃ₐ[K] E) {r : Fin d → E} (σ : Equiv.Perm (Fin d))
    (hσ : ∀ j, φ (r j) = r (σ j)) (s : K) (v : Fin k → Fin d → E) :
    φ (separatorValue r s v) = separatorValue r s (fun i j ↦ φ (v i (σ.symm j))) := by
  classical
  simp only [separatorValue, separatorPolynomial, eval_finsetSum, eval_monomial,
    map_sum, map_mul, map_pow, AlgEquiv.commutes, hσ]
  apply sum_congr rfl
  intro e _
  let i := (finProdFinEquiv (m := k) (n := d)).symm e
  simpa only [Equiv.symm_apply_apply] using Equiv.sum_comp σ
    (fun j ↦ φ (v i.1 (σ.symm j)) * r j ^ i.2.val * (algebraMap K E s)^e.val)

/-- If the separator values are distinct, the permutation picked out by a rational
root intertwines the action on the labels with the action on the enumerated roots. -/
theorem equivariant_of_rational_ordering_value
    (φ : E ≃ₐ[K] E) {r : Fin d → E} (σ : Equiv.Perm (Fin d)) (hσ : ∀ j, φ (r j) = r (σ j))
    {s : K} {v : Fin k → Fin d → E} (τ : Fin k → Equiv.Perm (Fin d))
    (hτ : ∀ i j, φ (v i j) = v i (τ i j)) (hsep : (orderingResolvent r s v).Separable)
    (p : LabelPermutations k d) {z : K}
    (h : separatorValue r s (fun i j ↦ v i (p i j)) = algebraMap K E z) :
    ∀ i j, φ (v i (p i j)) = v i (p i (σ j)) := by
  let p' : LabelPermutations k d := fun i ↦ (σ.symm.trans (p i)).trans (τ i)
  have hp' : separatorValue r s (fun i j ↦ v i (p' i j)) = algebraMap K E z := by
    have he := map_separatorValue φ σ hσ s (fun i j ↦ v i (p i j))
    rw [h, AlgEquiv.commutes] at he
    simpa [p', hτ] using he.symm
  have heq : p' = p := (separable_orderingResolvent_iff r s v).mp hsep (hp'.trans h.symm)
  intro i j
  have he := congrArg (fun w : LabelPermutations k d ↦ w i (σ j)) heq
  simpa [p', hτ] using congrArg (v i) he

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipSymmetricBlocks.lean

/-! # Fundamental theorem of symmetric polynomials in disjoint blocks

This module uses the one-block theorem over a coefficient ring containing all
other blocks. The multipolynomials are formal; no evaluation over a finite field
is used to establish a polynomial identity.
-/

namespace Conjectures.AsgarliGhiocaYip

open MvPolynomial Finset

variable {ι R : Type*} [CommRing R] {d : ℕ}

private abbrev OffBlock (i : ι) (d : ℕ) := {a : ι × Fin d // a.1 ≠ i}

private def blockIndexEquiv [DecidableEq ι] (i : ι) : Fin d ⊕ OffBlock i d ≃ ι × Fin d where
  toFun := Sum.elim (fun j ↦ (i, j)) Subtype.val
  invFun a := if h : a.1 = i then .inl a.2 else .inr ⟨a, h⟩
  left_inv a := by
    cases a with
    | inl j => simp
    | inr a => simp [a.property]
  right_inv a := by rcases a with ⟨l, j⟩; by_cases h : l = i <;> simp_all

private noncomputable def blockCoordinates [DecidableEq ι] (i : ι) :
    MvPolynomial (ι × Fin d) R ≃ₐ[R] MvPolynomial (Fin d) (MvPolynomial (OffBlock i d) R) :=
  (renameEquiv R (blockIndexEquiv i).symm).trans (sumAlgEquiv R _ _)

private theorem blockCoordinates_X_same [DecidableEq ι] (i : ι) (j : Fin d) :
    blockCoordinates i (X (i, j) : MvPolynomial (ι × Fin d) R) = X j := by
  simp [blockCoordinates, blockIndexEquiv]

private theorem blockCoordinates_X_other [DecidableEq ι] (i : ι) (a : OffBlock i d) :
    blockCoordinates i (X a.val : MvPolynomial (ι × Fin d) R) = C (X a) := by
  simp [blockCoordinates, blockIndexEquiv, a.property]

/-- The `n`th elementary symmetric polynomial of the `i`th block. -/
noncomputable def blockESymm (i : ι) (n : ℕ) : MvPolynomial (ι × Fin d) R :=
  rename (fun j : Fin d ↦ (i, j)) (esymm (Fin d) R n)

private theorem blockCoordinates_esymm [DecidableEq ι] (i : ι) (n : ℕ) :
    blockCoordinates i (blockESymm i n : MvPolynomial (ι × Fin d) R) =
      esymm (Fin d) (MvPolynomial (OffBlock i d) R) n := by
  simp only [blockESymm, esymm, map_sum, map_prod, rename_X, blockCoordinates_X_same]

/-- Apply a permutation to one block of variables, leaving the others unchanged. -/
def blockPerm [DecidableEq ι] (i : ι) (p : Equiv.Perm (Fin d)) : Equiv.Perm (ι × Fin d) :=
  (blockIndexEquiv i).symm.trans ((Equiv.sumCongr p (Equiv.refl _)).trans (blockIndexEquiv i))

@[simp] theorem blockPerm_same [DecidableEq ι] (i : ι) (p : Equiv.Perm (Fin d)) (j : Fin d) :
    blockPerm i p (i, j) = (i, p j) := by simp [blockPerm, blockIndexEquiv]

@[simp] theorem blockPerm_other [DecidableEq ι] {i : ι} (p : Equiv.Perm (Fin d))
    {a : ι × Fin d} (ha : a.1 ≠ i) : blockPerm i p a = a := by
  simp [blockPerm, blockIndexEquiv, ha]

private theorem blockCoordinates_rename [DecidableEq ι] (i : ι) (p : Equiv.Perm (Fin d))
    (F : MvPolynomial (ι × Fin d) R) :
    blockCoordinates i (rename (blockPerm i p) F) = rename p (blockCoordinates i F) := by
  let e := blockCoordinates (d := d) (R := R) i
  have h : e.toAlgHom.comp (rename (blockPerm i p)) =
      ((rename (R := MvPolynomial (OffBlock i d) R) p).restrictScalars R).comp e.toAlgHom := by
    ext ⟨l, j⟩
    by_cases h : l = i
    · subst l
      simp [e, blockCoordinates_X_same]
    · simp [e, h, blockCoordinates_X_other i (⟨(l,j), h⟩ : OffBlock i d)]
  exact DFunLike.congr_fun h F

private noncomputable def blockSubst [DecidableEq ι] (i : ι) :
    MvPolynomial (ι × Fin d) R →ₐ[R] MvPolynomial (ι × Fin d) R :=
  aeval fun a ↦ if a.1 = i then blockESymm i (a.2.val + 1) else X a

private theorem blockCoordinates_subst [DecidableEq ι] (i : ι) (F : MvPolynomial (ι × Fin d) R) :
    blockCoordinates i (blockSubst i F) =
      (esymmAlgHom (Fin d) (MvPolynomial (OffBlock i d) R) d (blockCoordinates i F)).val := by
  let e := blockCoordinates (d := d) (R := R) i
  let S := MvPolynomial (OffBlock i d) R
  let es : MvPolynomial (Fin d) S →ₐ[S] MvPolynomial (Fin d) S :=
    (symmetricSubalgebra (Fin d) S).val.comp (esymmAlgHom (Fin d) S d)
  have h : e.toAlgHom.comp (blockSubst i) = (es.restrictScalars R).comp e.toAlgHom := by
    ext ⟨l, j⟩
    by_cases h : l = i
    · subst l
      simp [es, e, blockSubst, esymmAlgHom, blockCoordinates_X_same, blockCoordinates_esymm]
      rfl
    · have hX := blockCoordinates_X_other (R := R) i (⟨(l,j), h⟩ : OffBlock i d)
      simp [es, e, blockSubst, h, hX, esymmAlgHom]
  exact DFunLike.congr_fun h F

private theorem blockSubst_injective [DecidableEq ι] (i : ι) :
    Function.Injective (blockSubst (R := R) (d := d) i) := by
  intro F G h
  apply (blockCoordinates i).injective
  apply esymmAlgHom_fin_injective _ (Nat.le_refl d)
  apply Subtype.ext
  simpa only [blockCoordinates_subst] using congrArg (blockCoordinates i) h

private theorem exists_blockSubst_eq [DecidableEq ι] (i : ι) {F : MvPolynomial (ι × Fin d) R}
    (hF : ∀ p : Equiv.Perm (Fin d), rename (blockPerm i p) F = F) : ∃ G, blockSubst i G = F := by
  let e := blockCoordinates (d := d) (R := R) i
  have hsymm : (e F).IsSymmetric := by
    intro p
    rw [← blockCoordinates_rename, hF]
  obtain ⟨G, hG⟩ := (esymmAlgHom_fin_bijective (MvPolynomial (OffBlock i d) R) d).2 ⟨e F, hsymm⟩
  refine ⟨e.symm G, e.injective ?_⟩
  change blockCoordinates i (blockSubst i (e.symm G)) = _
  rw [blockCoordinates_subst]
  simpa only [show blockCoordinates i (e.symm G) = G from e.apply_symm_apply G] using
    congrArg Subtype.val hG

private theorem blockSubst_relabel_comm [DecidableEq ι] {i l : ι} (hil : i ≠ l)
    (p : Equiv.Perm (Fin d)) (F : MvPolynomial (ι × Fin d) R) :
    blockSubst i (rename (blockPerm l p) F) = rename (blockPerm l p) (blockSubst i F) := by
  have h : (blockSubst i).comp (rename (blockPerm l p)) =
      (rename (R := R) (blockPerm l p)).comp (blockSubst i) := by
    ext ⟨m, j⟩
    by_cases hmi : m = i
    · subst m
      simp [blockSubst, hil, blockESymm, ← AlgHom.comp_apply, rename_comp_rename, Function.comp_def]
    by_cases hml : m = l
    · subst m
      simp [blockSubst, Ne.symm hil]
    · simp [blockSubst, hmi, hml]
  exact DFunLike.congr_fun h F

private noncomputable def blocksSubst [DecidableEq ι] (s : Finset ι) :
    MvPolynomial (ι × Fin d) R →ₐ[R] MvPolynomial (ι × Fin d) R :=
  aeval fun a ↦ if a.1 ∈ s then blockESymm a.1 (a.2.val + 1) else X a

private theorem blocksSubst_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) :
    blocksSubst (R := R) (d := d) (insert i s) = (blockSubst i).comp (blocksSubst s) := by
  ext ⟨l, j⟩
  by_cases hli : l = i
  · subst l; simp [blocksSubst, blockSubst, hi]
  by_cases hls : l ∈ s
  · simp [blocksSubst, hls, blockSubst, blockESymm, esymm, map_sum, map_prod, hli]
  · simp [blocksSubst, blockSubst, hls, hli]

private theorem blocksSubst_empty [DecidableEq ι] :
    blocksSubst (R := R) (d := d) (∅ : Finset ι) = AlgHom.id R _ := by
  ext a; simp [blocksSubst]

private theorem blocksSubst_injective [DecidableEq ι] (s : Finset ι) :
    Function.Injective (blocksSubst (R := R) (d := d) s) := by
  induction s using Finset.induction_on with
  | empty => rw [blocksSubst_empty]; exact Function.injective_id
  | insert i s hi ih => rw [blocksSubst_insert hi]; exact (blockSubst_injective i).comp ih

private theorem exists_blocksSubst_eq [DecidableEq ι] (s : Finset ι)
    {F : MvPolynomial (ι × Fin d) R}
    (hF : ∀ i ∈ s, ∀ p : Equiv.Perm (Fin d), rename (blockPerm i p) F = F) :
    ∃ G, blocksSubst s G = F := by
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨F, by rw [blocksSubst_empty]; rfl⟩
  | insert i s hi ih =>
    obtain ⟨G, hG⟩ := exists_blockSubst_eq i (hF i (mem_insert_self _ _))
    have hsymm (l : ι) (hl : l ∈ s) (p : Equiv.Perm (Fin d)) : rename (blockPerm l p) G = G := by
      have hil : i ≠ l := fun h ↦ hi (h ▸ hl)
      apply blockSubst_injective i
      rw [blockSubst_relabel_comm hil, hG, hF l (mem_insert_of_mem hl)]
    obtain ⟨H, hH⟩ := ih hsymm
    exact ⟨H, by rw [blocksSubst_insert hi, AlgHom.comp_apply, hH, hG]⟩

/-- Substitute the elementary symmetric polynomials in every block simultaneously. -/
noncomputable def esymmBlocks : MvPolynomial (ι × Fin d) R →ₐ[R] MvPolynomial (ι × Fin d) R :=
  aeval fun a ↦ blockESymm a.1 (a.2.val + 1)

private theorem blocksSubst_univ [Fintype ι] [DecidableEq ι] :
    blocksSubst (R := R) (d := d) (univ : Finset ι) = esymmBlocks := by
  ext a; simp [blocksSubst, esymmBlocks]

theorem esymmBlocks_injective [Fintype ι] : Function.Injective (esymmBlocks (ι := ι) (R := R) (d := d)) := by
  classical
  rw [← blocksSubst_univ]; exact blocksSubst_injective univ

theorem exists_esymmBlocks_eq [Fintype ι] [DecidableEq ι] {F : MvPolynomial (ι × Fin d) R}
    (hF : ∀ i : ι, ∀ p : Equiv.Perm (Fin d), rename (blockPerm i p) F = F) :
    ∃ G, esymmBlocks G = F := by
  rw [← blocksSubst_univ]; exact exists_blocksSubst_eq univ (fun i _ ↦ hF i)

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipWeighted.lean

/-! # Weighted substitution in the formal resolvent

Injective substitution of homogeneous expressions reflects the grading, and
substitution of polynomials of bounded degree turns the weighted grade into an
ordinary univariate degree bound.
-/

namespace Conjectures.AsgarliGhiocaYip

open MvPolynomial Finset

variable {σ τ R : Type*} [CommRing R]
variable {w : σ → ℕ} {u : τ → ℕ}

private theorem isWeightedHomogeneous_aeval_monomial
    {g : σ → MvPolynomial τ R} (hg : ∀ i, (g i).IsWeightedHomogeneous u (w i))
    (m : σ →₀ ℕ) (r : R) : (aeval g (monomial m r)).IsWeightedHomogeneous u (Finsupp.weight w m) := by
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum]
  apply IsWeightedHomogeneous.C_mul
  apply IsWeightedHomogeneous.prod
  exact fun i _ ↦ (hg i).pow (m i)

private theorem component_aeval_comm {g : σ → MvPolynomial τ R}
    (hg : ∀ i, (g i).IsWeightedHomogeneous u (w i)) (n : ℕ) (P : MvPolynomial σ R) :
    weightedHomogeneousComponent u n (aeval g P) = aeval g (weightedHomogeneousComponent w n P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m r =>
    have h := isWeightedHomogeneous_aeval_monomial hg m r
    have hm := isWeightedHomogeneous_monomial (R := R) w m r rfl
    by_cases hn : n = Finsupp.weight w m
    · subst n; rw [h.weightedHomogeneousComponent_same, hm.weightedHomogeneousComponent_same]
    · rw [h.weightedHomogeneousComponent_ne n hn, hm.weightedHomogeneousComponent_ne n hn, map_zero]

theorem isWeightedHomogeneous_of_injective_aeval {g : σ → MvPolynomial τ R}
    (hg : ∀ i, (g i).IsWeightedHomogeneous u (w i)) (hi : Function.Injective (aeval (R := R) g))
    {P : MvPolynomial σ R} {n : ℕ} (hP : (aeval g P).IsWeightedHomogeneous u n) :
    P.IsWeightedHomogeneous w n := by
  have h : weightedHomogeneousComponent w n P = P := hi (by
    rw [← component_aeval_comm hg, hP.weightedHomogeneousComponent_same])
  rw [← h]
  exact weightedHomogeneousComponent_isWeightedHomogeneous n P

theorem natDegree_aeval_le_of_weightedHomogeneous {g : σ → Polynomial R}
    (hg : ∀ i, (g i).natDegree ≤ w i) {P : MvPolynomial σ R} {n : ℕ}
    (hP : P.IsWeightedHomogeneous w n) : (aeval g P).natDegree ≤ n := by
  classical
  nth_rw 1 [P.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  have hw : Finsupp.weight w m = n := hP (mem_support_iff.mp hm)
  rw [← hw, aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  exact sum_le_sum (fun i _ ↦ Polynomial.natDegree_pow_le_of_le _ (hg i))

/-- The elementary symmetric polynomial of a single block has the ordinary
homogeneous degree given by its index. -/
theorem isWeightedHomogeneous_block_esymm {ι : Type*} {d : ℕ} (i : ι) (n : ℕ) :
    (rename (fun j : Fin d ↦ (i, j)) (esymm (Fin d) R n)).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) n := by
  classical
  simp only [esymm, map_sum, map_prod, rename_X]
  apply IsWeightedHomogeneous.sum
  intro t ht
  rw [← (show (∑ _j ∈ t, (1 : ℕ)) = n by simpa using (mem_powersetCard.mp ht).2)]
  apply IsWeightedHomogeneous.prod
  exact fun j _ ↦ isWeightedHomogeneous_X R _ (i, j)

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipUniversalResolvent.lean

/-! # The formal polynomial of all ordering values

The products here are performed before specialization, in polynomial rings on
formal variables. The weights on columns of the symmetric-coefficient arrays
are `1, …, d` in each block.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset
open scoped Classical

variable {R : Type*} [CommRing R] {k d : ℕ}

private abbrev Variables (k d : ℕ) := Fin k × Fin d

/-- A linear separator with coefficients in the base field. -/
def linearOrderingValue (w : Fin k → Fin d → R) (v : Fin k → Fin d → R)
    (π : LabelPermutations k d) : R := ∑ i, ∑ j, w i j * v i (π i j)

private noncomputable def universalValue (w : Fin k → Fin d → R) (π : LabelPermutations k d) :
    MvPolynomial (Variables k d) R :=
  ∑ i, ∑ j, MvPolynomial.C (w i j) * MvPolynomial.X (i, π i j)

/-- A polynomial in `Z` with independent indeterminates for the enumerated roots. -/
noncomputable def universalOrderingResolvent (w : Fin k → Fin d → R) :
    Polynomial (MvPolynomial (Variables k d) R) :=
  ∏ π : LabelPermutations k d, (Polynomial.X - Polynomial.C (universalValue w π))

private theorem universalOrderingResolvent_relabel (w : Fin k → Fin d → R) (τ : LabelPermutations k d) :
    (universalOrderingResolvent w).map
      (MvPolynomial.rename (fun a : Variables k d ↦ (a.1, τ a.1 a.2))).toRingHom =
        universalOrderingResolvent w := by
  let f := MvPolynomial.rename (R := R) (fun a : Variables k d ↦ (a.1, τ a.1 a.2))
  have h (π : LabelPermutations k d) : f.toRingHom (universalValue w π) = universalValue w (τ * π) := by
    simp [f, universalValue, map_sum, map_mul, Pi.mul_apply, Equiv.Perm.mul_apply]
  change (universalOrderingResolvent w).map f.toRingHom = _
  simp only [universalOrderingResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, h]
  exact Equiv.prod_comp (Equiv.mulLeft τ)
    (fun π : LabelPermutations k d ↦ Polynomial.X - Polynomial.C (universalValue w π))

private theorem universalOrderingResolvent_block (w : Fin k → Fin d → R)
    (i : Fin k) (p : Equiv.Perm (Fin d)) :
    (universalOrderingResolvent w).map (MvPolynomial.rename (blockPerm i p)).toRingHom =
      universalOrderingResolvent w := by
  let τ : LabelPermutations k d := Function.update (fun _ ↦ Equiv.refl _) i p
  have h : (fun a : Variables k d ↦ (a.1, τ a.1 a.2)) = blockPerm i p := by
    funext a
    rcases a with ⟨l, j⟩
    by_cases hli : l = i
    · subst l; simp [τ]
    · simp [τ, hli, Function.update_of_ne]
  rw [← h]
  exact universalOrderingResolvent_relabel w τ

private theorem exists_coefficientResolvent (w : Fin k → Fin d → R) :
    ∃ Q : Polynomial (MvPolynomial (Variables k d) R),
      Q.map (esymmBlocks.toRingHom) = universalOrderingResolvent w := by
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro j
  change ∃ _, _
  apply exists_esymmBlocks_eq
  intro i p
  change (MvPolynomial.rename (blockPerm i p)).toRingHom ((universalOrderingResolvent w).coeff j) = _
  rw [← Polynomial.coeff_map, universalOrderingResolvent_block]

/-- The unique polynomial in elementary symmetric coefficients that gives the
universal resolvent under the block substitutions. -/
noncomputable def coefficientResolvent (w : Fin k → Fin d → R) :
    Polynomial (MvPolynomial (Variables k d) R) := Classical.choose (exists_coefficientResolvent w)

theorem coefficientResolvent_map (w : Fin k → Fin d → R) :
    (coefficientResolvent w).map (esymmBlocks.toRingHom) = universalOrderingResolvent w :=
  Classical.choose_spec (exists_coefficientResolvent w)

theorem coefficientResolvent_monic [Nontrivial R] (w : Fin k → Fin d → R) :
    (coefficientResolvent w).Monic := by
  apply Polynomial.monic_of_injective (f := esymmBlocks.toRingHom) esymmBlocks_injective
  rw [coefficientResolvent_map]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem natDegree_coefficientResolvent [Nontrivial R] (w : Fin k → Fin d → R) :
    (coefficientResolvent w).natDegree = d.factorial ^ k := by
  rw [← (coefficientResolvent_monic w).natDegree_map esymmBlocks.toRingHom,
    coefficientResolvent_map, universalOrderingResolvent,
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_univ, card_labelPermutations]

private theorem universalValue_homogeneous (w : Fin k → Fin d → R) (π : LabelPermutations k d) :
    (universalValue w π).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) 1 := by
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro i _; apply MvPolynomial.IsWeightedHomogeneous.sum
  intro j _
  exact (MvPolynomial.isWeightedHomogeneous_X R (fun _ ↦ (1 : ℕ)) (i, π i j)).C_mul (w i j)

private theorem coeff_prod_sub_linear_homogeneous [Nontrivial R] {ι ξ : Type*}
    (v : ι → MvPolynomial ξ R) (hv : ∀ i, (v i).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) 1)
    (s : Finset ι) (j : ℕ) :
    ((∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))).coeff j).IsWeightedHomogeneous
      (fun _ ↦ (1 : ℕ)) (s.card - j) := by
  let V := MvPolynomial ξ R
  let A (π : ι) : Polynomial V := Polynomial.X - Polynomial.C (v π)
  have hA (π : ι) (j : ℕ) :
      ((A π).coeff j).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (1 - j) := by
    rcases j with _ | j
    · simp only [A, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
      exact (hv π).neg
    · by_cases hj : j = 0
      · subst j
        simpa [A] using MvPolynomial.isWeightedHomogeneous_one R (fun _ : ξ ↦ (1 : ℕ))
      · simpa [A, Polynomial.coeff_X, hj] using
          MvPolynomial.isWeightedHomogeneous_zero R (fun _ : ξ ↦ (1 : ℕ)) (1 - (j + 1))
  change ((∏ π ∈ s, A π).coeff j).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ)) (s.card - j)
  induction s using Finset.induction_on generalizing j with
  | empty =>
    by_cases hj : j = 0
    · subst j; simpa using MvPolynomial.isWeightedHomogeneous_one R (fun _ : ξ ↦ (1 : ℕ))
    · simpa [Polynomial.coeff_one, hj] using
        MvPolynomial.isWeightedHomogeneous_zero R (fun _ : ξ ↦ (1 : ℕ)) 0
  | insert p s hp ih =>
    rw [prod_insert hp, card_insert_of_notMem hp, Polynomial.coeff_mul]
    apply MvPolynomial.IsWeightedHomogeneous.sum
    rintro ⟨i, m⟩ hm
    have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    by_cases hi : i ≤ 1
    · by_cases hj : m ≤ s.card
      · exact (show 1 - i + (s.card - m) = s.card + 1 - j by omega) ▸ (hA p i).mul (ih m)
      · have hz : (∏ π ∈ s, A π).coeff m = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          exact (le_of_eq (Polynomial.natDegree_finsetProd_X_sub_C_eq_card s _)).trans_lt (by omega)
        rw [hz, mul_zero]
        exact MvPolynomial.isWeightedHomogeneous_zero R _ _
    · have hz : (A p).coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        exact (Polynomial.natDegree_X_sub_C_le _).trans_lt (by omega)
      rw [hz, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_zero R _ _

private theorem coeff_universalOrderingResolvent_homogeneous [Nontrivial R]
    (w : Fin k → Fin d → R) (l : ℕ) :
    ((universalOrderingResolvent w).coeff l).IsWeightedHomogeneous (fun _ ↦ (1 : ℕ))
      (d.factorial ^ k - l) := by
  simpa only [universalOrderingResolvent, card_univ, card_labelPermutations] using
    coeff_prod_sub_linear_homogeneous (universalValue w) (universalValue_homogeneous w) univ l

theorem coeff_coefficientResolvent_weighted [Nontrivial R] (w : Fin k → Fin d → R) (j : ℕ) :
    ((coefficientResolvent w).coeff j).IsWeightedHomogeneous (fun a ↦ a.2.val + 1)
      (d.factorial ^ k - j) := by
  apply isWeightedHomogeneous_of_injective_aeval
    (g := fun a : Variables k d ↦ blockESymm a.1 (a.2.val + 1))
    (fun a ↦ isWeightedHomogeneous_block_esymm a.1 (a.2.val + 1)) esymmBlocks_injective
  change (esymmBlocks.toRingHom ((coefficientResolvent w).coeff j)).IsWeightedHomogeneous _ _
  rw [← Polynomial.coeff_map (f := esymmBlocks.toRingHom), coefficientResolvent_map]
  exact coeff_universalOrderingResolvent_homogeneous w j

private theorem universalOrderingResolvent_relabel_weights (w : Fin k → Fin d → R)
    (σ : Equiv.Perm (Fin d)) :
    universalOrderingResolvent (fun i j ↦ w i (σ j)) = universalOrderingResolvent w := by
  let τ : LabelPermutations k d := fun _ ↦ σ.symm
  have h (π : LabelPermutations k d) :
      universalValue (fun i j ↦ w i (σ j)) π = universalValue w (π * τ) := by
    unfold universalValue
    apply sum_congr rfl
    intro i _
    simpa only [Pi.mul_apply, Equiv.Perm.mul_apply, τ, Equiv.symm_apply_apply] using
      Equiv.sum_comp σ (fun j ↦ MvPolynomial.C (w i j) * MvPolynomial.X (i, π i (σ.symm j)))
  simp only [universalOrderingResolvent, h]
  exact Equiv.prod_comp (Equiv.mulRight τ)
    (fun π : LabelPermutations k d ↦ Polynomial.X - Polynomial.C (universalValue w π))

theorem coefficientResolvent_relabel_weights (w : Fin k → Fin d → R) (σ : Equiv.Perm (Fin d)) :
    coefficientResolvent (fun i j ↦ w i (σ j)) = coefficientResolvent w := by
  apply Polynomial.map_injective _ esymmBlocks_injective
  simp only [coefficientResolvent_map, universalOrderingResolvent_relabel_weights]

theorem coefficientResolvent_map_scalars {S : Type*} [CommRing S] (f : R →+* S)
    (w : Fin k → Fin d → R) :
    (coefficientResolvent w).map (MvPolynomial.map f) = coefficientResolvent (fun i j ↦ f (w i j)) := by
  let m := MvPolynomial.map (σ := Variables k d) f
  have hc : esymmBlocks.toRingHom.comp m = m.comp esymmBlocks.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [m, esymmBlocks]
    · intro x
      simp [m, esymmBlocks, blockESymm, MvPolynomial.esymm, map_sum, map_prod]
  apply Polynomial.map_injective _ esymmBlocks_injective
  rw [coefficientResolvent_map, Polynomial.map_map, hc, ← Polynomial.map_map, coefficientResolvent_map]
  simp only [universalOrderingResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [universalValue, m, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private theorem eval_comp_esymmBlocks {S : Type*} [CommRing S] (f : R →+* S)
    (v : Fin k → Fin d → S) :
    (MvPolynomial.eval₂Hom f (fun a : Variables k d ↦ v a.1 a.2)).comp esymmBlocks.toRingHom =
      MvPolynomial.eval₂Hom f (fun a ↦ ((univ : Finset (Fin d)).val.map (v a.1)).esymm (a.2.val + 1)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [esymmBlocks]
  · rintro ⟨i, j⟩
    simp only [esymmBlocks, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X, blockESymm, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.rename_X,
      MvPolynomial.eval₂Hom_X']
    exact (Finset.esymm_map_val _ _ _).symm

/-- Specialization after substituting elementary symmetric values is exactly the
product of the linear forms on the permuted root arrays. -/
theorem coefficientResolvent_eval_of_roots {S : Type*} [CommRing S] (f : R →+* S)
    (w : Fin k → Fin d → R) (v : Fin k → Fin d → S) :
    (coefficientResolvent w).map (MvPolynomial.eval₂Hom f (fun a ↦
      ((univ : Finset (Fin d)).val.map (v a.1)).esymm (a.2.val + 1))) =
    ∏ π : LabelPermutations k d,
      (Polynomial.X - Polynomial.C (∑ i, ∑ j, f (w i j) * v i (π i j))) := by
  rw [← eval_comp_esymmBlocks f v, ← Polynomial.map_map, coefficientResolvent_map]
  simp only [universalOrderingResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [universalValue, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']

/-! ## Interpolation of right translations of the labels -/

private noncomputable def universalTwist (w : Fin k → Fin d → R) (τ : LabelPermutations k d) :
    Polynomial (MvPolynomial (Variables k d) R) :=
  ∑ π : LabelPermutations k d, Polynomial.C (universalValue w (π * τ)) *
    ∏ π' ∈ univ.erase π, (Polynomial.X - Polynomial.C (universalValue w π'))

private theorem universalTwist_relabel (w : Fin k → Fin d → R) (τ γ : LabelPermutations k d) :
    (universalTwist w τ).map
      (MvPolynomial.rename (fun a : Variables k d ↦ (a.1, γ a.1 a.2))).toRingHom =
        universalTwist w τ := by
  let e := Equiv.mulLeft γ
  let f := MvPolynomial.rename (R := R) (fun a : Variables k d ↦ (a.1, γ a.1 a.2))
  have h (π : LabelPermutations k d) : f.toRingHom (universalValue w π) = universalValue w (e π) := by
    simp [f, universalValue, map_sum, map_mul, e, Pi.mul_apply, Equiv.Perm.mul_apply]
  have hprod (π : LabelPermutations k d) :
      (∏ π' ∈ univ.erase π, (Polynomial.X - Polynomial.C (universalValue w (e π')))) =
        ∏ π' ∈ univ.erase (e π), (Polynomial.X - Polynomial.C (universalValue w π')) := by
    apply Finset.prod_equiv e
    · intro π'; simp
    · intros; rfl
  change (universalTwist w τ).map f.toRingHom = _
  simp only [universalTwist, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, h, hprod]
  have hmul (π : LabelPermutations k d) : e (π * τ) = e π * τ := mul_assoc .. |>.symm
  simp only [hmul]
  exact Equiv.sum_comp e (fun π : LabelPermutations k d ↦ Polynomial.C (universalValue w (π * τ)) *
    ∏ π' ∈ univ.erase π, (Polynomial.X - Polynomial.C (universalValue w π')))

private theorem exists_coefficientTwist (w : Fin k → Fin d → R) (τ : LabelPermutations k d) :
    ∃ Q : Polynomial (MvPolynomial (Variables k d) R),
      Q.map (esymmBlocks.toRingHom) = universalTwist w τ := by
  apply (Polynomial.mem_lifts _).mp
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro j
  change ∃ _, _
  apply exists_esymmBlocks_eq
  intro i p
  let γ : LabelPermutations k d := Function.update (fun _ ↦ Equiv.refl _) i p
  have h : (fun a : Variables k d ↦ (a.1, γ a.1 a.2)) = blockPerm i p := by
    funext a
    rcases a with ⟨l, j⟩
    by_cases hli : l = i
    · subst l; simp [γ]
    · simp [γ, hli, Function.update_of_ne]
  change (MvPolynomial.rename (blockPerm i p)).toRingHom ((universalTwist w τ).coeff j) = _
  rw [← Polynomial.coeff_map, ← h, universalTwist_relabel]

/-- The interpolation numerator for an ordering translated on the right by `τ`.
Its denominator at any root of the resolvent is the ordinate derivative. -/
noncomputable def coefficientTwist (w : Fin k → Fin d → R) (τ : LabelPermutations k d) :
    Polynomial (MvPolynomial (Variables k d) R) := Classical.choose (exists_coefficientTwist w τ)

private theorem coefficientTwist_map (w : Fin k → Fin d → R) (τ : LabelPermutations k d) :
    (coefficientTwist w τ).map (esymmBlocks.toRingHom) = universalTwist w τ :=
  Classical.choose_spec (exists_coefficientTwist w τ)

theorem natDegree_coefficientTwist_le [Nontrivial R] (w : Fin k → Fin d → R) (τ : LabelPermutations k d) :
    (coefficientTwist w τ).natDegree ≤ d.factorial ^ k - 1 := by
  have hdeg := Polynomial.natDegree_map_eq_of_injective (f := esymmBlocks.toRingHom)
    esymmBlocks_injective (coefficientTwist w τ)
  rw [← hdeg, coefficientTwist_map, universalTwist]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro π _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, card_erase_of_mem (mem_univ π),
    card_univ, card_labelPermutations]

theorem coeff_coefficientTwist_weighted [Nontrivial R] (w : Fin k → Fin d → R)
    (τ : LabelPermutations k d) (j : ℕ) :
    ((coefficientTwist w τ).coeff j).IsWeightedHomogeneous (fun a ↦ a.2.val + 1)
      (d.factorial ^ k - j) := by
  apply isWeightedHomogeneous_of_injective_aeval
    (g := fun a : Variables k d ↦ blockESymm a.1 (a.2.val + 1))
    (fun a ↦ isWeightedHomogeneous_block_esymm a.1 (a.2.val + 1)) esymmBlocks_injective
  change (esymmBlocks.toRingHom ((coefficientTwist w τ).coeff j)).IsWeightedHomogeneous _ _
  rw [← Polynomial.coeff_map (f := esymmBlocks.toRingHom), coefficientTwist_map, universalTwist,
    Polynomial.finsetSum_coeff]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro π _
  rw [Polynomial.coeff_C_mul]
  let s := (univ : Finset (LabelPermutations k d)).erase π
  have hs : s.card + 1 = d.factorial ^ k := by
    have hn : 0 < d.factorial ^ k := by positivity
    simp only [s, card_erase_of_mem (mem_univ π), card_univ, card_labelPermutations,
      Nat.sub_add_cancel hn]
  by_cases hj : j ≤ s.card
  · have h := (universalValue_homogeneous w (π * τ)).mul
      (coeff_prod_sub_linear_homogeneous (universalValue w) (universalValue_homogeneous w) s j)
    simpa only [show 1 + (s.card - j) = d.factorial ^ k - j by omega] using h
  · have hz : (∏ π' ∈ s, (Polynomial.X - Polynomial.C (universalValue w π'))).coeff j = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
      omega
    rw [show (univ : Finset (LabelPermutations k d)).erase π = s from rfl, hz, mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero R _ _

theorem coefficientTwist_eval_of_roots {S : Type*} [CommRing S] (f : R →+* S)
    (w : Fin k → Fin d → R) (v : Fin k → Fin d → S) (τ : LabelPermutations k d) :
    (coefficientTwist w τ).map (MvPolynomial.eval₂Hom f (fun a ↦
      ((univ : Finset (Fin d)).val.map (v a.1)).esymm (a.2.val + 1))) =
    ∑ π : LabelPermutations k d, Polynomial.C (linearOrderingValue (fun i j ↦ f (w i j)) v (π * τ)) *
      ∏ π' ∈ univ.erase π, (Polynomial.X - Polynomial.C (linearOrderingValue (fun i j ↦ f (w i j)) v π')) := by
  rw [← eval_comp_esymmBlocks f v, ← Polynomial.map_map, coefficientTwist_map]
  simp only [universalTwist, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]
  simp only [universalValue, linearOrderingValue, map_sum, map_mul, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X']

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipTwistFibers.lean

/-! # From a twist equation to a counted ordering -/

namespace Conjectures.AsgarliGhiocaYip

open Polynomial Finset
open scoped Classical

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {k d : ℕ}

theorem injective_array_of_linearValue {w v : Fin k → Fin d → E}
    (h : Function.Injective (linearOrderingValue w v)) (i : Fin k) : Function.Injective (v i) := by
  classical
  intro a b hab
  let e : LabelPermutations k d := 1
  let p : LabelPermutations k d := Function.update e i (Equiv.swap a b)
  have hp : linearOrderingValue w v p = linearOrderingValue w v e := by
    unfold linearOrderingValue
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro j _
    by_cases hli : l = i
    · subst l
      simp only [p, Function.update_self, e, Pi.one_apply, Equiv.Perm.one_apply]
      by_cases haj : j = a
      · subst j; simp [hab]
      by_cases hbj : j = b
      · subst j; simp [hab]
      · rw [Equiv.swap_apply_of_ne_of_ne haj hbj]
    · simp [p, Function.update_of_ne hli]
  have he := congrArg (fun q : LabelPermutations k d ↦ q i a) (h hp)
  simpa [p, e] using he.symm

variable [Fintype K] [Algebra.IsAlgebraic K E]

/-- Equip a distinct root enumeration with its root-set codomain. -/
noncomputable def enumerationEquiv {p : K[X]} (v : Fin d → E)
    (hi : Function.Injective v) (hr : Set.range v = p.rootSet E) : Fin d ≃ p.rootSet E :=
  Equiv.ofBijective (fun j ↦ ⟨v j, by rw [← hr]; exact Set.mem_range_self j⟩) (by
    constructor
    · intro a b h; exact hi (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Set.range v := by rw [hr]; exact x.property
      obtain ⟨j, hj⟩ := hx
      exact ⟨j, Subtype.ext hj⟩)

omit [Fintype K] [Algebra.IsAlgebraic K E] in
@[simp] theorem enumerationEquiv_val {p : K[X]} (v : Fin d → E)
    (hi : Function.Injective v) (hr : Set.range v = p.rootSet E) (j : Fin d) :
    (enumerationEquiv v hi hr j).val = v j := rfl

/-- Frobenius on the labels of a geometric root set. -/
noncomputable def labelFrobenius {p : K[X]} (e : Fin d ≃ p.rootSet E) : Equiv.Perm (Fin d) :=
  e.trans ((rootPermutation p).trans e.symm)

theorem labelFrobenius_val {p : K[X]} (e : Fin d ≃ p.rootSet E) (j : Fin d) :
    (e (labelFrobenius e j)).val = (e j).val ^ Fintype.card K := by
  rw [show e (labelFrobenius e j) = rootPermutation p (e j) from by simp [labelFrobenius]]
  rfl

theorem frobenius_linearOrderingValue (w : Fin k → Fin d → K) (v : Fin k → Fin d → E)
    (α : LabelPermutations k d) (hα : ∀ i j, v i (α i j) = v i j ^ Fintype.card K)
    (π : LabelPermutations k d) :
    linearOrderingValue (fun i j ↦ algebraMap K E (w i j)) v (α * π) =
      (linearOrderingValue (fun i j ↦ algebraMap K E (w i j)) v π) ^ Fintype.card K := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have hφ (z : E) : φ z = z ^ Fintype.card K := rfl
  change _ = φ (linearOrderingValue (fun i j ↦ algebraMap K E (w i j)) v π)
  simp only [linearOrderingValue, map_sum, map_mul, AlgEquiv.commutes, Pi.mul_apply, Equiv.Perm.mul_apply]
  apply sum_congr rfl
  intro i _; apply sum_congr rfl; intro j _
  rw [hα, hφ]

section Ordering

variable {g : Fin k → K[X]} {p : K[X]} {u a t : K}

/-- Translate a compatible permutation of the root labels into the actual
bijections counted by `orderedPointCount`. -/
noncomputable def orderingOfCompatibleLabels (e : Fin d ≃ p.rootSet (AlgebraicClosure K))
    (b : ∀ i, Fin d ≃ (intersectionPolynomial (g i) d u a t).rootSet (AlgebraicClosure K))
    (π : LabelPermutations k d)
    (h : ∀ i, labelFrobenius (b i) * π i = π i * labelFrobenius e) : Ordering g d p u a t := by
  refine ⟨fun i ↦ e.symm.trans ((π i).trans (b i)), ?_⟩
  intro i x
  obtain ⟨j, rfl⟩ := e.surjective x
  have h' := congrArg (fun f : Equiv.Perm (Fin d) ↦ f j) (h i)
  simp only [Equiv.Perm.mul_apply] at h'
  have hroot (l : Fin d) : rootPermutation (intersectionPolynomial (g i) d u a t) (b i l) =
      b i (labelFrobenius (b i) l) := by simp [labelFrobenius]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hroot]
  exact congrArg (b i) h'.symm

theorem orderingOfCompatibleLabels_injective (e : Fin d ≃ p.rootSet (AlgebraicClosure K))
    (b : ∀ i, Fin d ≃ (intersectionPolynomial (g i) d u a t).rootSet (AlgebraicClosure K))
    {π ρ : LabelPermutations k d}
    {hπ : ∀ i, labelFrobenius (b i) * π i = π i * labelFrobenius e}
    {hρ : ∀ i, labelFrobenius (b i) * ρ i = ρ i * labelFrobenius e}
    (h : orderingOfCompatibleLabels e b π hπ = orderingOfCompatibleLabels e b ρ hρ) : π = ρ := by
  funext i; apply Equiv.ext; intro j
  apply (b i).injective
  have he := congrArg (fun r : Ordering g d p u a t ↦ r.val i (e j)) h
  simpa only [orderingOfCompatibleLabels, Equiv.trans_apply, Equiv.symm_apply_apply] using he

end Ordering

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipExceptionalFibers.lean

/-! # Bounding the exceptional fibers of a monic plane polynomial

Use the resultant with the `Z` derivative, keeping the matrix size fixed after
specialization. This matters when the leading coefficient of the derivative vanishes.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial

variable {K : Type*} [Field K]

/-- A polynomial in `T` cutting out the nonseparable fibers. -/
noncomputable def exceptionalPolynomial (P : PlanePolynomial K) : K[X] :=
  P.resultant P.derivative P.natDegree (P.natDegree - 1)

theorem separable_map_iff_exceptional {P : PlanePolynomial K} (hP : P.Monic)
    {L : Type*} [Field L] (φ : K[X] →+* L) :
    (P.map φ).Separable ↔ φ (exceptionalPolynomial P) ≠ 0 := by
  let f := P.map φ
  have hf : f.Monic := hP.map _
  have hdeg : f.natDegree = P.natDegree := hP.natDegree_map _
  have hderiv : P.derivative.map φ = f.derivative := (derivative_map ..).symm
  have hres : φ (exceptionalPolynomial P) = f.resultant f.derivative := by
    unfold exceptionalPolynomial
    rw [← resultant_map_map]
    change f.resultant (P.derivative.map φ) P.natDegree (P.natDegree - 1) = _
    rw [hderiv, ← hdeg, ← Nat.add_sub_cancel' (natDegree_derivative_le f),
      resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, hf.leadingCoeff, one_pow, one_mul]
  rw [hres, Ne, resultant_eq_zero_iff]
  simp [hf.ne_zero, Separable, f]

theorem separable_specialize_iff {P : PlanePolynomial K} (hP : P.Monic) (t : K) :
    (specialize t P).Separable ↔ (exceptionalPolynomial P).eval t ≠ 0 :=
  separable_map_iff_exceptional hP (evalRingHom t)

theorem natDegree_exceptionalPolynomial_le (P : PlanePolynomial K) {b : ℕ}
    (hb : ∀ j, (P.coeff j).natDegree ≤ b) :
    (exceptionalPolynomial P).natDegree ≤ (P.natDegree + (P.natDegree - 1)) * b := by
  classical
  have hderiv (j : ℕ) : (P.derivative.coeff j).natDegree ≤ b := by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [show ((j : K[X]) + 1) = ((j + 1 : ℕ) : K[X]) by push_cast; ring, natDegree_natCast, add_zero]
    exact hb (j + 1)
  let M := P.sylvester P.derivative P.natDegree (P.natDegree - 1)
  have hM (i j) : (M i j).natDegree ≤ b := by
    induction j using Fin.addCases with
    | left j =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> simp [hderiv]
    | right j =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> simp [hb]
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  exact (sum_le_sum (fun i _ ↦ hM (σ i) i)).trans (by simp)

section Counting

variable [Fintype K] [DecidableEq K]

/-- The affine rational points of a plane polynomial. -/
noncomputable def planePoints (F : PlanePolynomial K) : Finset (K × K) := by
  classical
  exact univ.filter fun p ↦ planeEval p.1 p.2 F = 0

/-- The points left after deleting `T = 0` and the nonseparable fibers of `P`. -/
noncomputable def regularPlanePoints (P F : PlanePolynomial K) : Finset (K × K) := by
  classical
  exact (planePoints F).filter fun p ↦ p.1 ≠ 0 ∧ (exceptionalPolynomial P).eval p.1 ≠ 0

/-- Step 4's deletion bound: at most one zero fiber, the roots of the exceptional
polynomial, and at most `F.natDegree` rational points per deleted fiber. -/
theorem card_planePoints_le_regular_add {P F : PlanePolynomial K} (hF : F.Monic)
    (hPex : exceptionalPolynomial P ≠ 0) :
    (planePoints F).card ≤ (regularPlanePoints P F).card +
      ((exceptionalPolynomial P).natDegree + 1) * F.natDegree := by
  classical
  let bad := insert 0 (exceptionalPolynomial P).roots.toFinset
  let fiber (t : K) := (specialize t F).roots.toFinset.image (Prod.mk t)
  have hbad : bad.card ≤ (exceptionalPolynomial P).natDegree + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((Multiset.toFinset_card_le _).trans (card_roots' _)) 1)
  have hf (t : K) : (fiber t).card ≤ F.natDegree := calc
    _ ≤ _ := card_image_le
    _ ≤ (specialize t F).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ = _ := hF.natDegree_map _
  have hs : planePoints F ⊆ regularPlanePoints P F ∪ bad.biUnion fiber := by
    intro p hp
    by_cases h : p.1 ≠ 0 ∧ (exceptionalPolynomial P).eval p.1 ≠ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨p.1, ?_, mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
      · rcases not_and_or.mp h with h | h
        · exact mem_insert.mpr (Or.inl (not_ne_iff.mp h))
        · exact mem_insert.mpr (Or.inr (Multiset.mem_toFinset.mpr
            ((mem_roots hPex).mpr (not_ne_iff.mp h))))
      · exact Multiset.mem_toFinset.mpr ((mem_roots (hF.map _).ne_zero).mpr (mem_filter.mp hp).2)
  calc
    _ ≤ _ := card_le_card hs
    _ ≤ (regularPlanePoints P F).card + (bad.biUnion fiber).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left
      ((card_biUnion_le_card_mul _ _ _ (fun t _ ↦ hf t)).trans (Nat.mul_le_mul_right _ hbad)) _

end Counting

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipTwistComponents.lean

/-! # Right translation on geometric components

A root of a monic irreducible factor determines divisibility over the generic
field. Clearing the interpolation denominator turns that divisibility into
an implication at every regular specialization. This gives the component
action without choosing any Galois extension that specializes at a fiber.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial
open scoped Classical

universe u

variable {E : Type u} [Field E]

/-- A factorization into distinct monic irreducible factors. -/
structure GeometricFactors (P : PlanePolynomial E) where
  set : Finset (PlanePolynomial E)
  prod_eq : ∏ F ∈ set, F = P
  monic : ∀ F ∈ set, F.Monic
  irred : ∀ F ∈ set, Irreducible F

namespace GeometricFactors

variable {P : PlanePolynomial E}

abbrev Component (M : GeometricFactors P) := ↥M.set

theorem exists_of_separable_map (hP : P.Monic) {S : Type*} [Field S] (f : E[X] →+* S)
    (hs : (P.map f).Separable) : Nonempty (GeometricFactors P) := by
  classical
  obtain ⟨s, hprod, hfac⟩ := exists_monic_irred_factorization hP
  have hn : s.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro F
    by_contra! hF
    have hmem : F ∈ s := Multiset.count_pos.mp (by omega)
    have hdvd : F * F ∣ P := by
      have hrep : Multiset.replicate 2 F ≤ s := Multiset.le_count_iff_replicate_le.mp (by omega)
      simpa only [Multiset.prod_replicate, pow_two, hprod] using Multiset.prod_dvd_prod_of_le hrep
    have hm := (hfac F hmem).1
    have hdeg := hm.natDegree_pos_of_not_isUnit (hfac F hmem).2.not_isUnit
    have hu : IsUnit (F.map f) := hs.squarefree (F.map f) (by
      simpa only [coe_mapRingHom, Polynomial.map_mul] using (map_dvd (mapRingHom f) hdvd))
    rw [← hm.natDegree_map f, (hm.map f).isUnit_iff.mp hu, natDegree_one] at hdeg
    exact (Nat.lt_irrefl 0) hdeg
  refine ⟨⟨s.toFinset, ?_, ?_, ?_⟩⟩
  · rw [prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
    change (s.map id).prod = P
    rw [Multiset.map_id, hprod]
  · exact fun F hF ↦ (hfac F (Multiset.mem_toFinset.mp hF)).1
  · exact fun F hF ↦ (hfac F (Multiset.mem_toFinset.mp hF)).2

variable (M : GeometricFactors P)

theorem dvd (F : M.Component) : F.val ∣ P :=
  (Finset.dvd_prod_of_mem (fun a ↦ a) F.property).trans (dvd_of_eq M.prod_eq)

theorem mem_of_monic_irred_dvd {F : PlanePolynomial E} (hm : F.Monic)
    (hi : Irreducible F) (hd : F ∣ P) : F ∈ M.set := by
  have hd' : F ∣ ∏ G ∈ M.set, G := M.prod_eq.symm ▸ hd
  obtain ⟨G, hG, hg⟩ := (hi.prime.dvd_finsetProd_iff (fun a ↦ a)).mp hd'
  have he : F = G := eq_of_monic_of_associated hm (M.monic G hG)
    (associated_of_dvd_dvd hg (hi.dvd_symm (M.irred G hG) hg))
  exact he.symm ▸ hG

theorem existsUnique_root_component {S : Type*} [Field S] (f : E[X] →+* S)
    (hs : (P.map f).Separable) {x : S} (hx : (P.map f).eval x = 0) :
    ∃! F : M.Component, (F.val.map f).eval x = 0 := by
  classical
  rw [← M.prod_eq, Polynomial.map_prod, eval_prod, prod_eq_zero_iff] at hx
  obtain ⟨F, hF, hxF⟩ := hx
  refine ⟨⟨F, hF⟩, hxF, ?_⟩
  intro G hxG
  by_contra hGF
  have hne : F ≠ G.val := fun he ↦ hGF (Subtype.ext he.symm)
  have hdiv : F * G.val ∣ P := by
    calc
      _ = ∏ H ∈ ({F, G.val} : Finset _), H := (Finset.prod_pair hne).symm
      _ ∣ ∏ H ∈ M.set, H := Finset.prod_dvd_prod_of_subset _ _ _ (by
        intro H hH
        simp only [mem_insert, mem_singleton] at hH
        rcases hH with rfl | rfl
        · exact hF
        · exact G.property)
      _ = _ := M.prod_eq
  have hs' : ((F.map f) * (G.val.map f)).Separable := hs.of_dvd (by
    simpa only [coe_mapRingHom, Polynomial.map_mul] using map_dvd (mapRingHom f) hdiv)
  obtain ⟨a, b, hab⟩ := hs'.isCoprime
  have he := congrArg (evalRingHom x) hab
  simp only [map_add, map_mul, coe_evalRingHom, hxF, hxG, mul_zero, add_zero, eval_one] at he
  exact zero_ne_one he

end GeometricFactors

/-- Clear the denominator of a polynomial after substituting `Z = R/B`. -/
private noncomputable def clearedSubst (F R B : PlanePolynomial E) : PlanePolynomial E :=
  ∑ j ∈ range (F.natDegree + 1), C (F.coeff j) * R^j * B^(F.natDegree - j)

private theorem eval_clearedSubst {S : Type*} [Field S] (f : E[X] →+* S)
    (F R B : PlanePolynomial E) (x y : S) (h : (R.map f).eval x = (B.map f).eval x * y) :
    ((clearedSubst F R B).map f).eval x = (B.map f).eval x ^ F.natDegree * (F.map f).eval y := by
  rw [clearedSubst, Polynomial.map_sum, eval_finsetSum,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le (p := F))), mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, eval_mul, eval_C,
    eval_pow, coeff_map, h]
  have hj' : j + (F.natDegree - j) = F.natDegree := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [mul_pow]
  calc
    _ = (F.coeff j |> f) * y^j * ((B.map f).eval x ^ j * (B.map f).eval x ^ (F.natDegree - j)) := by ring
    _ = _ := by rw [← pow_add, hj']; ring

private theorem dvd_of_generic_root {L : Type*} [Field L] [Algebra (FractionRing E[X]) L]
    {F Q : PlanePolynomial E} (hF : F.Monic) (hi : Irreducible F) {x : L}
    (hF0 : (F.map ((algebraMap (FractionRing E[X]) L).comp (algebraMap E[X] (FractionRing E[X])))).eval x = 0)
    (hQ0 : (Q.map ((algebraMap (FractionRing E[X]) L).comp (algebraMap E[X] (FractionRing E[X])))).eval x = 0) :
    F ∣ Q := by
  let η := algebraMap E[X] (FractionRing E[X])
  have hi' : Irreducible (F.map η) := (hF.irreducible_iff_irreducible_map_fraction_map).mp hi
  have hmin : F.map η = minpoly (FractionRing E[X]) x := minpoly.eq_of_irreducible_of_monic hi'
    (by simpa only [← Polynomial.map_map, eval_map_algebraMap] using hF0) (hF.map η)
  apply (hF.isPrimitive.dvd_iff_fraction_map_dvd_fraction_map (FractionRing E[X])).mpr
  change F.map η ∣ Q.map η
  rw [hmin]
  apply minpoly.dvd
  simpa only [← Polynomial.map_map, eval_map_algebraMap] using hQ0

/-- The permutation action on the components, together with the identity
that transports any specialized root along the interpolated twist. -/
structure ComponentTranslations {P : PlanePolynomial E} (M : GeometricFactors P)
    (G : Type*) [Group G] (R : G → PlanePolynomial E) (B : PlanePolynomial E) where
  act : M.Component → G → M.Component
  one : ∀ F, act F 1 = F
  mul : ∀ F g h, act F (g * h) = act (act F g) h
  transitive : ∀ F H, ∃ g, act F g = H
  transport : ∀ {S : Type u} [Field S] (f : E[X] →+* S) (F : M.Component) (g : G) (x y : S),
    (F.val.map f).eval x = 0 → (B.map f).eval x ≠ 0 →
    ((R g).map f).eval x = (B.map f).eval x * y → ((act F g).val.map f).eval y = 0

theorem componentTranslations_of_generic {P : PlanePolynomial E} (M : GeometricFactors P)
    {G : Type*} [Group G] [Fintype G] (R : G → PlanePolynomial E) (B : PlanePolynomial E)
    {L : Type u} [Field L] [IsAlgClosed L] [Algebra (FractionRing E[X]) L]
    (x : G → L)
    (hsplit : P.map ((algebraMap (FractionRing E[X]) L).comp (algebraMap E[X] (FractionRing E[X]))) =
      ∏ g : G, (X - C (x g)))
    (hsep : (P.map ((algebraMap (FractionRing E[X]) L).comp (algebraMap E[X] (FractionRing E[X])))).Separable)
    (hB : ∀ g, (B.map ((algebraMap (FractionRing E[X]) L).comp
      (algebraMap E[X] (FractionRing E[X])))).eval (x g) ≠ 0)
    (hR : ∀ g h, ((R h).map ((algebraMap (FractionRing E[X]) L).comp
      (algebraMap E[X] (FractionRing E[X])))).eval (x g) =
      (B.map ((algebraMap (FractionRing E[X]) L).comp
        (algebraMap E[X] (FractionRing E[X])))).eval (x g) * x (g * h)) :
    Nonempty (ComponentTranslations M G R B) := by
  classical
  let f := (algebraMap (FractionRing E[X]) L).comp (algebraMap E[X] (FractionRing E[X]))
  have hx (g : G) : (P.map f).eval (x g) = 0 := by
    rw [hsplit, eval_prod]
    exact prod_eq_zero (mem_univ g) (by simp)
  choose own hown huniq using fun g ↦ M.existsUnique_root_component f hsep (hx g)
  have hsurj : Function.Surjective own := by
    intro F
    have hm := M.monic F.val F.property
    have hp : 0 < (F.val.map f).natDegree := by
      rw [hm.natDegree_map]
      exact hm.natDegree_pos_of_not_isUnit (M.irred F.val F.property).not_isUnit
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (F.val.map f) (by
      rw [degree_eq_natDegree (hm.map f).ne_zero]; exact_mod_cast hp.ne')
    have hyP : (P.map f).eval y = 0 := by
      obtain ⟨Q, hQ⟩ := M.dvd F
      rw [hQ, Polynomial.map_mul, eval_mul, hy.eq_zero, zero_mul]
    rw [hsplit, eval_prod, prod_eq_zero_iff] at hyP
    obtain ⟨g, _, hg⟩ := hyP
    have hyx : y = x g := sub_eq_zero.mp (by simpa using hg)
    exact ⟨g, (huniq g F (by simpa only [← hyx] using hy.eq_zero)).symm⟩
  choose repr hrepr using hsurj
  let act (F : M.Component) (g : G) := own (repr F * g)
  have hdiv (F : M.Component) (g : G) : F.val ∣ clearedSubst (act F g).val (R g) B := by
    have hroot : (F.val.map f).eval (x (repr F)) = 0 := by
      have h := hown (repr F)
      change ((own (repr F)).val.map f).eval (x (repr F)) = 0 at h
      rwa [hrepr F] at h
    have hzero : ((clearedSubst (act F g).val (R g) B).map f).eval (x (repr F)) = 0 := by
      rw [eval_clearedSubst f (act F g).val (R g) B (x (repr F)) _ (hR (repr F) g),
        hown (repr F * g), mul_zero]
    exact dvd_of_generic_root (M.monic F.val F.property) (M.irred F.val F.property) hroot hzero
  have htransport {S : Type u} [Field S] (ψ : E[X] →+* S) (F : M.Component) (g : G) (u v : S)
      (hu : (F.val.map ψ).eval u = 0) (hb : (B.map ψ).eval u ≠ 0)
      (hr : ((R g).map ψ).eval u = (B.map ψ).eval u * v) : ((act F g).val.map ψ).eval v = 0 := by
    obtain ⟨Q, hQ⟩ := hdiv F g
    have hz : ((clearedSubst (act F g).val (R g) B).map ψ).eval u = 0 := by
      rw [hQ, Polynomial.map_mul, eval_mul, hu, zero_mul]
    rw [eval_clearedSubst ψ (act F g).val (R g) B u v hr] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hb)
  have hact (g h : G) : act (own g) h = own (g * h) :=
    huniq (g * h) _ (htransport f (own g) h (x g) (x (g * h)) (hown g) (hB g) (hR g h))
  refine ⟨⟨act, ?_, ?_, ?_, ?_⟩⟩
  · intro F
    change own (repr F * 1) = F
    rw [mul_one, hrepr]
  · intro F g h
    calc
      act F (g * h) = own (repr F * (g * h)) := rfl
      _ = own ((repr F * g) * h) := congrArg own (mul_assoc ..).symm
      _ = act (own (repr F * g)) h := (hact _ _).symm
      _ = _ := rfl
  · intro F H
    refine ⟨(repr F)⁻¹ * repr H, ?_⟩
    change own (repr F * ((repr F)⁻¹ * repr H)) = H
    rw [← mul_assoc, mul_inv_cancel, one_mul, hrepr]
  · intro S inst ψ F g x y hx hb hr
    exact htransport ψ F g x y hx hb hr

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipTwistCount.lean

/-! # Exact averaging over all twists of a transitive component action -/

namespace Conjectures.AsgarliGhiocaYip

open Finset
open scoped Classical

/-- For a transitive right action, the total number of pairs `(x,g)` sending
`x` to a prescribed target `fr x` is exactly the group order. -/
theorem card_stable_pairs {C G : Type*} [Fintype C] [Nonempty C] [DecidableEq C] [Group G] [Fintype G]
    (act : C → G → C) (hone : ∀ x, act x 1 = x)
    (hmul : ∀ x g h, act x (g * h) = act (act x g) h)
    (htrans : ∀ x y, ∃ g, act x g = y) (fr : C → C) :
    (univ.filter fun p : C × G ↦ act p.1 p.2 = fr p.1).card = Fintype.card G := by
  classical
  let fiber (x y : C) := (univ : Finset G).filter fun h ↦ act x h = y
  have hsame (x y z : C) : (fiber x y).card = (fiber x z).card := by
    obtain ⟨g, hg⟩ := htrans y z
    refine card_bij' (fun h _ ↦ h * g) (fun h _ ↦ h * g⁻¹) ?_ ?_ ?_ ?_
    · intro h hh
      have hh' := (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨mem_univ _, by rw [hmul, hh', hg]⟩
    · intro h hh
      have hh' := (mem_filter.mp hh).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [hmul, hh', ← hg, ← hmul, mul_inv_cancel, hone]
    · simp [mul_assoc]
    · simp [mul_assoc]
  have hsize (x y : C) : Fintype.card C * (fiber x y).card = Fintype.card G := by
    have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset C))
      (f := act x) (fun _ _ ↦ mem_univ _)
    change (univ : Finset G).card = ∑ z : C, (fiber x z).card at hsum
    rw [sum_const_nat (fun z _ ↦ hsame x z y), card_univ, card_univ] at hsum
    exact hsum.symm
  let x₀ : C := Classical.choice ‹Nonempty C›
  have heq (x : C) : (fiber x (fr x)).card = (fiber x₀ (fr x₀)).card :=
    Nat.eq_of_mul_eq_mul_left Fintype.card_pos ((hsize x (fr x)).trans (hsize x₀ (fr x₀)).symm)
  let s := (univ : Finset (C × G)).filter fun p ↦ act p.1 p.2 = fr p.1
  have hfiber (x : C) : (s.filter fun p ↦ p.1 = x).card = (fiber x (fr x)).card := by
    refine card_bij' (fun p _ ↦ p.2) (fun h _ ↦ (x, h)) ?_ ?_ ?_ ?_
    · intro p hp
      have hx := (mem_filter.mp hp).2
      have h := (mem_filter.mp (mem_filter.mp hp).1).2
      exact mem_filter.mpr ⟨mem_univ _, hx ▸ h⟩
    · intro h hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hh).2⟩, rfl⟩
    · intro p hp; exact Prod.ext (mem_filter.mp hp).2.symm rfl
    · intros; rfl
  calc
    s.card = ∑ x : C, (s.filter fun p ↦ p.1 = x).card :=
      card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ ↦ mem_univ _)
    _ = Fintype.card C * (fiber x₀ (fr x₀)).card := by simp [hfiber, heq]
    _ = _ := hsize x₀ (fr x₀)

/-- The exact mass identity and the upper bounds for the other stable pairs
force a lower bound for any chosen stable pair. -/
theorem half_of_twisted_mass {ι : Type*} [DecidableEq ι] (s : Finset ι) {x : ι} (hx : x ∈ s)
    (points : ι → ℕ) {N D q good : ℕ} (hN : 0 < N) (hs : s.card = N) (hND : 2 * N ≤ D)
    (hD : 4 ≤ D) (hq : D^8 ≤ q) (hgood : q ≤ good + (2 * N^2 + 1))
    (hmass : ∑ i ∈ s, points i = good * N)
    (hupper : ∀ i ∈ s, (points i : ℝ) ≤ q + 8 * (N : ℝ)^2 * Real.sqrt q) :
    q ≤ 2 * points x := by
  let e : ℝ := 8 * (N : ℝ)^2 * Real.sqrt q
  let b : ℝ := 2 * (N : ℝ)^2 + 1
  have hS := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
  have hq' : (D : ℝ)^8 ≤ q := by exact_mod_cast hq
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hND' : (2 : ℝ) * N ≤ D := by exact_mod_cast hND
  have hroot : (D : ℝ)^4 ≤ Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul, hS]
    exact hq'
  have hcube : 8 * (N : ℝ)^3 ≤ (D : ℝ)^3 := calc
    _ = (2 * (N : ℝ))^3 := by ring
    _ ≤ _ := by gcongr
  have hbig : 32 * (N : ℝ)^3 ≤ Real.sqrt q := by
    have h := mul_le_mul_of_nonneg_right hD' (show (0 : ℝ) ≤ (D : ℝ)^3 by positivity)
    nlinarith
  have he : 4 * (N : ℝ) * e ≤ q := by
    dsimp [e]
    nlinarith [mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg (q : ℝ))]
  have hsq : (1 : ℝ) ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hD5 : (24 : ℝ) ≤ (D : ℝ)^5 := by
    have h : (4 : ℝ)^5 ≤ (D : ℝ)^5 := by gcongr
    linarith
  have hb : 8 * (N : ℝ) * b ≤ q := by
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_right hsq (show (0 : ℝ) ≤ N by positivity),
      mul_le_mul_of_nonneg_right hD5 (show (0 : ℝ) ≤ (D : ℝ)^3 by positivity)]
  have hrest : (∑ i ∈ s.erase x, (points i : ℝ)) ≤ ((s.erase x).card : ℝ) * (q + e) := calc
    _ ≤ ∑ _ ∈ s.erase x, ((q : ℝ) + e) :=
      sum_le_sum (fun i hi ↦ hupper i (mem_of_mem_erase hi))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]
  have hs' : ((s.erase x).card : ℝ) + 1 = N := by
    exact_mod_cast (card_erase_add_one hx).trans hs
  have hm : (∑ i ∈ s.erase x, (points i : ℝ)) + points x = (good : ℝ) * N := by
    exact_mod_cast (sum_erase_add _ _ hx).trans hmass
  have hg : (q : ℝ) ≤ good + b := by dsimp [b]; exact_mod_cast hgood
  have hqN := mul_le_mul_of_nonneg_right hg (show (0 : ℝ) ≤ N by positivity)
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  exact_mod_cast (show (q : ℝ) ≤ 2 * points x by
    rw [show ((s.erase x).card : ℝ) = N - 1 by linarith] at hrest
    nlinarith)

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipTwistMass.lean

/-! # Lower bound from the mass of twisted points on the cover -/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial
open scoped Classical

variable {K E G : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
  [Algebra.IsAlgebraic K E] [Group G] [Fintype G]

/-- Nonzero parameters at which the resolvent is separable. -/
noncomputable def regularParameters (P : PlanePolynomial K) : Finset K :=
  (univ.erase 0).filter fun t ↦ (exceptionalPolynomial P).eval t ≠ 0

theorem mem_regularParameters {P : PlanePolynomial K} {t : K} :
    t ∈ regularParameters P ↔ t ≠ 0 ∧ (exceptionalPolynomial P).eval t ≠ 0 := by
  simp [regularParameters]

set_option maxHeartbeats 800000 in
/-- Each good root contributes to exactly one twist. The total mass and the
upper bound on each stable pair imply that the seed twist has enough points. -/
theorem half_le_twist_fibers {P : PlanePolynomial K} (hP : P.Monic) (R : G → PlanePolynomial E)
    (M : GeometricFactors (planeMap (algebraMap K E) P))
    (act : ComponentTranslations M G R (planeMap (algebraMap K E) P).derivative)
    (x : K → G → E) {τ : G}
    (hs : ∀ t, specialize (algebraMap K E t) (planeMap (algebraMap K E) P) =
      ∏ g : G, (X - C (x t g)))
    (hinterp : ∀ t g h, planeEval (algebraMap K E t) (x t g) (R h) =
      planeEval (algebraMap K E t) (x t g) (planeMap (algebraMap K E) P).derivative * x t (g * h))
    (h0 : (exceptionalPolynomial P).eval 0 ≠ 0)
    (hseed : ∃ g, x 0 (g * τ) = (x 0 g)^Fintype.card K)
    {N D : ℕ} (hN : 0 < N) (hn : Fintype.card G = N) (hdeg : P.natDegree = N)
    (hc : ∀ j, (P.coeff j).natDegree ≤ N - j)
    (estimate : ∀ (p : M.Component × G) (S : Finset (E × E)),
      (∀ z ∈ S, planeEval z.1 z.2 p.1.val = 0 ∧ planeEval z.1 z.2 p.1.val.derivative ≠ 0 ∧
        z.1^Fintype.card K = z.1 ∧
        planeEval z.1 z.2 (planeMap (algebraMap K E) P).derivative ≠ 0 ∧
        planeEval z.1 z.2 (planeMap (algebraMap K E) P).derivative * z.2^Fintype.card K =
          planeEval z.1 z.2 (R p.2)) →
      (S.card : ℝ) ≤ Fintype.card K + 8 * (N : ℝ)^2 * Real.sqrt (Fintype.card K))
    (hND : 2 * N ≤ D) (hD : 4 ≤ D) (hq : D^8 ≤ Fintype.card K) :
    Fintype.card K ≤ 2 * ∑ t ∈ regularParameters P,
      ((univ : Finset G).filter fun g ↦ x t (g * τ) = (x t g)^Fintype.card K).card := by
  classical
  let base := algebraMap K E
  let P' := planeMap base P
  let B := P'.derivative
  let q := Fintype.card K
  let evalT (t : K) := evalRingHom (base t)
  let reg (t : K) : Prop := (exceptionalPolynomial P).eval t ≠ 0
  have hsep (t : K) (ht : reg t) : (P'.map (evalT t)).Separable := by
    change (specialize (base t) (planeMap base P)).Separable
    rw [specialize_planeMap]
    exact ((separable_specialize_iff hP t).mpr ht).map
  have hroot (t : K) (g : G) : (P'.map (evalT t)).eval (x t g) = 0 := by
    change (specialize (base t) P').eval _ = _
    rw [hs, eval_prod]
    exact prod_eq_zero (mem_univ g) (by simp)
  have hinj (t : K) (ht : reg t) : Function.Injective (x t) := by
    have h := hsep t ht
    change (specialize (base t) P').Separable at h
    rw [hs] at h
    exact separable_prod_X_sub_C_iff.mp h
  choose owner howner hunique using fun (t : K) (ht : reg t) (g : G) ↦
    M.existsUnique_root_component (evalT t) (hsep t ht) (hroot t g)
  let Φ : PlanePolynomial E ≃ₐ[K] PlanePolynomial E := planeFrobenius
  have hΦ : Φ P' = P' := planeFrobenius_lift P
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K E
  have hφ (z : E) : φ z = z^q := rfl
  have hpFrob (t : K) (z : E) (F : PlanePolynomial E) :
      planeEval (base t) (z^q) (Φ F) = φ (planeEval (base t) z F) := by
    rw [← hφ]
    change planeEval (base t) (φ z) (planeFrobenius (K := K) F) = _
    rw [planeFrobenius_apply]
    have h := planeEval_map φ.toAlgHom.toRingHom (base t) z F
    have ht : φ.toAlgHom.toRingHom (base t) = base t := φ.commutes t
    rw [ht] at h
    exact h
  let fr (F : M.Component) : M.Component := ⟨Φ F.val, M.mem_of_monic_irred_dvd
    ((M.monic F.val F.property).map _)
    ((MulEquiv.irreducible_iff Φ.toRingEquiv.toMulEquiv).mpr (M.irred F.val F.property))
    (by
      obtain ⟨H, hH⟩ := M.dvd F
      exact ⟨Φ H, hΦ.symm.trans ((congrArg Φ hH).trans (map_mul Φ F.val H))⟩)⟩
  have hnext (t : K) (g : G) : ∃ h, x t h = (x t g)^q := by
    have h := hpFrob t (x t g) P'
    have hr : planeEval (base t) (x t g) P' = 0 := hroot t g
    rw [hΦ, hr, map_zero] at h
    change (specialize (base t) P').eval ((x t g)^q) = 0 at h
    rw [hs, eval_prod, prod_eq_zero_iff] at h
    obtain ⟨l, _, hl⟩ := h
    exact ⟨l, (sub_eq_zero.mp (by simpa using hl)).symm⟩
  choose next hmove using hnext
  let twist (t : K) (g : G) := g⁻¹ * next t g
  have htwist (t : K) (g : G) : x t (g * twist t g) = (x t g)^q := by
    change x t (g * (g⁻¹ * next t g)) = _
    rw [← mul_assoc, mul_inv_cancel, one_mul, hmove]
  have hsimple (t : K) (ht : reg t) (g : G) : (B.map (evalT t)).eval (x t g) ≠ 0 := by
    change (P'.derivative.map (evalT t)).eval _ ≠ 0
    rw [← derivative_map]
    exact (hsep t ht).eval₂_derivative_ne_zero (RingHom.id E) (hroot t g)
  have hstable (t : K) (ht : reg t) (g h : G) (hh : x t (g * h) = (x t g)^q) :
      act.act (owner t ht g) h = fr (owner t ht g) := by
    have ha := act.transport (evalT t) _ h _ _ (howner t ht g) (hsimple t ht g) (hinterp t g h)
    have hb : ((fr (owner t ht g)).val.map (evalT t)).eval (x t (g * h)) = 0 := by
      change planeEval (base t) (x t (g * h)) (Φ (owner t ht g).val) = 0
      rw [hh, hpFrob]
      exact (congrArg φ (howner t ht g)).trans (map_zero φ)
    exact (hunique t ht (g * h) _ ha).trans (hunique t ht (g * h) _ hb).symm
  obtain ⟨g₀, hg₀⟩ := hseed
  let c₀ := owner 0 h0 g₀
  let : Nonempty M.Component := ⟨c₀⟩
  let stable := (univ : Finset (M.Component × G)).filter fun p ↦ act.act p.1 p.2 = fr p.1
  let target : M.Component × G := (c₀, τ)
  have htarget : target ∈ stable := mem_filter.mpr ⟨mem_univ _, hstable 0 h0 g₀ τ hg₀⟩
  have hcard : stable.card = N := (card_stable_pairs act.act act.one act.mul act.transitive fr).trans hn
  let T := regularParameters P
  have hT (t : ↥T) : reg t.val := (mem_regularParameters.mp t.property).2
  let assign (y : ↥T × G) : M.Component × G := (owner y.1.val (hT y.1) y.2, twist y.1.val y.2)
  have hass (y : ↥T × G) : assign y ∈ stable :=
    mem_filter.mpr ⟨mem_univ _, hstable _ (hT y.1) _ _ (htwist y.1.val y.2)⟩
  let block (p : M.Component × G) := (univ : Finset (↥T × G)).filter fun y ↦ assign y = p
  let points (p : M.Component × G) := (block p).card
  have hmass : ∑ p ∈ stable, points p = T.card * N := by
    have hh := card_eq_sum_card_fiberwise (s := (univ : Finset (↥T × G))) (t := stable)
      (f := assign) (fun y _ ↦ hass y)
    simpa [points, block, Fintype.card_prod, hn] using hh.symm
  have hX : (exceptionalPolynomial P).natDegree ≤ 2 * N^2 := by
    apply (natDegree_exceptionalPolynomial_le P (b := N) (fun j ↦ (hc j).trans (Nat.sub_le ..))).trans
    rw [hdeg]
    simpa [pow_two, mul_assoc] using Nat.mul_le_mul_right N (show N + (N - 1) ≤ 2 * N by omega)
  have hEx : exceptionalPolynomial P ≠ 0 := fun h ↦ h0 (by rw [h, eval_zero])
  have hloss : q ≤ T.card + (2 * N^2 + 1) := by
    let bad := insert 0 (exceptionalPolynomial P).roots.toFinset
    have ht : T = badᶜ := by
      ext t
      simp [T, bad, mem_regularParameters, Multiset.mem_toFinset, mem_roots hEx, IsRoot.def]
    have hbad : bad.card ≤ 2 * N^2 + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right
        ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hX)) 1)
    have he := card_compl_add_card bad
    rw [← ht] at he
    omega
  have hupper (p : M.Component × G) : (points p : ℝ) ≤ q + 8 * (N : ℝ)^2 * Real.sqrt q := by
    let embed (y : ↥T × G) : E × E := (base y.1.val, x y.1.val y.2)
    have hemb : Function.Injective embed := by
      intro y z h
      have h1 : y.1 = z.1 := Subtype.ext (base.injective (congrArg Prod.fst h))
      have h2 := congrArg Prod.snd h
      change x y.1.val y.2 = x z.1.val z.2 at h2
      rw [h1] at h2
      exact Prod.ext h1 (hinj _ (hT z.1) h2)
    let S := (block p).image embed
    have hSn : S.card = points p := card_image_of_injective _ hemb
    have hdvd := M.dvd p.1
    have hp (z : E × E) (hz : z ∈ S) :
        planeEval z.1 z.2 p.1.val = 0 ∧ planeEval z.1 z.2 p.1.val.derivative ≠ 0 ∧
        z.1^q = z.1 ∧ planeEval z.1 z.2 B ≠ 0 ∧
        planeEval z.1 z.2 B * z.2^q = planeEval z.1 z.2 (R p.2) := by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      have he := (mem_filter.mp hy).2
      have he1 : owner y.1.val (hT y.1) y.2 = p.1 := congrArg Prod.fst he
      have he2 : twist y.1.val y.2 = p.2 := congrArg Prod.snd he
      have hz0 := howner y.1.val (hT y.1) y.2
      rw [he1] at hz0
      have hsepF : (p.1.val.map (evalT y.1.val)).Separable :=
        (hsep _ (hT y.1)).of_dvd (map_dvd (mapRingHom _) hdvd)
      have hF0 : planeEval (embed y).1 (embed y).2 p.1.val = 0 := hz0
      refine ⟨hF0, ?_, ?_, hsimple _ (hT y.1) y.2, ?_⟩
      · change (p.1.val.derivative.map (evalT y.1.val)).eval _ ≠ 0
        rw [← derivative_map]
        exact hsepF.eval₂_derivative_ne_zero (RingHom.id E) hz0
      · change (base y.1.val)^q = _
        rw [← map_pow, FiniteField.pow_card]
      · have hh := hinterp y.1.val y.2 p.2
        have h2 : x y.1.val (y.2 * p.2) = (x y.1.val y.2)^q := by
          simpa only [he2] using htwist y.1.val y.2
        rw [h2] at hh
        exact hh.symm
    rw [← hSn]
    exact estimate p S hp
  have hmain := half_of_twisted_mass stable htarget points hN hcard hND hD hq hloss hmass
    (fun p _ ↦ hupper p)
  have hcardFiber (t : K) : ((block target).filter fun y ↦ y.1.val = t).card ≤
      ((univ : Finset G).filter fun g ↦ x t (g * τ) = (x t g)^q).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro y hy
      obtain ⟨hy, ht⟩ := mem_filter.mp hy
      have hh : twist y.1.val y.2 = τ := congrArg Prod.snd (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, ht ▸ (hh ▸ htwist y.1.val y.2)⟩
    · intro y hy z hz h
      exact Prod.ext (Subtype.ext ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)) h
  have hpoint : points target ≤ ∑ t ∈ T, ((univ : Finset G).filter fun g ↦
      x t (g * τ) = (x t g)^q).card := by
    have he := card_eq_sum_card_fiberwise (s := block target) (t := T)
      (f := fun y : ↥T × G ↦ y.1.val) (fun y _ ↦ y.1.property)
    exact he.trans_le (sum_le_sum (fun t _ ↦ hcardFiber t))
  exact hmain.trans (Nat.mul_le_mul_left 2 hpoint)

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AGYStepanov.BivariateWeightedDegree.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# Weighted degree of bivariate polynomials

For `g ∈ R[X][Y]` and weights `1` on `X` and `w` on `Y`, we say `g` has *weighted degree at most
`n`* if `deg (coeff_j g) + w j ≤ n` for every `j` with `coeff_j g ≠ 0`. This filtration is closed
under sums, products, powers and derivatives, and reduction modulo a polynomial `Ψ` monic in `Y`
does not increase it when `Ψ` itself has weighted degree `w · deg_Y Ψ`.

## Main definitions

* `Polynomial.Bivariate.WeightedDegreeLE`: the predicate of having weighted degree at most `n`.
* `Polynomial.Bivariate.monomialXY`: the monomial `Xⁱ Yʲ` of `R[X][Y]`.

## Main results

* `Polynomial.Bivariate.WeightedDegreeLE.mul`: weighted degrees add under multiplication.
* `Polynomial.Bivariate.WeightedDegreeLE.modByMonic`: reduction modulo a monic `Ψ` of weighted
  degree `w · deg_Y Ψ` preserves weighted degree.
* `Polynomial.Bivariate.mem_span_monomialXY_of_natDegree_lt`: a polynomial of `Y`-degree `< m`
  all of whose coefficients have degree `≤ N` lies in the span of the `m (N + 1)` monomials
  `Xⁱ Yʲ`, `i ≤ N`, `j < m`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- `g` has weighted degree at most `n` for the weights `1` on `X` and `w` on `Y`. -/
def WeightedDegreeLE (w n : ℕ) (g : R[X][Y]) : Prop :=
  ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n

namespace WeightedDegreeLE

variable {w n n' : ℕ} {g h : R[X][Y]}

/-- The zero polynomial has weighted degree at most `n`. -/
theorem zero : WeightedDegreeLE w n (0 : R[X][Y]) := fun j hj => absurd (by simp) hj

/-- Weighted degree at most `n` implies weighted degree at most `n'` for `n ≤ n'`. -/
theorem mono (hg : WeightedDegreeLE w n g) (hn : n ≤ n') : WeightedDegreeLE w n' g :=
  fun j hj => (hg j hj).trans hn

/-- A sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem add (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g + h) := by
  intro j hj
  rw [coeff_add] at hj ⊢
  by_cases hgj : g.coeff j = 0
  · rw [hgj, zero_add] at hj ⊢; exact hh j hj
  by_cases hhj : h.coeff j = 0
  · rw [hhj, add_zero] at hj ⊢; exact hg j hj
  have := natDegree_add_le (g.coeff j) (h.coeff j)
  have h1 := hg j hgj
  have h2 := hh j hhj
  omega

/-- The negation of a polynomial of weighted degree at most `n` has weighted degree at most `n`. -/
theorem neg (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (-g) := by
  intro j hj
  rw [coeff_neg, natDegree_neg]
  exact hg j (by simpa using hj)

/-- A difference of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sub (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n h) :
    WeightedDegreeLE w n (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hh.neg

/-- If `deg a + w j ≤ n`, then `C a * Y ^ j` has weighted degree at most `n`. -/
theorem C_mul_X_pow {a : R[X]} {j : ℕ} (ha : a.natDegree + w * j ≤ n) :
    WeightedDegreeLE w n (C a * X ^ j) := by
  intro j' hj'
  rw [coeff_C_mul_X_pow] at hj' ⊢
  split_ifs at hj' ⊢ with h
  · subst h; exact ha
  · exact absurd rfl hj'

/-- If `deg a ≤ n`, then the constant `C a` has weighted degree at most `n`. -/
theorem C {a : R[X]} (ha : a.natDegree ≤ n) : WeightedDegreeLE w n (C a : R[X][Y]) := by
  simpa using C_mul_X_pow (w := w) (j := 0) (a := a) (by simpa using ha)

/-- A scalar multiple of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem smul (hg : WeightedDegreeLE w n g) (c : R) : WeightedDegreeLE w n (c • g) := by
  intro j hj
  rw [coeff_smul] at hj ⊢
  exact (Nat.add_le_add_right (natDegree_smul_le c _) _).trans (hg j fun h => by simp [h] at hj)

/-- A finite sum of polynomials of weighted degree at most `n` has weighted degree at most `n`. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → R[X][Y]}
    (hf : ∀ i ∈ s, WeightedDegreeLE w n (f i)) : WeightedDegreeLE w n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- If `g` and `h` have weighted degrees at most `n` and `n'`, then `g * h` has weighted degree at
most `n + n'`. -/
theorem mul (hg : WeightedDegreeLE w n g) (hh : WeightedDegreeLE w n' h) :
    WeightedDegreeLE w (n + n') (g * h) := by
  intro j hj
  rw [coeff_mul] at hj ⊢
  have key : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j, g.coeff x.1 * h.coeff x.2 ≠ 0 →
      (g.coeff x.1 * h.coeff x.2).natDegree + w * j ≤ n + n' := by
    intro x hx hne
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 := hg x.1 (left_ne_zero_of_mul hne)
    have h2 := hh x.2 (right_ne_zero_of_mul hne)
    have : w * j = w * x.1 + w * x.2 := by rw [← mul_add, hx']
    have := natDegree_mul_le (p := g.coeff x.1) (q := h.coeff x.2)
    omega
  obtain ⟨x₀, hx₀, hne₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  have := key x₀ hx₀ hne₀
  refine (Nat.add_le_add_right (natDegree_sum_le_of_forall_le _ _ (n := n + n' - w * j)
    fun x hx => ?_) _).trans (by omega)
  by_cases hne : g.coeff x.1 * h.coeff x.2 = 0
  · simp [hne]
  have := key x hx hne
  omega

/-- The polynomial `1` has weighted degree at most `n`. -/
theorem one : WeightedDegreeLE w n (1 : R[X][Y]) := by
  simpa using C (w := w) (n := n) (a := (1 : R[X])) (by simp)

/-- If `g` has weighted degree at most `n`, then `g ^ k` has weighted degree at most `k * n`. -/
theorem pow (hg : WeightedDegreeLE w n g) (k : ℕ) : WeightedDegreeLE w (k * n) (g ^ k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hg

/-- The `Y`-derivative of a polynomial of weighted degree at most `n` has weighted degree at most
`n`. -/
theorem derivative (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivative g) := by
  intro j hj
  rw [coeff_derivative] at hj ⊢
  have hgj : g.coeff (j + 1) ≠ 0 := fun h => by simp [h] at hj
  have := hg (j + 1) hgj
  have h2 := natDegree_mul_le (p := g.coeff (j + 1)) (q := ((j : R[X]) + 1))
  have h3 : ((j : R[X]) + 1).natDegree = 0 := by
    rw [show ((j : R[X]) + 1) = ((j + 1 : ℕ) : R[X]) by push_cast; ring, natDegree_natCast]
  have : w * j ≤ w * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
  omega

/-- Every `Y`-coefficient of a polynomial of weighted degree at most `n` has degree at most `n`. -/
theorem coeff_natDegree_le (hg : WeightedDegreeLE w n g) (j : ℕ) : (g.coeff j).natDegree ≤ n := by
  by_cases hj : g.coeff j = 0
  · simp [hj]
  · exact (Nat.le_add_right _ _).trans (hg j hj)

/-- Reduction modulo a monic `Ψ` of weighted degree `w · deg_Y Ψ` preserves weighted degree. -/
theorem modByMonic {Ψ : R[X][Y]} (hΨ : Ψ.Monic) (hΨw : WeightedDegreeLE w (w * Ψ.natDegree) Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (g %ₘ Ψ) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro j hj; exact absurd (Subsingleton.elim _ _) hj
  by_cases hΨ0 : Ψ.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hΨ hΨ0, modByMonic_one]; exact zero
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ d ih =>
  by_cases hlt : g.natDegree < Ψ.natDegree
  · rwa [(modByMonic_eq_self_iff hΨ).mpr ((degree_le_natDegree).trans_lt
      (by rwa [degree_eq_natDegree hΨ.ne_zero, Nat.cast_lt]))]
  push Not at hlt
  have hg0 : g ≠ 0 := by rintro rfl; simp at hlt; omega
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  have hlcdeg : g.leadingCoeff.natDegree + w * g.natDegree ≤ n := hg _ hlc
  set a := g.natDegree - Ψ.natDegree
  have ha : a + Ψ.natDegree = g.natDegree := Nat.sub_add_cancel hlt
  set t := Polynomial.C g.leadingCoeff * X ^ a * Ψ
  have hlct : (Polynomial.C g.leadingCoeff * X ^ a).leadingCoeff * Ψ.leadingCoeff ≠ 0 := by
    rwa [leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have htdeg : t.natDegree = g.natDegree := by
    simp only [t]; rw [natDegree_mul' hlct, natDegree_C_mul_X_pow _ _ hlc, ha]
  have htlc : t.leadingCoeff = g.leadingCoeff := by
    simp only [t]; rw [leadingCoeff_mul' hlct, leadingCoeff_C_mul_X_pow, hΨ.leadingCoeff, mul_one]
  have ht : WeightedDegreeLE w n t := by
    have h1 : WeightedDegreeLE w (g.leadingCoeff.natDegree + w * a)
        (Polynomial.C g.leadingCoeff * X ^ a) := C_mul_X_pow le_rfl
    refine (h1.mul hΨw).mono ?_
    have : w * a + w * Ψ.natDegree = w * g.natDegree := by rw [← mul_add, ha]
    omega
  have hdvd : Ψ ∣ g - (g - t) := ⟨Polynomial.C g.leadingCoeff * X ^ a, by simp only [t]; ring⟩
  rw [modByMonic_eq_of_dvd_sub hΨ hdvd]
  by_cases hz : g - t = 0
  · rw [hz, zero_modByMonic]; exact zero
  have ht0 : t ≠ 0 := fun h => hlc (by rw [← htlc, h, leadingCoeff_zero])
  have hdeg : (g - t).natDegree < g.natDegree := by
    refine (natDegree_lt_iff_degree_lt hz).mpr ?_
    refine (degree_eq_natDegree hg0).symm ▸ degree_sub_lt_left ?_ hg0 htlc.symm
    rw [degree_eq_natDegree hg0, degree_eq_natDegree ht0, htdeg]
  exact ih _ (hd ▸ hdeg) (hg.sub ht) rfl

end WeightedDegreeLE

/-- The monomial `Xⁱ Yʲ` of `R[X][Y]`. -/
noncomputable def monomialXY (ij : ℕ × ℕ) : R[X][Y] := Polynomial.C (X ^ ij.1) * X ^ ij.2

/-- The coefficient of `Xⁱ Yʲ` in the monomial `monomialXY ij` is `1` if `ij = (i, j)` and `0`
otherwise. -/
theorem coeff_coeff_monomialXY (ij : ℕ × ℕ) (i j : ℕ) :
    ((monomialXY ij : R[X][Y]).coeff j).coeff i = if ij = (i, j) then 1 else 0 := by
  obtain ⟨i', j'⟩ := ij
  simp only [monomialXY, coeff_C_mul_X_pow, Prod.mk.injEq]
  by_cases hj : j = j'
  · subst hj; simp [coeff_X_pow, eq_comm]
  · simp [hj, Ne.symm hj]

/-- If `i + w j ≤ n`, then the monomial `Xⁱ Yʲ` has weighted degree at most `n`. -/
theorem WeightedDegreeLE.monomialXY {w n : ℕ} {ij : ℕ × ℕ} (h : ij.1 + w * ij.2 ≤ n) :
    WeightedDegreeLE w n (monomialXY ij : R[X][Y]) :=
  WeightedDegreeLE.C_mul_X_pow ((Nat.add_le_add_right (natDegree_X_pow_le _) _).trans h)

/-- Distinct monomials `Xⁱ Yʲ` are linearly independent. -/
theorem eq_zero_of_sum_smul_monomialXY_eq_zero {K : Type*} [Field K] {s : Finset (ℕ × ℕ)}
    {c : ℕ × ℕ → K} (h : ∑ ij ∈ s, c ij • (monomialXY ij : K[X][Y]) = 0) {ij : ℕ × ℕ}
    (hij : ij ∈ s) : c ij = 0 := by
  have := congrArg (fun g : K[X][Y] => (g.coeff ij.2).coeff ij.1) h
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Polynomial.coeff_zero, Prod.mk.eta] at this
  simpa [hij] using this

/-- A polynomial of `Y`-degree `< m` whose coefficients all have degree `≤ N` lies in the span of
the monomials `Xⁱ Yʲ` with `i ≤ N` and `j < m`. -/
theorem mem_span_monomialXY_of_natDegree_lt {K : Type*} [Field K] [DecidableEq K[X][Y]]
    {g : K[X][Y]} {m N : ℕ} (hm : g.natDegree < m) (hN : ∀ j, (g.coeff j).natDegree ≤ N) :
    g ∈ Submodule.span K
      (((Finset.range (N + 1) ×ˢ Finset.range m).image (monomialXY (R := K)) :
        Finset K[X][Y]) : Set K[X][Y]) := by
  rw [as_sum_range' g m hm]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, as_sum_range' (g.coeff j) (N + 1) (Nat.lt_succ_of_le (hN j)),
    map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc,
    show (Polynomial.C (Polynomial.C ((g.coeff j).coeff i)) : K[X][Y]) =
      algebraMap K K[X][Y] ((g.coeff j).coeff i) from rfl, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
  exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

end Polynomial.Bivariate
-- from Conjectures.AGYStepanov.CurveDerivation.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# The derivation along a plane curve

For `Ψ ∈ R[X][Y]`, the derivation `δ_Ψ = Ψ_Y ∂_X - Ψ_X ∂_Y` of `R[X][Y]` kills `Ψ`, so it is a
derivation along the curve `Ψ = 0`. On a power-series branch `s ↦ (a + s, β(s))` of the curve it
becomes `u · d/ds`, where `u = Ψ_Y(a + s, β(s))`: this is the chain rule
`d/ds g(a + s, β(s)) = g_X(a + s, β(s)) + g_Y(a + s, β(s)) β'(s)` together with
`Ψ(a + s, β(s)) = 0`.

## Main definitions

* `Polynomial.Bivariate.derivX`: the partial derivative in the inner variable `X`.
* `Polynomial.Bivariate.curveDeriv`: the derivation `Ψ_Y ∂_X - Ψ_X ∂_Y`.
* `Polynomial.Bivariate.branchEval`: evaluation along the power-series curve `s ↦ (a + s, β)`.

## Main results

* `Polynomial.Bivariate.WeightedDegreeLE.iterate_curveDeriv`: `δ_Ψ` raises weighted degree by at
  most that of `Ψ`.
* `Polynomial.Bivariate.derivative_branchEval`: the chain rule along a branch.
* `Polynomial.Bivariate.branchEval_iterate_curveDeriv`: on a branch, `δ_Ψ^j` becomes
  `(u · d/ds)^j`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

section CommRing

variable {R : Type*} [CommRing R]

/-- The partial derivative of a bivariate polynomial with respect to the inner variable `X`. -/
noncomputable def derivX (g : R[X][Y]) : R[X][Y] :=
  ∑ j ∈ g.support, monomial j (derivative (g.coeff j))

/-- The `j`-th coefficient of `∂_X g` is the derivative of the `j`-th coefficient of `g`. -/
@[simp]
theorem coeff_derivX (g : R[X][Y]) (j : ℕ) : (derivX g).coeff j = derivative (g.coeff j) := by
  rw [derivX, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hj : j ∈ g.support
  · rw [Finset.sum_eq_single j (fun b _ hb => ite_eq_right hb) (fun h => absurd hj h),
      ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun b hb => ite_eq_right fun h => hj (by rw [← h]; exact hb)]
    rw [notMem_support_iff.mp hj, derivative_zero]

/-- `∂_X` is additive. -/
theorem derivX_add (g h : R[X][Y]) : derivX (g + h) = derivX g + derivX h := by
  ext1 j; simp

/-- `∂_X` commutes with subtraction. -/
theorem derivX_sub (g h : R[X][Y]) : derivX (g - h) = derivX g - derivX h := by
  ext1 j; simp

/-- `∂_X` commutes with scalar multiplication by `R`. -/
theorem derivX_smul (c : R) (g : R[X][Y]) : derivX (c • g) = c • derivX g := by
  ext1 j; simp

/-- The Leibniz rule for `∂_X`. -/
theorem derivX_mul (g h : R[X][Y]) : derivX (g * h) = derivX g * h + g * derivX h := by
  ext1 j
  simp only [coeff_derivX, coeff_mul, coeff_add, derivative_sum, derivative_mul,
    Finset.sum_add_distrib]

/-- `∂_X` of a constant `C a` in `Y` is `C a'`. -/
@[simp]
theorem derivX_C (a : R[X]) : derivX (C a : R[X][Y]) = C (derivative a) := by
  ext1 j; simp [coeff_C]; split_ifs <;> simp

/-- `∂_X` of the outer variable `Y` vanishes. -/
@[simp]
theorem derivX_X : derivX (X : R[X][Y]) = 0 := by
  ext1 j; simp [coeff_X]; split_ifs <;> simp

/-- `∂_X` as an `R`-linear map. -/
noncomputable def derivXLinear : R[X][Y] →ₗ[R] R[X][Y] where
  toFun := derivX
  map_add' := derivX_add
  map_smul' := derivX_smul

/-- The derivation `δ_Ψ = Ψ_Y ∂_X - Ψ_X ∂_Y` along the curve `Ψ = 0`, as an `R`-linear map. -/
noncomputable def curveDeriv (Ψ : R[X][Y]) : R[X][Y] →ₗ[R] R[X][Y] :=
  LinearMap.mulLeft R (derivative Ψ) ∘ₗ derivXLinear -
    LinearMap.mulLeft R (derivX Ψ) ∘ₗ (derivative : R[X][Y] →ₗ[R[X]] R[X][Y]).restrictScalars R

/-- `δ_Ψ g = Ψ_Y · ∂_X g - Ψ_X · ∂_Y g`. -/
theorem curveDeriv_apply (Ψ g : R[X][Y]) :
    curveDeriv Ψ g = derivative Ψ * derivX g - derivX Ψ * derivative g := rfl

namespace WeightedDegreeLE

variable {w n : ℕ} {g : R[X][Y]}

/-- `∂_X` does not increase the `w`-weighted degree. -/
theorem derivX (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w n (derivX g) := by
  intro j hj
  rw [coeff_derivX] at hj ⊢
  have hgj : g.coeff j ≠ 0 := fun h => by simp [h] at hj
  exact (Nat.add_le_add_right (natDegree_derivative_le _) _).trans
    ((Nat.add_le_add_right (Nat.sub_le _ 1) _).trans (hg j hgj))

/-- If `Ψ` has weighted degree at most `nΨ` and `g` at most `n`, then `δ_Ψ g` has weighted
degree at most `n + nΨ`. -/
theorem curveDeriv {Ψ : R[X][Y]} {nΨ : ℕ} (hΨ : WeightedDegreeLE w nΨ Ψ)
    (hg : WeightedDegreeLE w n g) : WeightedDegreeLE w (n + nΨ) (curveDeriv Ψ g) := by
  rw [curveDeriv_apply, add_comm n]
  exact (hΨ.derivative.mul hg.derivX).sub (hΨ.derivX.mul hg.derivative)

/-- If `Ψ` has weighted degree at most `nΨ` and `g` at most `n`, then `δ_Ψ^j g` has weighted
degree at most `n + j * nΨ`. -/
theorem iterate_curveDeriv {Ψ : R[X][Y]} {nΨ : ℕ} (hΨ : WeightedDegreeLE w nΨ Ψ)
    (hg : WeightedDegreeLE w n g) (j : ℕ) :
    WeightedDegreeLE w (n + j * nΨ) ((Polynomial.Bivariate.curveDeriv Ψ)^[j] g) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]
    exact WeightedDegreeLE.curveDeriv hΨ ih

end WeightedDegreeLE

end CommRing

section Branch

variable {K : Type*} [Field K]

/-- Evaluation of a bivariate polynomial along the power-series curve `s ↦ (a + s, β)`. -/
noncomputable def branchEval (a : K) (β : PowerSeries K) : K[X][Y] →+* PowerSeries K :=
  (eval₂RingHom (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom β)

/-- `branchEval a β g` is `g`, with `a + s` substituted for `X`, evaluated at `Y = β`. -/
theorem branchEval_apply (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    branchEval a β g =
      (g.map (aeval (R := K)
        (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β := by
  rw [branchEval, coe_eval₂RingHom, eval_map]

/-- Evaluation along a branch commutes with scalar multiplication by `K`. -/
theorem branchEval_smul (a : K) (β : PowerSeries K) (c : K) (g : K[X][Y]) :
    branchEval a β (c • g) = c • branchEval a β g := by
  rw [Algebra.smul_def, map_mul, Algebra.smul_def]
  congr 1
  simp [branchEval, Polynomial.algebraMap_apply]

/-- The derivative of `h(a + s)` is `h'(a + s)`. -/
theorem derivative_aeval_C_add_X (a : K) (h : K[X]) :
    PowerSeries.derivative (R := K) (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K) h) =
      aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K) (derivative h) := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, derivative_monomial, Derivation.leibniz, smul_eq_mul,
      PowerSeries.derivative_pow, map_add, PowerSeries.derivative_C, PowerSeries.derivative_X,
      zero_add, mul_one]
    rw [show (algebraMap K (PowerSeries K) c) = PowerSeries.C c from rfl,
      PowerSeries.derivative_C, mul_zero, add_zero, map_mul, map_natCast,
      show (algebraMap K (PowerSeries K) c) = PowerSeries.C c from rfl]
    ring

/-- **The chain rule along a branch**: the derivative of `g(a + s, β(s))` is
`g_X(a + s, β(s)) + g_Y(a + s, β(s)) β'(s)`. -/
theorem derivative_branchEval (a : K) (β : PowerSeries K) (g : K[X][Y]) :
    PowerSeries.derivative (R := K) (branchEval a β g) =
      branchEval a β (derivX g) +
        branchEval a β (derivative g) * PowerSeries.derivative (R := K) β := by
  induction g using Polynomial.induction_on with
  | C h =>
    simp [branchEval]
  | add g h hg hh =>
    rw [map_add, map_add, hg, hh, derivX_add, derivative_add, map_add, map_add]
    ring
  | monomial n h ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      derivX_mul (C h * X ^ n), derivative_mul (f := C h * X ^ n)]
    simp [branchEval]
    ring

/-- On a branch of the curve `Ψ = 0`, the derivation `δ_Ψ` becomes `Ψ_Y · d/ds`. -/
theorem branchEval_curveDeriv {Ψ : K[X][Y]} {a : K} {β : PowerSeries K}
    (hβ : branchEval a β Ψ = 0) (g : K[X][Y]) :
    branchEval a β (curveDeriv Ψ g) =
      branchEval a β (derivative Ψ) * PowerSeries.derivative (R := K) (branchEval a β g) := by
  have h0 := derivative_branchEval a β Ψ
  rw [hβ, map_zero] at h0
  rw [curveDeriv_apply, map_sub, map_mul, map_mul, derivative_branchEval,
    eq_neg_of_add_eq_zero_left h0.symm]
  ring

/-- On a branch of the curve `Ψ = 0`, the iterates of `δ_Ψ` become the iterates of
`u · d/ds`, with `u = Ψ_Y` along the branch. -/
theorem branchEval_iterate_curveDeriv {Ψ : K[X][Y]} {a : K} {β : PowerSeries K}
    (hβ : branchEval a β Ψ = 0) (g : K[X][Y]) (j : ℕ) :
    branchEval a β ((curveDeriv Ψ)^[j] g) =
      (fun G => branchEval a β (derivative Ψ) * PowerSeries.derivative (R := K) G)^[j]
        (branchEval a β g) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', branchEval_curveDeriv hβ, ih]

end Branch

end Polynomial.Bivariate
-- from Conjectures.AGYStepanov.PowerSeriesBranch.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# Power series branches of a plane curve and the multiplicity zero count

Let `Ψ ∈ K[X][Y]` be monic in `Y`. At a point `(a, b)` of the curve `Ψ = 0` where `∂Ψ/∂Y` does not
vanish, Hensel's lemma in `K⟦s⟧` gives a branch: a power series `β(s)` with `β(0) = b` and
`Ψ(a + s, β(s)) = 0`. The order of vanishing of a second polynomial `g` along such branches is
controlled by the resultant: summed over finitely many branches through distinct points, the
orders of `g(a + s, β(s))` are at most the `X`-degree of `Res_Y(Ψ, g)`.

## Main results

* `Polynomial.exists_powerSeries_root_of_simple_root`: the branch through a simple point.
* `Polynomial.order_aeval_C_add_X`: the order of `r(a + s)` is the multiplicity of the root `a`.
* `Polynomial.sum_order_le_rootMultiplicity_resultant`: the branches over one value of `X`.
* `Polynomial.sum_order_le_natDegree_resultant`: the multiplicity zero count.
-/


open Polynomial


namespace Polynomial

variable {K : Type*} [Field K]

/-- The constant coefficient of `r(a + s)` is `r(a)`, as an equality of ring homomorphisms. -/
private theorem constantCoeff_comp_aeval_C_add_X (a : K) :
    PowerSeries.constantCoeff.comp
      (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom =
      evalRingHom a := by
  ext <;> simp

/-- The constant coefficient of `Ψ(a + s, β(s))` is `Ψ(a, β(0))`. -/
theorem constantCoeff_eval_map_aeval_C_add_X (Ψ : K[X][X]) (a : K) (β : PowerSeries K) :
    PowerSeries.constantCoeff
        ((Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β) =
      Ψ.evalEval a (PowerSeries.constantCoeff β) := by
  rw [eval_map, hom_eval₂, constantCoeff_comp_aeval_C_add_X, eval₂_evalRingHom]

/-- **Hensel's lemma along a branch.** If `b` is a simple root of `Ψ(a, Y)` for `Ψ ∈ K[X][Y]`
monic in `Y`, then there is a power series `β(s)` with `β(0) = b` and `Ψ(a + s, β(s)) = 0`. -/
theorem exists_powerSeries_root_of_simple_root {Ψ : K[X][X]} (hΨ : Ψ.Monic) {a b : K}
    (h0 : Ψ.evalEval a b = 0) (h1 : (derivative Ψ).evalEval a b ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = b ∧
      (Ψ.map (aeval (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval β = 0 := by
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  have hmon : (Ψ.map φ).Monic := hΨ.map φ
  have hc : ∀ f : K[X][X], PowerSeries.constantCoeff ((f.map φ).eval (PowerSeries.C b)) =
      f.evalEval a b := fun f => by
    rw [constantCoeff_eval_map_aeval_C_add_X]; simp
  have hmem : (Ψ.map φ).eval (PowerSeries.C b) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hc, h0]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((Ψ.map φ).derivative.eval (PowerSeries.C b))) := by
    refine IsUnit.map _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff, derivative_map, hc]
    exact h1.isUnit
  obtain ⟨β, hβ, hβb⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X})
    (Ψ.map φ) hmon (PowerSeries.C b) hmem hunit
  refine ⟨β, ?_, hβ⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
    sub_eq_zero] at hβb

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- The order at `s = 0` of `r(a + s)` is the multiplicity of `a` as a root of `r`. -/
theorem order_aeval_C_add_X {r : K[X]} (hr : r ≠ 0) (a : K) :
    (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K) r).order =
      r.rootMultiplicity a := by
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd r hr a
  have hq0 : q.eval a ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, PowerSeries.order_mul, map_sub, aeval_X, aeval_C,
    show (PowerSeries.C a + PowerSeries.X : PowerSeries K) -
      algebraMap K (PowerSeries K) a = PowerSeries.X by simp,
    PowerSeries.order_X_pow, PowerSeries.order_zero_of_unit, add_zero]
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h : PowerSeries.constantCoeff (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K) q) = q.eval a :=
    RingHom.congr_fun (constantCoeff_comp_aeval_C_add_X a) q
  rw [h]; exact hq0.isUnit

/-- The multiplicities of finitely many roots of a nonzero polynomial add up to at most its
degree. -/
theorem sum_rootMultiplicity_le_natDegree {p : K[X]} (A : Finset K) :
    ∑ a ∈ A, p.rootMultiplicity a ≤ p.natDegree := by
  classical
  calc ∑ a ∈ A, p.rootMultiplicity a = ∑ a ∈ A, p.roots.count a := by simp [count_roots]
    _ ≤ ∑ a ∈ A ∪ p.roots.toFinset, p.roots.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ p.roots.toFinset, p.roots.count a := by
        refine (Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_).symm
        exact Multiset.count_eq_zero.mpr (by simpa using ha)
    _ = Multiset.card p.roots := Multiset.toFinset_sum_count_eq _
    _ ≤ p.natDegree := card_roots' p

end Polynomial

namespace Polynomial

variable {K : Type*} [Field K]

/-- **The branches over one point.** Fix `a`. If the power series `β t` for `t ∈ T` are pairwise
distinct roots of `Ψ(a + s, Y)`, then the orders of `g(a + s, β t)` add up to at most the
multiplicity of `a` as a root of `Res_Y(Ψ, g)`. -/
theorem sum_order_le_rootMultiplicity_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (hres : resultant Ψ g ≠ 0) (a : K) (T : Finset (PowerSeries K))
    (hT : ∀ t ∈ T,
      (Ψ.map (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t
        = 0) :
    ∑ t ∈ T, ((g.map (aeval (R := K)
      (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order ≤
        ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
  classical
  set φ := (aeval (R := K) (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom
  set Ψa := Ψ.map φ
  set ga := g.map φ
  have hΨa : Ψa.Monic := hΨ.map φ
  have hΨa0 : Ψa ≠ 0 := hΨa.ne_zero
  have hle : T.val ≤ Ψa.roots :=
    (Multiset.le_iff_subset T.nodup).mpr fun t ht =>
      (mem_roots hΨa0).mpr (hT t (Finset.mem_def.mpr ht))
  obtain ⟨H, hH⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hΨa0 T.val).mpr hle
  set Pr : (PowerSeries K)[X] := ∏ t ∈ T, (X - C t)
  have hPr : (T.val.map fun t => X - C t).prod = Pr := rfl
  rw [hPr] at hH
  have hPrm : Pr.Monic := monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hHm : H.Monic := hPrm.of_mul_monic_left (hH ▸ hΨa)
  have hdeg : Ψ.natDegree = Pr.natDegree + H.natDegree := by
    rw [← hΨ.natDegree_map φ, ← hPrm.natDegree_mul hHm, ← hH]
  have hga : ga.natDegree ≤ g.natDegree := natDegree_map_le
  have hφres : φ (resultant Ψ g) =
      (∏ t ∈ T, ga.eval t) * resultant H ga H.natDegree g.natDegree := by
    rw [resultant, ← resultant, ← resultant_map_map, hdeg]
    change Ψa.resultant ga _ _ = _
    rw [hH, resultant_mul_left _ _ _ _ hga,
      resultant_prod_left _ _ _ _ (by simp [leadingCoeff_X_sub_C]) hga]
    congr 1
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [natDegree_X_sub_C, ← pow_one (X - C t), resultant_X_sub_C_pow_left _ _ _ _ hga, pow_one]
  have hord := order_aeval_C_add_X hres a
  rw [← hord]
  change _ ≤ (φ (resultant Ψ g)).order
  rw [hφres, PowerSeries.order_mul, PowerSeries.order_prod]
  exact le_self_add

/-- **The multiplicity zero count.** Let `Ψ ∈ K[X][Y]` be monic in `Y`, and let `S` be a finite set
of points `P = (P.1, P.2)` together with power series branches `β P` through them, i.e. roots of
`Ψ(P.1 + s, Y)` with `β P (0) = P.2`. Then the orders of vanishing of `g(P.1 + s, β P(s))` add up
to at most the `X`-degree of the resultant `Res_Y(Ψ, g)`, provided it is nonzero. -/
theorem sum_order_le_natDegree_resultant {Ψ g : K[X][X]} (hΨ : Ψ.Monic)
    (S : Finset (K × K)) (β : K × K → PowerSeries K)
    (hβ : ∀ P ∈ S, PowerSeries.constantCoeff (β P) = P.2 ∧
      (Ψ.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P) = 0)
    (hres : resultant Ψ g ≠ 0) :
    ∑ P ∈ S, ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
      (β P)).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  classical
  set A := S.image Prod.fst
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := A)
    (fun P hP => Finset.mem_image_of_mem _ hP)]
  calc ∑ a ∈ A, ∑ P ∈ S with P.1 = a,
        ((g.map (aeval (PowerSeries.C P.1 + PowerSeries.X : PowerSeries K)).toRingHom).eval
          (β P)).order
      ≤ ∑ a ∈ A, ((resultant Ψ g).rootMultiplicity a : ℕ∞) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hinj : Set.InjOn β (S.filter fun P => P.1 = a) := by
          intro P hP P' hP' h
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hP hP'
          have h2 : P.2 = P'.2 := by rw [← (hβ P hP.1).1, ← (hβ P' hP'.1).1, h]
          exact Prod.ext (hP.2.trans hP'.2.symm) h2
        rw [Finset.sum_congr rfl (g := fun P => ((g.map (aeval (R := K)
          (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval (β P)).order)
          (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
          ← Finset.sum_image (f := fun t => ((g.map (aeval (R := K)
            (PowerSeries.C a + PowerSeries.X : PowerSeries K)).toRingHom).eval t).order) hinj]
        refine sum_order_le_rootMultiplicity_resultant hΨ hres a _ fun t ht => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hPS, rfl⟩ := Finset.mem_filter.mp hP
        exact (hβ P hPS).2
    _ = ((∑ a ∈ A, (resultant Ψ g).rootMultiplicity a : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
        exact_mod_cast sum_rootMultiplicity_le_natDegree A

end Polynomial
-- from Conjectures.AGYStepanov.ResultantWeightedDegree.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# A weighted degree bound for the resultant

For `Ψ, g ∈ R[X][Y]`, give `Y` the weight `w`. If every monomial of `Ψ` has weighted degree at most
`w · deg_Y Ψ` and every monomial of `g` has weighted degree at most `n`, then the resultant
`Res_Y(Ψ, g) ∈ R[X]` has degree at most `deg_Y Ψ · n`. The proof bounds the degree of each entry of
the Sylvester matrix by a row weight plus a column weight, and the determinant by their sums.

## Main results

* `Polynomial.natDegree_det_le_of_natDegree_le_add`: if the entries of a matrix of polynomials
  satisfy `deg M i j ≤ a i + b j`, the determinant has degree at most `∑ a + ∑ b`.
* `Polynomial.natDegree_resultant_le_of_weightedDegree_le`: the weighted degree bound.
-/


open Polynomial


namespace Polynomial

/-- If every nonzero entry `M i j` of a square matrix of polynomials has degree at most
`a i + b j`, then the determinant has degree at most `∑ i, a i + ∑ j, b j`. -/
theorem natDegree_det_le_of_natDegree_le_add {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R[X]) (a b : ι → ℤ)
    (hM : ∀ i j, M i j ≠ 0 → ((M i j).natDegree : ℤ) ≤ a i + b j) :
    M.det.natDegree ≤ (∑ i, a i + ∑ j, b j).toNat := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases h0 : ∃ i, M (σ i) i = 0
  · obtain ⟨i, hi⟩ := h0
    have h : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [h, natDegree_zero]
    exact Nat.zero_le _
  push Not at h0
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : ((∑ i, (M (σ i) i).natDegree : ℕ) : ℤ) ≤ ∑ i, a i + ∑ j, b j := by
    push_cast
    calc ∑ i, ((M (σ i) i).natDegree : ℤ) ≤ ∑ i, (a (σ i) + b i) :=
          Finset.sum_le_sum fun i _ => hM _ _ (h0 i)
      _ = ∑ i, a i + ∑ j, b j := by
          rw [Finset.sum_add_distrib, Equiv.sum_comp σ a]
  omega

end Polynomial

namespace Polynomial

/-- **Weighted degree bound for the resultant.** Let `Ψ, g ∈ R[X][Y]`. If the coefficient of `Yⁱ`
in `Ψ` has `X`-degree at most `w (deg_Y Ψ - i)` and that of `Yʲ` in `g` has `X`-degree at most
`n - w j`, then `Res_Y(Ψ, g)` has `X`-degree at most `deg_Y Ψ * n`. -/
theorem natDegree_resultant_le_of_weightedDegree_le {R : Type*} [CommRing R] {Ψ g : R[X][X]}
    {w n : ℕ}
    (hΨw : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree)
    (hgw : ∀ j, g.coeff j ≠ 0 → (g.coeff j).natDegree + w * j ≤ n) :
    (resultant Ψ g).natDegree ≤ Ψ.natDegree * n := by
  classical
  set m := Ψ.natDegree
  set k := g.natDegree
  let a : Fin (m + k) → ℤ := fun i => -((w : ℤ) * (i : ℕ))
  let b : Fin (m + k) → ℤ := fun j => j.addCases (fun j₁ => (n : ℤ) + w * (j₁ : ℕ))
    (fun j₁ => (w : ℤ) * m + w * (j₁ : ℕ))
  have hbound := natDegree_det_le_of_natDegree_le_add (sylvester Ψ g m k) a b ?_
  · refine hbound.trans (le_of_eq ?_)
    have hsum : ∑ i, a i + ∑ j, b j = ((m * n : ℕ) : ℤ) := by
      simp [a, b, Fin.sum_univ_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum]; exact Int.toNat_natCast _
  · have key : ∀ (p : R[X][X]) (c d : ℕ), (∀ j, p.coeff j ≠ 0 → (p.coeff j).natDegree + w * j ≤ c) →
        ∀ i j : ℕ, (if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0) ≠ 0 →
          ((if i ∈ Set.Icc j (j + d) then p.coeff (i - j) else 0).natDegree : ℤ) ≤
            -(w * i) + (c + w * j) := by
      intro p c d hp i j hij
      split_ifs at hij ⊢ with hi
      · have h' := hp _ hij
        zify [hi.1] at h'
        linarith
      · exact absurd rfl hij
    intro i j hij
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, b, a] at hij ⊢
      exact key g n k hgw _ _ hij
    | right j₁ =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right, b, a] at hij ⊢
      exact key Ψ (w * m) m hΨw _ _ hij

end Polynomial
-- from Conjectures.AGYStepanov.PlaneCurveIntersection.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# Common zeros of two plane curves

Let `K` be a field and let `f, g ∈ K[X, Y]` with `f` irreducible and `f ∤ g`. Then `f` and `g`
have only finitely many common zeros in `K²`, and their number is bounded in terms of the degrees
of `f` and `g` alone. We prove the crude bound `2 D³` when every coefficient of `f` and `g`, viewed
as polynomials in `Y` over `K[X]`, has degree at most `D` and both have `Y`-degree at most `D`.
This is a weak form of Bézout's theorem: the `X`-coordinate of a common zero is a root of the
resultant `Res_Y(f, g)`, which is nonzero by Gauss's lemma, and above each such root the fibre of
`f` (or of `g`) is a nonzero polynomial of degree at most `D`.

## Main results

* `Polynomial.Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd`: the bound for bivariate
  polynomials `K[X][Y]` and a finite set of common zeros.
* `MvPolynomial.ncard_zeroSet_inter_le_of_not_dvd`: the bound `2 d³` for `f, g ∈ K[X₀, X₁]` of
  total degree at most `d`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial

/-- The determinant of a square matrix of polynomials whose entries have degree at most `D`
has degree at most `D` times the size of the matrix. -/
theorem natDegree_det_le_card_mul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R[X]) {D : ℕ} (h : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (M (σ i) i).natDegree) D
    fun i _ => h _ _
  rwa [Finset.card_univ, smul_eq_mul] at this

/-- The resultant of two polynomials over `R[X]` whose coefficients have degree at most `D` has
degree at most `(m + n) D`. -/
theorem natDegree_resultant_le_add_mul {R : Type*} [CommRing R] (f g : R[X][Y]) (m n : ℕ)
    {D : ℕ} (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (resultant f g m n).natDegree ≤ (m + n) * D := by
  refine (natDegree_det_le_card_mul (D := D) _ fun i j => ?_).trans (by simp)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp [hf, hg]

end Polynomial

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- The fibre of a bivariate polynomial `h` over `x = a` vanishes identically if and only if
`X - a` divides `h`. -/
theorem map_evalRingHom_eq_zero_iff {h : K[X][Y]} {a : K} :
    h.map (evalRingHom a) = 0 ↔ C (X - C a) ∣ h := by
  rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
  simp [dvd_iff_isRoot]

/-- If `f` is irreducible and `f ∤ g`, the fibres of `f` and `g` over a point never both vanish
identically. -/
theorem map_evalRingHom_ne_zero_or {f g : K[X][Y]} (hf : Irreducible f) (hfg : ¬ f ∣ g) (a : K) :
    f.map (evalRingHom a) ≠ 0 ∨ g.map (evalRingHom a) ≠ 0 := by
  by_contra! h
  rw [map_evalRingHom_eq_zero_iff, map_evalRingHom_eq_zero_iff] at h
  have hu : ¬ IsUnit (C (X - C a) : K[X][Y]) := mt isUnit_C.mp (not_isUnit_X_sub_C a)
  obtain ⟨u, hu'⟩ := (hf.dvd_iff.mp h.1).resolve_left hu
  exact hfg (Units.mul_right_dvd.mp (hu' ▸ h.2))

/-- A polynomial of degree at most `D` has at most `D` distinct roots. -/
private theorem card_roots_toFinset_le [DecidableEq K] (p : K[X]) {D : ℕ} (h : p.natDegree ≤ D) :
    p.roots.toFinset.card ≤ D :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)

/-- A finite set of points, each lying over a point of `A` and on the zero set of a nonzero
polynomial of degree at most `D` attached to that point, has at most `#A * D` elements. -/
theorem card_le_card_mul_of_fibres (A : Finset K) (T : Finset (K × K))
    (h : K → K[X]) {D : ℕ} (hA : ∀ P ∈ T, P.1 ∈ A ∧ h P.1 ≠ 0 ∧ (h P.1).IsRoot P.2)
    (hD : ∀ a ∈ A, (h a).natDegree ≤ D) : T.card ≤ A.card * D := by
  classical
  have hT : T ⊆ A.biUnion fun a => {a} ×ˢ (h a).roots.toFinset := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hA P hP
    exact Finset.mem_biUnion.mpr ⟨P.1, h1, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Multiset.mem_toFinset.mpr ((mem_roots h2).mpr h3)⟩⟩
  refine (Finset.card_le_card hT).trans (Finset.card_biUnion_le.trans ?_)
  rw [← smul_eq_mul]
  refine Finset.sum_le_card_nsmul A _ D fun a ha => ?_
  rw [Finset.card_product, Finset.card_singleton, one_mul]
  exact card_roots_toFinset_le _ (hD a ha)

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If `f` is irreducible of positive `Y`-degree and `f ∤ g`, the resultant `Res_Y(f, g)` is
nonzero. -/
theorem resultant_ne_zero_of_irreducible_of_not_dvd {f g : K[X][Y]} (hf : Irreducible f)
    (hpos : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) : resultant f g ≠ 0 := by
  let L := FractionRing K[X]
  have hinj : Function.Injective (algebraMap K[X] L) := IsFractionRing.injective _ _
  have hprim : f.IsPrimitive := hf.isPrimitive hpos
  have hfL : Irreducible (f.map (algebraMap K[X] L)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hcop : IsCoprime (f.map (algebraMap K[X] L)) (g.map (algebraMap K[X] L)) :=
    (Irreducible.coprime_iff_not_dvd hfL).mpr
      (hfg ∘ (hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr)
  have hres := mt resultant_eq_zero_iff.mp (fun h => h.2 hcop)
  rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hres
  exact fun h => hres (by rw [h, map_zero])

/-- **A weak Bézout bound.** Let `f, g ∈ K[X][Y]` with `f` irreducible and `f ∤ g`, and suppose
that `f` and `g` have `Y`-degree at most `D` and coefficients of degree at most `D`. Then any
finite set of common zeros of `f` and `g` in `K²` has at most `2 D³` elements. -/
theorem card_le_of_evalEval_eq_zero_of_not_dvd {f g : K[X][Y]}
    (hf : Irreducible f) (hfg : ¬ f ∣ g) {D : ℕ} (hfD : ∀ i, (f.coeff i).natDegree ≤ D)
    (hgD : ∀ i, (g.coeff i).natDegree ≤ D) (hfn : f.natDegree ≤ D) (hgn : g.natDegree ≤ D)
    (T : Finset (K × K)) (hT : ∀ P ∈ T, f.evalEval P.1 P.2 = 0 ∧ g.evalEval P.1 P.2 = 0) :
    T.card ≤ 2 * D ^ 3 := by
  classical
  by_cases h0 : f.natDegree = 0
  · obtain ⟨p, rfl⟩ : ∃ p, f = C p := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    have hp0 : p ≠ 0 := C_ne_zero.mp hf.ne_zero
    refine (card_le_card_mul_of_fibres p.roots.toFinset T (fun a => g.map (evalRingHom a))
      (D := D) (fun P hP => ?_) (fun a _ => natDegree_map_le.trans hgn)).trans ?_
    · have h1 : p.eval P.1 = 0 := by simpa [evalEval_C] using (hT P hP).1
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr h1),
        (map_evalRingHom_ne_zero_or hf hfg P.1).resolve_left (not_not.mpr (by simp [h1])), ?_⟩
      simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).2
    · have hp : p.natDegree ≤ D := by simpa using hfD 0
      calc p.roots.toFinset.card * D ≤ D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hp)
        _ ≤ 2 * D ^ 3 := by
            rcases Nat.eq_zero_or_pos D with rfl | hD
            · simp
            · nlinarith [Nat.one_le_pow 1 D hD]
  · have hr := resultant_ne_zero_of_irreducible_of_not_dvd hf h0 hfg
    obtain ⟨u, v, -, -, huv⟩ :=
      exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl h0)
    refine (card_le_card_mul_of_fibres (resultant f g).roots.toFinset T
      (fun a => f.map (evalRingHom a)) (D := D) (fun P hP => ?_)
      (fun a _ => natDegree_map_le.trans hfn)).trans ?_
    · have h1 : (resultant f g).eval P.1 = 0 := by
        simpa [evalEval_add, evalEval_mul, evalEval_C, (hT P hP).1, (hT P hP).2] using
          (congrArg (evalEval P.1 P.2) huv).symm
      refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hr).mpr h1), fun hz => ?_, ?_⟩
      · obtain ⟨w, hw⟩ := (map_evalRingHom_eq_zero_iff).mp hz
        have hw0 : w ≠ 0 := by rintro rfl; exact hf.ne_zero (by simpa using hw)
        apply h0
        rw [hw, natDegree_mul (C_ne_zero.mpr (X_sub_C_ne_zero _)) hw0, natDegree_C, zero_add]
        exact natDegree_eq_zero_of_isUnit
          ((hf.isUnit_or_isUnit hw).resolve_left (mt isUnit_C.mp (not_isUnit_X_sub_C _)))
      · simpa [IsRoot, map_evalRingHom_eval] using (hT P hP).1
    · have hdeg : (resultant f g).natDegree ≤ (D + D) * D :=
        (natDegree_resultant_le_add_mul f g _ _ hfD hgD).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add hfn hgn))
      calc (resultant f g).roots.toFinset.card * D ≤ (D + D) * D * D :=
            Nat.mul_le_mul_right _ (card_roots_toFinset_le _ hdeg)
        _ = 2 * D ^ 3 := by ring

end Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {R : Type*} [CommRing R]

/-- Evaluating `equivMvPolynomial R f` at `p` is evaluating `f` at `(p 0, p 1)`. -/
theorem eval_equivMvPolynomial (f : R[X][Y]) (p : Fin 2 → R) :
    MvPolynomial.eval p (equivMvPolynomial R f) = f.evalEval (p 0) (p 1) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, evalEval_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, evalEval_add, ha, hb]
    | monomial m c =>
      simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, evalEval_mul, evalEval_pow,
        evalEval_X, evalEval_C]

/-- The coefficient of `X₀ⁱ X₁ʲ` in `equivMvPolynomial R f` is the coefficient of `Xⁱ` in the
coefficient of `Yʲ` in `f`. -/
theorem coeff_equivMvPolynomial (f : R[X][Y]) (i j : ℕ) :
    (equivMvPolynomial R f).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial m c =>
      have hmon : equivMvPolynomial R (monomial n (monomial m c)) =
          MvPolynomial.monomial (Finsupp.single 0 m + Finsupp.single 1 n) c := by
        simp [equivMvPolynomial, ← C_mul_X_pow_eq_monomial, MvPolynomial.monomial_eq, mul_assoc]
      rw [hmon, MvPolynomial.coeff_monomial, coeff_monomial]
      by_cases hn : n = j
      · subst hn
        rw [ite_eq_left rfl, coeff_monomial]
        by_cases hm : m = i
        · simp [hm]
        · rw [ite_eq_right, ite_eq_right hm]
          intro h
          exact hm (by simpa using congrArg (· 0) h)
      · rw [ite_eq_right hn, coeff_zero, ite_eq_right]
        intro h
        exact hn (by simpa using congrArg (· 1) h)

/-- The coefficients of `f`, and its `Y`-degree, are bounded by the total degree of the
corresponding polynomial in two variables. -/
theorem natDegree_coeff_add_le_totalDegree (f : R[X][Y]) (j : ℕ) (hj : f.coeff j ≠ 0) :
    (f.coeff j).natDegree + j ≤ (equivMvPolynomial R f).totalDegree := by
  have h := coeff_equivMvPolynomial f (f.coeff j).natDegree j
  rw [coeff_natDegree] at h
  have hne : (equivMvPolynomial R f).coeff
      (Finsupp.single 0 (f.coeff j).natDegree + Finsupp.single 1 j) ≠ 0 := by
    rw [h]
    exact leadingCoeff_ne_zero.mpr hj
  simpa [Finsupp.sum_add_index, Finsupp.sum_single_index] using
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)

/-- The degree of each coefficient of `f` is at most the total degree of the corresponding
polynomial in two variables. -/
theorem natDegree_coeff_le_totalDegree (f : R[X][Y]) (j : ℕ) :
    (f.coeff j).natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hj : f.coeff j = 0
  · simp [hj]
  · exact (Nat.le_add_right _ _).trans (natDegree_coeff_add_le_totalDegree f j hj)

/-- The `Y`-degree of `f` is at most the total degree of the corresponding polynomial in two
variables. -/
theorem natDegree_le_totalDegree (f : R[X][Y]) :
    f.natDegree ≤ (equivMvPolynomial R f).totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · exact (Nat.le_add_left _ _).trans
      (natDegree_coeff_add_le_totalDegree f _ (leadingCoeff_ne_zero.mpr hf))

end Polynomial.Bivariate

namespace MvPolynomial

open Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- **A weak Bézout bound.** If `f, g ∈ K[X₀, X₁]` have total degree at most `d`, `f` is
irreducible and `f ∤ g`, then `f` and `g` have finitely many common zeros in `K²`, at most
`2 d³` of them. -/
theorem finite_zeroSet_inter_of_not_dvd {f g : MvPolynomial (Fin 2) K} (hf : Irreducible f)
    (hfg : ¬ f ∣ g) {d : ℕ} (hdf : f.totalDegree ≤ d) (hdg : g.totalDegree ≤ d) :
    {p : Fin 2 → K | eval p f = 0 ∧ eval p g = 0}.Finite ∧
      {p : Fin 2 → K | eval p f = 0 ∧ eval p g = 0}.ncard ≤ 2 * d ^ 3 := by
  classical
  set e := equivMvPolynomial K
  set Z := {p : Fin 2 → K | eval p f = 0 ∧ eval p g = 0}
  have key : ∀ T : Finset (Fin 2 → K), ↑T ⊆ Z → T.card ≤ 2 * d ^ 3 := by
    intro T hT
    have hf' : Irreducible (e.symm f) := (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hf
    have hfg' : ¬ e.symm f ∣ e.symm g := fun h => hfg (by simpa using map_dvd e h)
    have hdf' : (e (e.symm f)).totalDegree ≤ d := by simpa using hdf
    have hdg' : (e (e.symm g)).totalDegree ≤ d := by simpa using hdg
    have hinj : Function.Injective fun p : Fin 2 → K => (p 0, p 1) := by
      intro p q h
      simp only [Prod.mk.injEq] at h
      funext i
      fin_cases i <;> simp [h.1, h.2]
    rw [← Finset.card_image_of_injective T hinj]
    refine card_le_of_evalEval_eq_zero_of_not_dvd hf' hfg'
      (fun i => (natDegree_coeff_le_totalDegree _ i).trans hdf')
      (fun i => (natDegree_coeff_le_totalDegree _ i).trans hdg')
      ((natDegree_le_totalDegree _).trans hdf') ((natDegree_le_totalDegree _).trans hdg') _ ?_
    simp only [Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩
    have := hT hp
    simp only [Set.mem_ofPred_eq, Z] at this
    rw [← eval_equivMvPolynomial, ← eval_equivMvPolynomial]
    simpa [e] using this
  have hfin : Z.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * d ^ 3 + 1)
    have := key T hT
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact key _ (by simp)

end MvPolynomial
-- from Conjectures.AGYStepanov.OrderOfDerivative.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# Vanishing order from iterated derivatives

Let `K` be a field and `u ∈ K⟦X⟧` a power series with nonzero constant term. Write
`D F = u · F'` for the twisted derivative. If `k` is such that `1, …, k - 1` are nonzero in `K`
(for instance `k ≤ p` in characteristic `p`), and the constant terms of `F, D F, …, D^{k-1} F` all
vanish, then `F` has order at least `k`. This is the form in which Stepanov's method uses
derivatives along a plane curve: at a smooth point the derivation `Ψ_Y ∂_X - Ψ_X ∂_Y` becomes
`u · d/ds` on the branch, with `u` the value of `Ψ_Y` there.

## Main results

* `PowerSeries.order_mul_derivative_eq`: `D` lowers an order `t + 1` to `t` when `t + 1 ≠ 0`.
* `PowerSeries.nat_le_order_of_constantCoeff_iterate_eq_zero`: the vanishing criterion.
-/


namespace PowerSeries

variable {K : Type*} [Field K]

/-- If `F` has order `t + 1` and `t + 1 ≠ 0` in `K`, then `u * F'` has order `t` for any `u`
with nonzero constant term. -/
theorem order_mul_derivative_eq {u F : K⟦X⟧} (hu : constantCoeff u ≠ 0) {t : ℕ}
    (hF : F.order = (t + 1 : ℕ)) (ht : ((t + 1 : ℕ) : K) ≠ 0) :
    (u * d⁄dX K F).order = t := by
  have hu0 : u.order = 0 := by
    by_contra h
    exact hu (order_ne_zero_iff_constCoeff_eq_zero.mp h)
  rw [order_mul, hu0, zero_add, order_eq_nat]
  obtain ⟨h1, h2⟩ := order_eq_nat.mp hF
  refine ⟨?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    exact mul_ne_zero h1 (by exact_mod_cast ht)
  · rw [coeff_derivative, h2 (i + 1) (by omega), zero_mul]

/-- **Vanishing order from iterated twisted derivatives.** Let `u` have nonzero constant term and
let `D F = u * F'`. If `1, …, k - 1` are nonzero in `K` and the constant terms of
`F, D F, …, D^{k-1} F` vanish, then `F` has order at least `k`. -/
theorem nat_le_order_of_constantCoeff_iterate_eq_zero {u : K⟦X⟧} (hu : constantCoeff u ≠ 0)
    (F : K⟦X⟧) {k : ℕ} (hk : ∀ t : ℕ, 0 < t → t < k → (t : K) ≠ 0)
    (h : ∀ j < k, constantCoeff ((fun G => u * d⁄dX K G)^[j] F) = 0) :
    (k : ℕ∞) ≤ F.order := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr⟩ : ∃ r : ℕ, F.order = r := ENat.ne_top_iff_exists.mp (ne_top_of_lt hlt) |>.imp
    fun _ h => h.symm
  have hrk : r < k := by exact_mod_cast hr ▸ hlt
  have key : ∀ i ≤ r, ((fun G => u * d⁄dX K G)^[i] F).order = (r - i : ℕ) := by
    intro i hi
    induction i with
    | zero => simpa using hr
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h' := ih (by omega)
      rw [show r - i = (r - (i + 1)) + 1 by omega] at h'
      exact order_mul_derivative_eq hu h' (hk _ (by omega) (by omega))
  have h0 := key r le_rfl
  rw [Nat.sub_self, Nat.cast_zero] at h0
  exact (order_ne_zero_iff_constCoeff_eq_zero.mpr (h r hrk)) h0

end PowerSeries
-- from Conjectures.AGYStepanov.FrobeniusIndependence.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
-/


/-!
# Independence of Frobenius powers over a space of small vanishing order

Let `K` be a perfect field of characteristic `p`, let `σ = p ^ a`, and let `U ⊆ K⟦X⟧` be a
finite-dimensional subspace all of whose nonzero elements have order `< σ`. If
`y₁, …, yₙ ∈ K⟦X⟧` are linearly independent over `K`, then

  `u₁ y₁ ^ σ + ⋯ + uₙ yₙ ^ σ = 0` with `uᵢ ∈ U` forces `u₁ = ⋯ = uₙ = 0`.

This is the independence lemma at the heart of Bombieri's version of Stepanov's method: choosing
a basis of `U` with distinct orders, the terms of the sum have orders in distinct residue classes
modulo `σ`, so they cannot cancel. We prove it by induction on `dim U`, splitting off an element
of minimal order and keeping track of the residue modulo `σ` of the order of a nonzero sum.

## Main results

* `PowerSeries.eq_zero_of_sum_mul_pow_eq_zero`: the independence lemma.
-/


namespace PowerSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

private lemma eq_of_add_mul_eq {σ o₁ o₂ t₁ t₂ : ℕ} (h₁ : o₁ < σ) (h₂ : o₂ < σ)
    (h : o₁ + σ * t₁ = o₂ + σ * t₂) : o₁ = o₂ := by
  have := congrArg (· % σ) h
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] using this

private lemma aux (a : ℕ) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧} (hy : LinearIndependent K y) :
    ∀ (n : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U], Module.finrank K U = n →
      (∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) →
      ∀ u : ι → K⟦X⟧, (∀ i, u i ∈ U) →
        ((∑ i, u i * y i ^ p ^ a = 0) → ∀ i, u i = 0) ∧
        (∑ i, u i * y i ^ p ^ a ≠ 0 → ∃ v ∈ U, v ≠ 0 ∧
          ∃ N : ℕ, (∑ i, u i * y i ^ p ^ a).order = (v.order.toNat + p ^ a * N : ℕ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U _ hn hU u hu
  set σ := p ^ a
  by_cases hbot : U = ⊥
  · have h0 : ∀ i, u i = 0 := fun i => by simpa [hbot] using hu i
    simp [h0]
  -- an element `e` of `U` of minimal order `o₀`
  have hex : ∃ o : ℕ, ∃ u ∈ U, u ≠ 0 ∧ u.order = o := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨v.order.toNat, v, hv, hv0, (ENat.natCast_toNat (order_eq_top.not.mpr hv0)).symm⟩
  classical
  set o₀ := Nat.find hex
  obtain ⟨e, he, he0, heo⟩ := Nat.find_spec hex
  have hmin : ∀ v ∈ U, v ≠ 0 → (o₀ : ℕ∞) ≤ v.order := by
    intro v hv hv0
    have hfin : v.order ≠ ⊤ := order_eq_top.not.mpr hv0
    rw [← ENat.natCast_toNat hfin]
    exact_mod_cast Nat.find_min' hex ⟨v, hv, hv0, (ENat.natCast_toNat hfin).symm⟩
  have hγ : coeff o₀ e ≠ 0 := by
    have := coeff_order he0
    rwa [heo, ENat.toNat_natCast] at this
  -- the subspace `U'` of elements of `U` whose coefficient of index `o₀` vanishes
  set U' : Submodule K K⟦X⟧ := U ⊓ LinearMap.ker (coeff o₀)
  have hU'le : U' ≤ U := inf_le_left
  have hU'lt : U' < U := lt_of_le_of_ne hU'le fun h => by
    have : e ∈ U' := h ▸ he
    exact hγ (LinearMap.mem_ker.mp (Submodule.mem_inf.mp this).2)
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le hU'le
  have hrank : Module.finrank K U' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hU'lt
  have hU' : ∀ v ∈ U', v ≠ 0 → v.order < (σ : ℕ) := fun v hv hv0 => hU v (hU'le hv) hv0
  have hU'o : ∀ v ∈ U', v ≠ 0 → (o₀ : ℕ∞) < v.order := by
    intro v hv hv0
    refine lt_of_le_of_ne (hmin v (hU'le hv) hv0) fun h => ?_
    have hc := coeff_order hv0
    rw [← h, ENat.toNat_natCast] at hc
    exact hc (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2)
  -- decompose `u i = c i • e + u' i`
  set c : ι → K := fun i => coeff o₀ (u i) / coeff o₀ e
  set u' : ι → K⟦X⟧ := fun i => u i - c i • e
  have hu' : ∀ i, u' i ∈ U' := by
    intro i
    refine Submodule.mem_inf.mpr ⟨U.sub_mem (hu i) (U.smul_mem _ he), ?_⟩
    simp [u', c, LinearMap.mem_ker, div_mul_cancel₀ _ hγ]
  obtain ⟨ih1, ih2⟩ := ih _ hrank U' rfl hU' u' hu'
  have : CharP K⟦X⟧ p := charP_of_injective_algebraMap (algebraMap K K⟦X⟧).injective p
  set fr := iterateFrobeniusEquiv K p a
  set z : K⟦X⟧ := ∑ i, fr.symm (c i) • y i
  have hzpow : z ^ σ = ∑ i, c i • y i ^ σ := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_pow]
    congr 1
    have := fr.apply_symm_apply (c i)
    rwa [iterateFrobeniusEquiv_def] at this
  have hsplit : ∑ i, u i * y i ^ σ = e * z ^ σ + ∑ i, u' i * y i ^ σ := by
    rw [hzpow, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u', sub_mul, smul_mul_assoc, mul_smul_comm]
    abel
  by_cases hz : z = 0
  · -- all `c i` vanish, so `u = u'`
    have hc0 : ∀ i, c i = 0 := by
      intro i
      have := (Fintype.linearIndependent_iff.mp hy) (fun i => fr.symm (c i)) hz i
      simpa using this
    have huu : ∀ i, u' i = u i := fun i => by simp [u', hc0 i]
    simp only [huu] at ih1 ih2
    refine ⟨ih1, fun hne => ?_⟩
    obtain ⟨v, hv, hv0, N, hN⟩ := ih2 hne
    exact ⟨v, hU'le hv, hv0, N, hN⟩
  · -- the term `e * z ^ σ` has order `o₀ + σ * ord z`
    have hzfin : z.order ≠ ⊤ := order_eq_top.not.mpr hz
    set t := z.order.toNat
    have hA : (e * z ^ σ).order = (o₀ + σ * t : ℕ) := by
      rw [order_mul, order_pow, heo, ← ENat.natCast_toNat hzfin, nsmul_eq_mul]
      push_cast; ring
    have key : ∃ v ∈ U, v ≠ 0 ∧ ∃ N : ℕ,
        (∑ i, u i * y i ^ σ).order = (v.order.toNat + σ * N : ℕ) := by
      rw [hsplit]
      have heord : e.order.toNat = o₀ := by rw [heo, ENat.toNat_natCast]
      by_cases hB : ∑ i, u' i * y i ^ σ = 0
      · exact ⟨e, he, he0, t, by rw [hB, add_zero, hA, heord]⟩
      · obtain ⟨v, hv, hv0, N, hN⟩ := ih2 hB
        have hvfin : v.order ≠ ⊤ := order_eq_top.not.mpr hv0
        have hvlt : v.order.toNat < σ := by
          have := hU' v hv hv0
          rw [← ENat.natCast_toNat hvfin] at this
          exact_mod_cast this
        have hvgt : o₀ < v.order.toNat := by
          have := hU'o v hv hv0
          rw [← ENat.natCast_toNat hvfin] at this
          exact_mod_cast this
        have ho₀σ : o₀ < σ := hvgt.trans hvlt
        have hne : (e * z ^ σ).order ≠ (∑ i, u' i * y i ^ σ).order := by
          rw [hA, hN]
          intro h
          have := eq_of_add_mul_eq ho₀σ hvlt (by exact_mod_cast h)
          omega
        rw [order_add_of_order_ne _ _ hne]
        rcases le_total (e * z ^ σ).order (∑ i, u' i * y i ^ σ).order with hle | hle
        · exact ⟨e, he, he0, t, by rw [min_eq_left hle, hA, heord]⟩
        · exact ⟨v, hU'le hv, hv0, N, by rw [min_eq_right hle, hN]⟩
    refine ⟨fun h0 => ?_, fun _ => key⟩
    obtain ⟨v, -, -, N, hN⟩ := key
    rw [h0, order_zero] at hN
    exact absurd hN (ENat.top_ne_natCast _)

/-- **Independence of Frobenius powers.** Let `K` be a perfect field of characteristic `p`, let
`U ⊆ K⟦X⟧` be a finite-dimensional subspace whose nonzero elements have order `< p ^ a`, and let
`y : ι → K⟦X⟧` be linearly independent over `K`. If `∑ uᵢ yᵢ ^ (p ^ a) = 0` with all `uᵢ ∈ U`,
then every `uᵢ` vanishes. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (a : ℕ) (U : Submodule K K⟦X⟧) [FiniteDimensional K U]
    (hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ a : ℕ)) {ι : Type*} [Fintype ι] {y : ι → K⟦X⟧}
    (hy : LinearIndependent K y) {u : ι → K⟦X⟧} (hu : ∀ i, u i ∈ U)
    (h : ∑ i, u i * y i ^ p ^ a = 0) (i : ι) : u i = 0 :=
  (aux p a hy _ U rfl hU u hu).1 h i

end PowerSeries
-- from Conjectures.AGYStepanov.StepanovUpperBound.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
The dimension count uses a finite vector of coefficients instead of a
polynomial submodule, to avoid an elaboration issue with instance diamonds.
-/


/-!
# Stepanov's upper bound for the points of a plane curve

Let `K` be an algebraically closed field of characteristic `p`, `q = p ^ e`, and let `Ψ ∈ K[X][Y]`
be monic and irreducible of `Y`-degree `m` with `∂Ψ/∂Y ≠ 0`. Let `R, D ∈ K[X][Y]` describe a
(possibly twisted) Frobenius: consider the points `P = (a, b)` of `Ψ = 0` with
`∂Ψ/∂Y (P) ≠ 0`, `a ^ q = a`, `D(P) ≠ 0` and `D(P) b ^ q = R(P)`. For `R = Y` and `D = 1` these
are the smooth `𝔽_q`-points of the curve. Stepanov's method, in the form combining Bombieri's
`ρ`-th powers (`ρ = p ^ ⌊e/2⌋`) with derivatives of order `< p` along the curve, bounds the number
of such points by `q + O(√q)`, the implied constant depending only on `m`, the weight `w` of `Ψ`
and the degrees of `R` and `D`.

## Main results

* `Polynomial.Bivariate.le_order_branchEval_sum_mul_pow`: the auxiliary function vanishes to
  order `k` at each point.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- If the power series `β` has constant coefficient `b`, then the constant coefficient of
`branchEval a β g` is the value `g(a, b)`. -/
theorem constantCoeff_branchEval {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (g : K[X][Y]) :
    PowerSeries.constantCoeff (branchEval a β g) = g.evalEval a b := by
  rw [branchEval_apply, constantCoeff_eval_map_aeval_C_add_X, hβ0]

/-- The twisted derivative `G ↦ u * G'` as a `K`-linear map. -/
noncomputable def twistedDerivative (u : PowerSeries K) : PowerSeries K →ₗ[K] PowerSeries K :=
  LinearMap.mulLeft K u ∘ₗ (PowerSeries.derivative (R := K)).toLinearMap

/-- The `j`-th iterate of `G ↦ u * G'` is the `j`-th power of `twistedDerivative u`. -/
theorem iterate_twistedDerivative (u : PowerSeries K) (j : ℕ) (G : PowerSeries K) :
    (fun G => u * PowerSeries.derivative (R := K) G)^[j] G = (twistedDerivative u ^ j) G := by
  rw [Module.End.pow_apply]; rfl

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The inverse of the `e`-fold Frobenius is a `p ^ e`-th root. -/
private theorem pow_iterateFrobeniusEquiv_symm (e : ℕ) (x : K) :
    ((iterateFrobeniusEquiv K p e).symm x) ^ p ^ e = x := by
  have := (iterateFrobeniusEquiv K p e).apply_symm_apply x
  rwa [iterateFrobeniusEquiv_def] at this

/-- **The auxiliary function vanishes to order `k`.** Let `(a₀, b₀)` be a point of `Ψ = 0` with
`∂Ψ/∂Y ≠ 0` there, and `β` the branch through it. Let `q = p ^ (a + b)`, `ρ = p ^ a`,
`σ = p ^ b`, and suppose `F i (P) = λ · W i (P) ^ q` with `λ ≠ 0`. If for every `j < k`
(`k ≤ p`, `k ρ ≤ q`) the combination `∑ (δ_Ψ ^ j v i) ^ ρ F i` vanishes at `P`, then
`∑ v i · W i ^ σ` vanishes to order at least `k` along the branch. -/
theorem le_order_branchEval_sum_mul_pow {Ψ : K[X][Y]} {a₀ b₀ : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b₀) (hβ : branchEval a₀ β Ψ = 0)
    (hP : (derivative Ψ).evalEval a₀ b₀ ≠ 0) {ι : Type*} [Fintype ι] (v W F : ι → K[X][Y])
    {a b k : ℕ} (hk : k ≤ p) (hkq : k * p ^ a ≤ p ^ (a + b)) {lam : K} (hlam : lam ≠ 0)
    (hF : ∀ i, (F i).evalEval a₀ b₀ = lam * (W i).evalEval a₀ b₀ ^ p ^ (a + b))
    (hE : ∀ j < k, (∑ i, ((curveDeriv Ψ)^[j] (v i)) ^ p ^ a * F i).evalEval a₀ b₀ = 0) :
    (k : ℕ∞) ≤ (branchEval a₀ β (∑ i, v i * W i ^ p ^ b)).order := by
  classical
  have : CharP (PowerSeries K) p :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p
  set ι₀ := branchEval a₀ β
  set ρ := p ^ a
  set q := p ^ (a + b)
  have hρ0 : 0 < ρ := pow_pos (Fact.out : p.Prime).pos a
  have hq : q = p ^ b * ρ := by simp only [q, ρ, pow_add, mul_comm]
  have hconst : ∀ g, PowerSeries.constantCoeff (ι₀ g) = g.evalEval a₀ b₀ :=
    constantCoeff_branchEval hβ0
  set fr := iterateFrobeniusEquiv K p a
  have hfr : ∀ x : K, (fr.symm x) ^ ρ = x := pow_iterateFrobeniusEquiv_symm p a
  set c : ι → K := fun i => (W i).evalEval a₀ b₀ ^ q
  set γ : ι → K := fun i => fr.symm (c i)
  set G : PowerSeries K := ∑ i, γ i • ι₀ (v i)
  -- `(ι₀ g) ^ ρ = ∑ ι₀ (v i) ^ ρ * ι₀ (W i) ^ q`
  have h1 : (ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ = ∑ i, ι₀ (v i) ^ ρ * ι₀ (W i) ^ q := by
    rw [← map_pow, sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, map_mul, map_pow, map_pow, hq, mul_comm (p ^ b)]
  -- `G ^ ρ = ∑ ι₀ (v i) ^ ρ * C (c i)`
  have h3 : G ^ ρ = ∑ i, ι₀ (v i) ^ ρ * PowerSeries.C (c i) := by
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [_root_.smul_pow, hfr, PowerSeries.smul_eq_C_mul, mul_comm]
  -- the difference has order at least `q`
  have hdiff : (q : ℕ∞) ≤ ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ - G ^ ρ).order := by
    rw [h1, h3, ← Finset.sum_sub_distrib]
    refine PowerSeries.nat_le_order _ _ fun d hd => ?_
    have hdvd : (PowerSeries.X : PowerSeries K) ^ q ∣
        ∑ i, (ι₀ (v i) ^ ρ * ι₀ (W i) ^ q - ι₀ (v i) ^ ρ * PowerSeries.C (c i)) := by
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub]
      refine Dvd.dvd.mul_left ?_ _
      have hX : (PowerSeries.X : PowerSeries K) ∣ ι₀ (W i) - PowerSeries.C ((W i).evalEval a₀ b₀) :=
        PowerSeries.X_dvd_iff.mpr (by simp [hconst])
      rw [show PowerSeries.C (c i) = (PowerSeries.C ((W i).evalEval a₀ b₀)) ^ q by
        simp [c, map_pow], ← sub_pow_char_pow]
      exact pow_dvd_pow_of_dvd hX q
    exact PowerSeries.X_pow_dvd_iff.mp hdvd d hd
  -- `G` vanishes to order `k`
  have hG : (k : ℕ∞) ≤ G.order := by
    refine PowerSeries.nat_le_order_of_constantCoeff_iterate_eq_zero
      (u := ι₀ (derivative Ψ)) (by rw [hconst]; exact hP) G (fun t ht htk => ?_) fun j hj => ?_
    · intro h0
      rw [CharP.cast_eq_zero_iff K p] at h0
      exact absurd (Nat.le_of_dvd ht h0) (by omega)
    · have hit : (fun G => ι₀ (derivative Ψ) * PowerSeries.derivative (R := K) G)^[j] G =
          ∑ i, γ i • ι₀ ((curveDeriv Ψ)^[j] (v i)) := by
        rw [iterate_twistedDerivative, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← iterate_twistedDerivative, ← branchEval_iterate_curveDeriv hβ]
      rw [hit, map_sum]
      simp only [PowerSeries.smul_eq_C_mul, map_mul, PowerSeries.constantCoeff_C, hconst]
      set s := ∑ i, γ i * ((curveDeriv Ψ)^[j] (v i)).evalEval a₀ b₀
      have hs : lam * s ^ ρ = 0 := by
        rw [sum_pow_char_pow, Finset.mul_sum]
        have := hE j hj
        simp only [evalEval_finsetSum, evalEval_mul, evalEval_pow, hF] at this
        rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, hfr]
        ring
      exact pow_eq_zero_iff (n := ρ) hρ0.ne' |>.mp
        ((mul_eq_zero.mp hs).resolve_left hlam)
  -- conclude
  have hGρ : ((k * ρ : ℕ) : ℕ∞) ≤ (G ^ ρ).order := by
    rw [PowerSeries.order_pow, nsmul_eq_mul, mul_comm]
    push_cast
    exact mul_le_mul_right hG _
  have hsum : ((k * ρ : ℕ) : ℕ∞) ≤ ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ).order := by
    have := PowerSeries.min_order_le_order_add (G ^ ρ)
      ((ι₀ (∑ i, v i * W i ^ p ^ b)) ^ ρ - G ^ ρ)
    rw [add_sub_cancel] at this
    refine le_trans (le_min hGρ (le_trans (by exact_mod_cast hkq) hdiff)) this
  rw [PowerSeries.order_pow, nsmul_eq_mul] at hsum
  generalize (ι₀ (∑ i, v i * W i ^ p ^ b)).order = o at hsum ⊢
  cases o with
  | top => exact le_top
  | coe n =>
    have : k * ρ ≤ ρ * n := by exact_mod_cast hsum
    exact_mod_cast Nat.le_of_mul_le_mul_left (by linarith) hρ0


section Auxiliary

/-- Elements of the span of monomials `Xⁱ Yʲ` with `j < m` and `i + w j ≤ n` have `Y`-degree
`< m` and weighted degree `≤ n`. -/
theorem degree_lt_and_weightedDegreeLE_of_mem_span {ι : Type*} {f : ι → ℕ × ℕ} {m w n : ℕ}
    (hf : ∀ i, (f i).2 < m ∧ (f i).1 + w * (f i).2 ≤ n) {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun i => (monomialXY (f i) : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w n h := by
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨?_, WeightedDegreeLE.monomialXY (hf i).2⟩
    simp only [monomialXY]
    rw [degree_C_mul_X_pow _ (pow_ne_zero _ X_ne_zero)]
    exact_mod_cast (hf i).1
  | zero => exact ⟨by simp, WeightedDegreeLE.zero⟩
  | add x y _ _ hx hy => exact ⟨(degree_add_le _ _).trans_lt (max_lt hx.1 hy.1), hx.2.add hy.2⟩
  | smul c x _ hx => exact ⟨(degree_smul_le _ _).trans_lt hx.1, hx.2.smul c⟩

/-- Monomials attached to an injective family of exponents are linearly independent. -/
theorem eq_zero_of_sum_smul_monomialXY_eq_zero' {ι : Type*} [Fintype ι] {f : ι → ℕ × ℕ}
    (hf : Function.Injective f) {c : ι → K}
    (h : ∑ i, c i • (monomialXY (f i) : K[X][Y]) = 0) (i : ι) : c i = 0 := by
  classical
  have := congrArg (fun g : K[X][Y] => (g.coeff (f i).2).coeff (f i).1) h
  simp only [finsetSum_coeff, coeff_smul, smul_eq_mul, coeff_coeff_monomialXY, Prod.mk.eta,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
  rwa [Finset.sum_eq_single i (fun j _ hj => ite_eq_right (hf.ne hj)) (by simp),
    ite_eq_left rfl] at this

/-- A monic irreducible `Ψ ∈ K[X][Y]` with `∂Ψ/∂Y ≠ 0` over an algebraically closed field has a
point where `∂Ψ/∂Y` does not vanish. -/
theorem exists_simple_point [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic) (hirr : Irreducible Ψ)
    (hder : derivative Ψ ≠ 0) :
    ∃ a b : K, Ψ.evalEval a b = 0 ∧ (derivative Ψ).evalEval a b ≠ 0 := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hndvd : ¬ Ψ ∣ derivative Ψ := fun h =>
    (natDegree_derivative_lt hdeg).not_ge (natDegree_le_of_dvd h hder)
  have hres := resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hndvd
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (resultant Ψ (derivative Ψ)).roots.toFinset
  have hra : (resultant Ψ (derivative Ψ)).eval a ≠ 0 := fun h0 =>
    ha (Multiset.mem_toFinset.mpr ((mem_roots hres).mpr h0))
  have hmon : (Ψ.map (evalRingHom a)).Monic := hΨ.map _
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (Ψ.map (evalRingHom a))
    (by rw [degree_eq_natDegree hmon.ne_zero, hΨ.natDegree_map]; exact_mod_cast hdeg)
  have hb' : Ψ.evalEval a b = 0 := by rwa [IsRoot, map_evalRingHom_eval] at hb
  refine ⟨a, b, hb', fun h1 => hra ?_⟩
  obtain ⟨u, v, -, -, huv⟩ := exists_mul_add_mul_eq_C_resultant Ψ (derivative Ψ) le_rfl le_rfl
    (Or.inl hdeg)
  have := congrArg (evalEval a b) huv
  simpa [evalEval_add, evalEval_mul, evalEval_C, hb', h1] using this.symm

/-- Along a branch of `Ψ = 0`, a polynomial `g` with `Res_Y(Ψ, g) ≠ 0` vanishes to order at most
`deg Res_Y(Ψ, g)`. -/
theorem order_branchEval_le {Ψ g : K[X][Y]} (hΨ : Ψ.Monic) {a b : K} {β : PowerSeries K}
    (hβ0 : PowerSeries.constantCoeff β = b) (hβ : branchEval a β Ψ = 0)
    (hres : resultant Ψ g ≠ 0) :
    (branchEval a β g).order ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
  have := sum_order_le_natDegree_resultant hΨ {(a, b)} (fun _ => β)
    (fun P hP => by
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨hβ0, by rw [← branchEval_apply]; exact hβ⟩) hres
  simpa [branchEval_apply] using this

end Auxiliary


section Construction

/-- The monomial `Xⁱ Yʲ` indexed by `(i, j) ∈ Fin (A + 1) × Fin m`. -/
noncomputable abbrev monoFin {A m : ℕ} (x : Fin (A + 1) × Fin m) : K[X][Y] :=
  monomialXY ((x.1 : ℕ), (x.2 : ℕ))

/-- The map `Fin (A + 1) × Fin m → ℕ × ℕ` taking `(i, j)` to `((i : ℕ), (j : ℕ))` is injective. -/
theorem injective_val_prod {A m : ℕ} :
    Function.Injective fun x : Fin (A + 1) × Fin m => ((x.1 : ℕ), (x.2 : ℕ)) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

/-- The exponents of a `monoFin` monomial satisfy `i + w j ≤ A + w (m - 1)`. -/
private theorem fin_add_mul_le {A m : ℕ} (w : ℕ) (x : Fin (A + 1) × Fin m) :
    (x.1 : ℕ) + w * (x.2 : ℕ) ≤ A + w * (m - 1) := by
  have := x.1.2; have := x.2.2
  have : w * (x.2 : ℕ) ≤ w * (m - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Elements of the span of the `monoFin` monomials have `Y`-degree `< m` and weighted degree
`≤ A + w (m - 1)`. -/
private theorem degree_lt_and_weightedDegreeLE_of_mem_span_monoFin {A m : ℕ} (w : ℕ)
    {h : K[X][Y]}
    (hh : h ∈ Submodule.span K (Set.range fun x : Fin (A + 1) × Fin m => (monoFin x : K[X][Y]))) :
    h.degree < m ∧ WeightedDegreeLE w (A + w * (m - 1)) h :=
  degree_lt_and_weightedDegreeLE_of_mem_span (f := fun x : Fin (A + 1) × Fin m => (x.1.1, x.2.1))
    (fun x => ⟨x.2.2, fin_add_mul_le w x⟩) hh

/-- The polynomial `Xⁱ Rʲ D^{m-1-j}`, whose value at a twisted Frobenius point `P` is
`D(P)^{m-1} (Xⁱ Yʲ)(P)^q`. -/
noncomputable def frobModel (R D : K[X][Y]) (m : ℕ) (x : ℕ × ℕ) : K[X][Y] :=
  C (X ^ x.1) * R ^ x.2 * D ^ (m - 1 - x.2)

/-- If `R` and `D` have weighted degree at most `r`, `x.2 < m` and `x.1 ≤ A`, then
`frobModel R D m x` has weighted degree at most `A + r (m - 1)`. -/
theorem WeightedDegreeLE.frobModel {R D : K[X][Y]} {w r m : ℕ} (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {x : ℕ × ℕ} (hx : x.2 < m) {A : ℕ} (hA : x.1 ≤ A) :
    WeightedDegreeLE w (A + r * (m - 1)) (frobModel R D m x) := by
  have h1 : WeightedDegreeLE w A (Polynomial.C (X ^ x.1) : K[X][Y]) :=
    WeightedDegreeLE.C ((natDegree_X_pow_le _).trans hA)
  refine ((h1.mul (hR.pow x.2)).mul (hD.pow (m - 1 - x.2))).mono (le_of_eq ?_)
  rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The auxiliary polynomial.** If the number of unknowns exceeds the number of linear
conditions, there are `v ι` in the span of the monomials `Xⁱ Yʲ` (`i ≤ aV`, `j < m`), not all
zero, such that `Ψ` divides `∑ (δ_Ψ ^ j v ι) ^ ρ · Xⁱ Rʲ D^{m-1-j}` for every `j < k`. -/
theorem exists_auxiliary {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hm0 : 0 < m) (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a k aV aW : ℕ}
    (hcount : k * (m * (p ^ a * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
      (m * (aW + 1)) * (m * (aV + 1))) :
    ∃ v : Fin (aW + 1) × Fin m → K[X][Y],
      (∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β)) ∧
      (∃ ι, v ι ≠ 0) ∧
      ∀ j < k, Ψ ∣ ∑ ι, ((curveDeriv Ψ)^[j] (v ι)) ^ p ^ a *
        frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ)) := by
  classical
  set nV := aV + w * (m - 1)
  set N := p ^ a * (nV + (k - 1) * (w * m)) + (aW + r * (m - 1))
  let vec : ℕ → (Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K[X][Y] := fun j x =>
    ((curveDeriv Ψ)^[j] (monoFin x.2)) ^ p ^ a * frobModel R D m ((x.1.1 : ℕ), (x.1.2 : ℕ))
  let Lj : ℕ → ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) →ₗ[K] K[X][Y] := fun j =>
    ((modByMonicHom Ψ).restrictScalars K) ∘ₗ ∑ x, (LinearMap.proj x).smulRight (vec j x)
  have hLj : ∀ j d, Lj j d = (∑ x, d x • vec j x) %ₘ Ψ := by
    intro j d
    simp [Lj, modByMonicHom]
  have hΨw' : WeightedDegreeLE w (w * Ψ.natDegree) Ψ := hm ▸ hΨw
  have hvec : ∀ j < k, ∀ x, WeightedDegreeLE w N (vec j x) := by
    intro j hj x
    have h1 : WeightedDegreeLE w nV (monoFin x.2 : K[X][Y]) :=
      WeightedDegreeLE.monomialXY (fin_add_mul_le w x.2)
    have h2 := (WeightedDegreeLE.iterate_curveDeriv hΨw h1 j).pow (p ^ a)
    have h3 := WeightedDegreeLE.frobModel (K := K) hR hD (m := m) (x := ((x.1.1 : ℕ), (x.1.2 : ℕ)))
      x.1.2.2 (A := aW) (by have := x.1.1.2; simp only; omega)
    refine (h2.mul h3).mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have hdeg : ∀ j < k, ∀ d, (Lj j d).natDegree < m ∧
      ∀ i, ((Lj j d).coeff i).natDegree ≤ N := by
    intro j hj d
    rw [hLj]
    have hsum : WeightedDegreeLE w N (∑ x, d x • vec j x) :=
      WeightedDegreeLE.sum _ fun x _ => (hvec j hj x).smul _
    have hred := WeightedDegreeLE.modByMonic hΨ hΨw' hsum
    refine ⟨?_, hred.coeff_natDegree_le⟩
    have hΨ1 : Ψ ≠ 1 := fun h => by rw [h, natDegree_one] at hm; omega
    exact (natDegree_modByMonic_lt _ hΨ hΨ1).trans_eq hm
  let cxy (i j : ℕ) : K[X][Y] →ₗ[K] K := (lcoeff K i).comp ((lcoeff K[X] j).restrictScalars K)
  let L : ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) →ₗ[K]
      (Fin k × (Fin (N + 1) × Fin m) → K) :=
    LinearMap.pi fun j => (cxy j.2.1 j.2.2).comp (Lj j.1)
  have hfin : Module.finrank K (Fin k × (Fin (N + 1) × Fin m) → K) <
      Module.finrank K ((Fin (aW + 1) × Fin m) × (Fin (aV + 1) × Fin m) → K) := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_prod]
    calc k * ((N + 1) * m) = k * (m * (N + 1)) := by ring
      _ < (m * (aW + 1)) * (m * (aV + 1)) := hcount
      _ = (aW + 1) * m * ((aV + 1) * m) := by ring
  have hker : L.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    exact hfin
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hdvd : ∀ j < k, Ψ ∣ ∑ x, d x • vec j x := by
    intro j hj
    have h0 := LinearMap.mem_ker.mp hd
    have h1 : Lj j d = 0 := by
      apply Polynomial.ext; intro z
      apply Polynomial.ext; intro i
      rw [coeff_zero, coeff_zero]
      by_cases hz : z < m
      · by_cases hi : i < N + 1
        · have hh := congrFun h0 (⟨j, hj⟩, ⟨i, hi⟩, ⟨z, hz⟩)
          simpa only [L, cxy, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
            lcoeff_apply, Pi.zero_apply] using hh
        · exact coeff_eq_zero_of_natDegree_lt ((hdeg j hj d).2 z |>.trans_lt (by omega))
      · rw [coeff_eq_zero_of_natDegree_lt ((hdeg j hj d).1.trans_le (by omega)), coeff_zero]
    rw [hLj] at h1
    exact (modByMonic_eq_zero_iff_dvd hΨ).mp h1
  set fr := iterateFrobeniusEquiv K p a
  have hfr : ∀ x : K, (fr.symm x) ^ p ^ a = x := pow_iterateFrobeniusEquiv_symm p a
  let v : Fin (aW + 1) × Fin m → K[X][Y] := fun ι => ∑ β, fr.symm (d (ι, β)) • monoFin β
  refine ⟨v, fun ι => Submodule.sum_mem _ fun β _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩), ?_, fun j hj => ?_⟩
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hd0
    refine ⟨x.1, fun h0 => hx ?_⟩
    have := eq_zero_of_sum_smul_monomialXY_eq_zero' (K := K) injective_val_prod h0 x.2
    rwa [Prod.mk.eta, map_eq_zero_iff _ fr.symm.injective] at this
  · convert hdvd j hj using 1
    rw [show (∑ x, d x • vec j x) = ∑ ι, ∑ β, d (ι, β) • vec j (ι, β) from
      Fintype.sum_prod_type _]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [v, vec, ← Module.End.coe_pow, map_sum, map_smul, sum_pow_char_pow, _root_.smul_pow, hfr,
      Finset.sum_mul, smul_mul_assoc]


/-- **The auxiliary function is nonzero on the curve.** If the `v ι` lie in the span of the
monomials `Xⁱ Yʲ` (`i ≤ aV`, `j < m`), are not all zero, and `m (aV + w (m - 1)) < σ = p ^ b`,
then `Ψ` does not divide `∑ v ι · (Xⁱ Yʲ) ^ σ`, so their resultant is nonzero. This is
Bombieri's independence argument at a simple point of the curve. -/
theorem resultant_ne_zero_auxiliary [IsAlgClosed K] {Ψ : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) {b aV aW : ℕ} (hV : m * (aV + w * (m - 1)) < p ^ b)
    (v : Fin (aW + 1) × Fin m → K[X][Y])
    (hv : ∀ ι, v ι ∈ Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => monoFin β))
    (hv0 : ∃ ι, v ι ≠ 0) :
    resultant Ψ (∑ ι, v ι * monoFin ι ^ p ^ b) ≠ 0 := by
  classical
  obtain ⟨a₀, b₀, h0, h1⟩ := exists_simple_point hΨ hirr hder
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_powerSeries_root_of_simple_root hΨ h0 h1
  have hβ' : branchEval a₀ β₀ Ψ = 0 := by rw [branchEval_apply]; exact hβ
  set ι₀ := branchEval a₀ β₀
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have key : ∀ h : K[X][Y], h ≠ 0 → h.degree < m →
      ι₀ h ≠ 0 ∧ (ι₀ h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := by
    intro h hh hlt
    have hres : resultant Ψ h ≠ 0 := by
      refine resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg fun hd => ?_
      have h1 := natDegree_le_of_dvd hd hh
      have h2 := (natDegree_lt_iff_degree_lt hh).mpr hlt
      omega
    have hord := order_branchEval_le hΨ hβ₀ hβ' hres
    refine ⟨fun h0' => ?_, hord⟩
    rw [h0', PowerSeries.order_zero] at hord
    exact absurd hord (by simp)
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  let ι₀L : K[X][Y] →ₗ[K] PowerSeries K :=
    { toFun := ι₀, map_add' := map_add ι₀, map_smul' := branchEval_smul a₀ β₀ }
  set V := Submodule.span K (Set.range fun β : Fin (aV + 1) × Fin m => (monoFin β : K[X][Y]))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  set U := V.map ι₀L
  have hspanV : ∀ h ∈ V, h.degree < m ∧ WeightedDegreeLE w (aV + w * (m - 1)) h :=
    fun h hh => degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w hh
  have hU : ∀ u ∈ U, u ≠ 0 → u.order < (p ^ b : ℕ) := by
    intro u hu hu0
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hu
    have hh0 : h ≠ 0 := by rintro rfl; exact hu0 (map_zero _)
    obtain ⟨hlt, hw⟩ := hspanV h hh
    have hb : (resultant Ψ h).natDegree ≤ m * (aV + w * (m - 1)) :=
      (natDegree_resultant_le_of_weightedDegree_le hΨw' hw).trans_eq (by rw [hm])
    calc (ι₀L h).order ≤ ((resultant Ψ h).natDegree : ℕ∞) := (key h hh0 hlt).2
      _ ≤ ((m * (aV + w * (m - 1)) : ℕ) : ℕ∞) := by exact_mod_cast hb
      _ < ((p ^ b : ℕ) : ℕ∞) := by exact_mod_cast hV
  have hy : LinearIndependent K fun ι : Fin (aW + 1) × Fin m => ι₀ (monoFin ι) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have hc' : ι₀ (∑ ι, c ι • monoFin ι) = 0 := by
      rw [map_sum, Finset.sum_congr rfl fun i _ => branchEval_smul a₀ β₀ (c i) (monoFin i)]
      exact hc
    by_cases hz : ∑ ι, c ι • (monoFin ι : K[X][Y]) = 0
    · exact eq_zero_of_sum_smul_monomialXY_eq_zero' injective_val_prod hz i
    · have hlt := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w
        (h := ∑ ι, c ι • monoFin ι) (Submodule.sum_mem _ fun ι _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ι, rfl⟩))).1
      exact absurd hc' (key _ hz hlt).1
  intro hres0
  have hdvd : Ψ ∣ ∑ ι, v ι * monoFin ι ^ p ^ b := by
    by_contra hnd
    exact resultant_ne_zero_of_irreducible_of_not_dvd hirr hdeg hnd hres0
  have hzero : ∑ ι, ι₀ (v ι) * ι₀ (monoFin ι) ^ p ^ b = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    have := congrArg ι₀ ht
    simpa [map_sum, map_mul, map_pow, hβ'] using this
  obtain ⟨ι, hι⟩ := hv0
  have := PowerSeries.eq_zero_of_sum_mul_pow_eq_zero p b U hU hy
    (u := fun ι => ι₀ (v ι)) (fun ι => Submodule.mem_map_of_mem (hv ι)) hzero ι
  exact (key _ hι (hspanV _ (hv ι)).1).1 this

/-- **Stepanov's bound, in counting form.** With the parameters `ρ = p ^ a`, `σ = p ^ b`,
`q = ρ σ`, `k ≤ p`, `k ρ ≤ q`, the degree bounds `aV`, `aW` subject to `m (aV + w (m-1)) < σ`
and to the dimension count `hcount`, every finite set `S` of twisted Frobenius points of `Ψ = 0`
at which `∂Ψ/∂Y ≠ 0` satisfies `k · #S ≤ m (aV + w (m - 1) + σ (aW + w (m - 1)))`. -/
theorem card_mul_le_of_stepanov [IsAlgClosed K] {Ψ R D : K[X][Y]} (hΨ : Ψ.Monic)
    (hirr : Irreducible Ψ) (hder : derivative Ψ ≠ 0) {m w r : ℕ} (hm : Ψ.natDegree = m)
    (hΨw : WeightedDegreeLE w (w * m) Ψ) (hR : WeightedDegreeLE w r R)
    (hD : WeightedDegreeLE w r D) {a b k aV aW : ℕ} (hk : k ≤ p)
    (hkq : k * p ^ a ≤ p ^ (a + b)) (hV : m * (aV + w * (m - 1)) < p ^ b)
    (hcount : k * (m * (p ^ a * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
      (m * (aW + 1)) * (m * (aV + 1)))
    (S : Finset (K × K))
    (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
      P.1 ^ p ^ (a + b) = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
      D.evalEval P.1 P.2 * P.2 ^ p ^ (a + b) = R.evalEval P.1 P.2) :
    k * S.card ≤ m * (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) := by
  classical
  have hdeg : Ψ.natDegree ≠ 0 := (hΨ.natDegree_pos.mpr hirr.ne_one).ne'
  have hm0 : 0 < m := by omega
  obtain ⟨v, hv, hv0, hE⟩ := exists_auxiliary p hΨ hm hm0 hΨw hR hD hcount
  obtain ⟨g, hg⟩ : ∃ g, g = ∑ ι, v ι * monoFin ι ^ p ^ b := ⟨_, rfl⟩
  have hres : resultant Ψ g ≠ 0 :=
    hg ▸ resultant_ne_zero_auxiliary p hΨ hirr hder hm hΨw hV v hv hv0
  choose! βf hβf using fun P (hP : P ∈ S) =>
    exists_powerSeries_root_of_simple_root hΨ (hS P hP).1 (hS P hP).2.1
  have hord : ∀ P ∈ S, (k : ℕ∞) ≤ (branchEval P.1 (βf P) g).order := by
    intro P hP
    obtain ⟨h0, h1, hq, hD0, hRD⟩ := hS P hP
    have hβ : branchEval P.1 (βf P) Ψ = 0 := by rw [branchEval_apply]; exact (hβf P hP).2
    rw [hg]
    refine le_order_branchEval_sum_mul_pow p (hβf P hP).1 hβ h1 v (fun ι => monoFin ι)
      (fun ι => frobModel R D m ((ι.1 : ℕ), (ι.2 : ℕ))) hk hkq
      (lam := D.evalEval P.1 P.2 ^ (m - 1)) (pow_ne_zero _ hD0) (fun ι => ?_) (fun j hj => ?_)
    · have hl : (ι.2 : ℕ) + (m - 1 - ι.2) = m - 1 := by have := ι.2.2; omega
      simp only [frobModel, monoFin, monomialXY, evalEval_mul, evalEval_pow, evalEval_C,
        eval_pow, eval_X, evalEval_X, ← hRD, mul_pow, ← pow_mul]
      have hD' : D.evalEval P.1 P.2 ^ (m - 1) =
          D.evalEval P.1 P.2 ^ (ι.2 : ℕ) * D.evalEval P.1 P.2 ^ (m - 1 - ι.2) := by
        rw [← pow_add, hl]
      rw [pow_mul' P.1, hq, mul_comm (ι.2 : ℕ) (p ^ (a + b)), hD']
      ring
    · obtain ⟨t, ht⟩ := hE j hj
      rw [ht, evalEval_mul, h0, zero_mul]
  have hsum := sum_order_le_natDegree_resultant hΨ S βf hβf hres
  simp only [← branchEval_apply] at hsum
  have hlow : (S.card • (k : ℕ∞)) ≤ ∑ P ∈ S, (branchEval P.1 (βf P) g).order :=
    Finset.card_nsmul_le_sum S _ _ hord
  have hΨw' : ∀ i, Ψ.coeff i ≠ 0 → (Ψ.coeff i).natDegree + w * i ≤ w * Ψ.natDegree :=
    hm ▸ hΨw
  have hgw : WeightedDegreeLE w (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) g := by
    rw [hg]
    refine WeightedDegreeLE.sum _ fun ι _ => ?_
    have h1 := (degree_lt_and_weightedDegreeLE_of_mem_span_monoFin w (hv ι)).2
    have h2 : WeightedDegreeLE w (aW + w * (m - 1)) (monoFin ι : K[X][Y]) :=
      WeightedDegreeLE.monomialXY (fin_add_mul_le w ι)
    exact h1.mul (h2.pow _)
  have hdegR : (resultant Ψ g).natDegree ≤
      m * (aV + w * (m - 1) + p ^ b * (aW + w * (m - 1))) :=
    (natDegree_resultant_le_of_weightedDegree_le hΨw' hgw).trans_eq (by rw [hm])
  have h1 : ((S.card * k : ℕ) : ℕ∞) ≤ ((resultant Ψ g).natDegree : ℕ∞) := by
    refine le_trans (le_of_eq ?_) (hlow.trans hsum)
    simp [nsmul_eq_mul]
  have h2 : S.card * k ≤ (resultant Ψ g).natDegree := ENat.natCast_le_natCast.mp h1
  rw [mul_comm k]
  exact h2.trans hdegR

end Construction

end Polynomial.Bivariate
-- from Conjectures.AGYStepanov.PlaneCurvePointUpperBound.lean
/-
Vendored from AxiomMath/Stacks at f56a316ddf7a930906d88b78d6f9a2668cffd0cf under Apache-2.0.
See LICENSE and SOURCES.md in this directory. The source module was relocated
and imports inside this closure were adjusted to the new module paths.
Local changes also expose the parameter argument with its sharper threshold.
-/


/-!
# The upper bound `q + O(√q)` for the Frobenius points of a plane curve

Let `K` be an algebraically closed field of characteristic `p`, `q = p ^ e` with `e ≥ 1`, and
`Ψ ∈ K[X][Y]` monic irreducible of `Y`-degree `m` and weight `w` (that is, the coefficient of
`Yⁱ` has degree `≤ w (m - i)`), with `∂Ψ/∂Y ≠ 0`. For `R, D` of weighted degree `≤ r`, the points
`P = (a, b)` of `Ψ = 0` with `∂Ψ/∂Y(P) ≠ 0`, `a ^ q = a`, `D(P) ≠ 0` and `D(P) b ^ q = R(P)`
number at most `q + C √q`, where `C` depends only on `m`, `w` and `r`.

This is `Polynomial.Bivariate.card_mul_le_of_stepanov` with the parameters
`ρ = p ^ ⌊e/2⌋`, `σ = p ^ ⌈e/2⌉`, `k = 1` if `e` is even and `k = ⌊√p⌋` if `e` is odd, and
`aV ≈ σ/m`, `aW ≈ kρ/m`; small `q` are covered by the trivial bound `m q`.

## Main results

* `Polynomial.Bivariate.card_le_mul_of_frobenius`: the trivial bound `#S ≤ q m`.
* `Polynomial.Bivariate.exists_card_le_add_mul_sqrt`: the bound `#S ≤ q + C √q`.
-/


open Polynomial
open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

variable {K : Type*} [Field K]

/-- **The trivial bound.** Points of `Ψ = 0` whose first coordinate satisfies `a ^ q = a`
(`q ≥ 2`) number at most `q · deg_Y Ψ`. -/
theorem card_le_mul_of_frobenius {Ψ : K[X][Y]} (hΨ : Ψ.Monic) {q : ℕ} (hq : 1 < q)
    (S : Finset (K × K)) (hS : ∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ P.1 ^ q = P.1) :
    S.card ≤ q * Ψ.natDegree := by
  classical
  have hX : (X ^ q - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  refine (card_le_card_mul_of_fibres (X ^ q - X : K[X]).roots.toFinset S
    (fun a => Ψ.map (evalRingHom a)) (D := Ψ.natDegree) (fun P hP => ⟨?_, ?_, ?_⟩)
    (fun a _ => natDegree_map_le)).trans (Nat.mul_le_mul_right _ ?_)
  · refine Multiset.mem_toFinset.mpr ((mem_roots hX).mpr ?_)
    simp [(hS P hP).2]
  · exact (hΨ.map _).ne_zero
  · rw [IsRoot, map_evalRingHom_eval]
    exact (hS P hP).1
  · exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq K hq).le)

/-- Floor division by `m > 0` is sandwiched: `m * (n / m) ≤ n < m * (n / m) + m`. -/
private theorem mul_div_bounds {m : ℕ} (hm : 0 < m) (n : ℕ) :
    m * (n / m) ≤ n ∧ n < m * (n / m) + m :=
  ⟨Nat.mul_div_le _ _, by simpa [mul_add_one] using Nat.lt_mul_div_succ n hm⟩

/-- The parameter proof only needs an upper bound on the product `2*k*B`,
not the stronger sufficient condition `4*B^2 ≤ σ`. -/
theorem stepanov_parameters_with_threshold (m w r : ℕ) (hm : 0 < m) (ρ σ k : ℕ)
    (_hk : 1 ≤ k) (_hρ1 : 1 ≤ ρ) (hkρ : k ^ 2 * ρ ≤ σ) :
    let A := m * (w * (m - 1) + 1)
    let c := A + w * m ^ 2 + 1
    let B := c + m * (r * m + 1)
    2 * (A * (c + 1)) + 1 ≤ σ → 2 * (k * B) ≤ σ → ∃ aV aW : ℕ,
      m * (aV + w * (m - 1)) < σ ∧
      k * (m * (ρ * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
        (m * (aW + 1)) * (m * (aV + 1)) ∧
      m * (aV + w * (m - 1) + σ * (aW + w * (m - 1))) ≤
        k * ρ * σ + σ * (1 + c + m * (w * (m - 1))) := by
  dsimp only
  set A := m * (w * (m - 1) + 1)
  set c := A + w * m ^ 2 + 1
  set B := c + m * (r * m + 1)
  intro hσ1 hkB
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hρ : k * ρ ≤ σ := le_trans (Nat.mul_le_mul_right _ hkk) hkρ
  have hAc : A ≤ A * (c + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨hmt1, hmt2⟩ := mul_div_bounds hm (σ - 1)
  set t := (σ - 1) / m
  have ht3 : w * (m - 1) + 1 ≤ t := (Nat.le_div_iff_mul_le hm).mpr (by
    have : (w * (m - 1) + 1) * m = A := by
      simp only [A]
      ring
    omega)
  obtain ⟨hmw1, hmw2⟩ := mul_div_bounds hm (k * ρ + c)
  set aW := (k * ρ + c) / m
  have htu : t - w * (m - 1) + w * (m - 1) = t := Nat.sub_add_cancel (by omega)
  refine ⟨t - w * (m - 1), aW, ?_, ?_, ?_⟩
  · rw [htu]
    omega
  · rw [htu]
    set Yv := m * (t - w * (m - 1) + 1)
    have hY : σ ≤ Yv + A := by
      have hu : (t - w * (m - 1) + 1) + (w * (m - 1) + 1) = t + 2 := by omega
      have h' : Yv + A = m * t + 2 * m := by
        simp only [Yv, A]
        rw [← mul_add, hu]
        ring
      omega
    have hwm : (k - 1) * (w * m) * (k * m * ρ) ≤ σ * (w * m ^ 2) := by
      calc (k - 1) * (w * m) * (k * m * ρ) ≤ k * (w * m) * (k * m * ρ) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
        _ = (k ^ 2 * ρ) * (w * m ^ 2) := by ring
        _ ≤ σ * (w * m ^ 2) := Nat.mul_le_mul_right _ hkρ
    have hrm : k * m * (r * (m - 1)) ≤ k * m * (r * m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have e1 : k * ρ * (m * t) + k * ρ ≤ k * ρ * σ := by
      have := Nat.mul_le_mul_left (k * ρ) (show m * t + 1 ≤ σ by omega)
      rwa [mul_add, mul_one] at this
    have e2 : k * (m * aW) ≤ k * (k * ρ) + k * c := by
      have := Nat.mul_le_mul_left k hmw1
      rwa [mul_add] at this
    have e3 : k * (k * ρ) ≤ σ := by
      have : k * (k * ρ) = k ^ 2 * ρ := by ring
      omega
    have expand : k * (m * (ρ * (t + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) =
        k * ρ * (m * t) + (k - 1) * (w * m) * (k * m * ρ) + k * (m * aW) +
          k * m * (r * (m - 1)) + k * m := by ring
    have hrhs : k * ρ * σ + c * σ + σ ≤ (k * ρ + c + 1) * Yv + (k * ρ * A + c * A + A) := by
      have h := Nat.mul_le_mul_left (k * ρ + c + 1) hY
      have e : (k * ρ + c + 1) * (Yv + A) = (k * ρ + c + 1) * Yv + (k * ρ * A + c * A + A) := by
        ring
      have e' : (k * ρ + c + 1) * σ = k * ρ * σ + c * σ + σ := by ring
      omega
    have h1 : k * ρ * A ≤ σ * A := Nat.mul_le_mul_right _ hρ
    have hB : k * B = k * c + k * m * (r * m) + k * m := by simp only [B]; ring
    have hcA : A * (c + 1) = c * A + A := by ring
    have hcσ : c * σ = σ * A + σ * (w * m ^ 2) + σ := by simp only [c]; ring
    rw [expand]
    calc _ < (k * ρ + c + 1) * Yv := by omega
      _ ≤ m * (aW + 1) * Yv := Nat.mul_le_mul_right _ hmw2
  · rw [htu]
    have hmt : m * t ≤ σ := by omega
    calc m * (t + σ * (aW + w * (m - 1))) = m * t + σ * (m * aW) + σ * (m * (w * (m - 1))) := by
          ring
      _ ≤ σ + σ * (k * ρ + c) + σ * (m * (w * (m - 1))) := by
          gcongr
      _ = k * ρ * σ + σ * (1 + c + m * (w * (m - 1))) := by ring

/-- The upstream sufficient threshold depending only on the weighted degrees. -/
theorem exists_stepanov_parameters (m w r : ℕ) (hm : 0 < m) :
    ∃ σ₀ C₀ : ℕ, ∀ ρ σ k : ℕ, 1 ≤ k → 1 ≤ ρ → k ^ 2 * ρ ≤ σ → σ₀ ≤ σ → ∃ aV aW : ℕ,
      m * (aV + w * (m - 1)) < σ ∧
      k * (m * (ρ * (aV + w * (m - 1) + (k - 1) * (w * m)) + (aW + r * (m - 1)) + 1)) <
        (m * (aW + 1)) * (m * (aV + 1)) ∧
      m * (aV + w * (m - 1) + σ * (aW + w * (m - 1))) ≤ k * ρ * σ + σ * C₀ := by
  let A := m * (w * (m - 1) + 1)
  let c := A + w * m ^ 2 + 1
  let B := c + m * (r * m + 1)
  refine ⟨max (2 * (A * (c + 1)) + 1) (4 * B ^ 2), 1 + c + m * (w * (m - 1)), ?_⟩
  intro ρ σ k hk hρ hkρ hσ
  obtain ⟨hσ1, hσ2⟩ := max_le_iff.mp hσ
  have hk2 : k ^ 2 ≤ σ := (Nat.le_mul_of_pos_right _ hρ).trans hkρ
  apply stepanov_parameters_with_threshold m w r hm ρ σ k hk hρ hkρ hσ1
  apply (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp
  calc
    (2 * (k * B)) ^ 2 = k ^ 2 * (4 * B ^ 2) := by ring
    _ ≤ σ * σ := Nat.mul_le_mul hk2 hσ2
    _ = σ ^ 2 := by ring

/-- The choice `k = 1` (`e` even) or `k = ⌊√p⌋` (`e` odd), with `ρ = p ^ ⌊e/2⌋`,
`σ = p ^ (e - ⌊e/2⌋)`: then `k ≤ p`, `k² ρ ≤ σ ≤ 4 k² ρ`. -/
theorem exists_stepanov_k (p e : ℕ) (hp : p.Prime) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ p ∧ k ^ 2 * p ^ (e / 2) ≤ p ^ (e - e / 2) ∧
      p ^ (e - e / 2) ≤ 4 * k ^ 2 * p ^ (e / 2) := by
  have hp2 := hp.two_le
  rcases Nat.even_or_odd e with he | he
  · have h : e - e / 2 = e / 2 := by
      obtain ⟨j, rfl⟩ := he
      omega
    rw [h]
    exact ⟨1, le_rfl, by omega, by simp, by nlinarith [Nat.one_le_pow (e / 2) p (by omega)]⟩
  · have hb : e - e / 2 = e / 2 + 1 := by
      obtain ⟨j, rfl⟩ := he
      omega
    rw [hb, pow_succ]
    have hk1 : 1 ≤ Nat.sqrt p := Nat.sqrt_pos.mpr (by omega)
    have hk2 : Nat.sqrt p ^ 2 ≤ p := Nat.sqrt_le' p
    have hk3 : p < (Nat.sqrt p + 1) ^ 2 := Nat.lt_succ_sqrt' p
    refine ⟨Nat.sqrt p, hk1, Nat.sqrt_le_self p, ?_, ?_⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ hk2
    · have : p ≤ 4 * Nat.sqrt p ^ 2 := by nlinarith
      calc p ^ (e / 2) * p ≤ p ^ (e / 2) * (4 * Nat.sqrt p ^ 2) := Nat.mul_le_mul_left _ this
        _ = 4 * Nat.sqrt p ^ 2 * p ^ (e / 2) := by ring

/-- **The upper bound `q + C √q`.** For given `m`, `w`, `r` there is a constant `C` such that,
over every algebraically closed field `K` of characteristic `p` and for every `q = p ^ e` with
`e ≥ 1`, every finite set `S` of twisted Frobenius points of a monic irreducible `Ψ` of
`Y`-degree `m` and weight `w` with `∂Ψ/∂Y ≠ 0`, at which `∂Ψ/∂Y` does not vanish, has
`#S ≤ q + C √q`. -/
theorem exists_card_le_add_mul_sqrt (m w r : ℕ) :
    ∃ C : ℝ, ∀ (K : Type*) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (e : ℕ),
      0 < e → ∀ Ψ R D : K[X][Y], Ψ.Monic → Irreducible Ψ → derivative Ψ ≠ 0 →
      Ψ.natDegree = m → WeightedDegreeLE w (w * m) Ψ → WeightedDegreeLE w r R →
      WeightedDegreeLE w r D → ∀ S : Finset (K × K),
      (∀ P ∈ S, Ψ.evalEval P.1 P.2 = 0 ∧ (derivative Ψ).evalEval P.1 P.2 ≠ 0 ∧
        P.1 ^ p ^ e = P.1 ∧ D.evalEval P.1 P.2 ≠ 0 ∧
        D.evalEval P.1 P.2 * P.2 ^ p ^ e = R.evalEval P.1 P.2) →
      (S.card : ℝ) ≤ (p : ℝ) ^ e + C * √((p : ℝ) ^ e) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun K _ _ p _ _ e he Ψ R D hΨ hirr _ hm _ _ _ S hS => ?_⟩
    simpa [eq_one_of_monic_natDegree_zero hΨ hm] using hirr.not_isUnit
  obtain ⟨σ₀, C₀, hpar⟩ := exists_stepanov_parameters m w r hm
  refine ⟨max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀), fun K _ _ p _ _ e he Ψ R D hΨ hirr hder hmΨ
    hΨw hR hD S hS => ?_⟩
  have : PerfectRing K p := PerfectField.toPerfectRing p
  have hp := (Fact.out : p.Prime)
  set a := e / 2
  set b := e - e / 2
  have hab : e = a + b := by omega
  obtain ⟨k, hk1, hkp, hkρ, hkσ⟩ := exists_stepanov_k p e hp
  set ρ := p ^ a
  set σ := p ^ b
  have hρ1 : 1 ≤ ρ := Nat.one_le_pow _ _ hp.pos
  have hq : (p : ℝ) ^ e = (ρ : ℝ) * σ := by
    rw [hab, pow_add]
    simp [ρ, σ]
  by_cases hσ : σ₀ ≤ σ
  · obtain ⟨aV, aW, hV, hcount, hfin⟩ := hpar ρ σ k hk1 hρ1 hkρ hσ
    have hkq : k * p ^ a ≤ p ^ (a + b) := by
      rw [pow_add]
      calc k * p ^ a ≤ k ^ 2 * p ^ a := Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero k)
        _ ≤ σ := hkρ
        _ ≤ p ^ a * σ := Nat.le_mul_of_pos_left _ hρ1
    have hmain : k * S.card ≤ k * ρ * σ + σ * C₀ :=
      (card_mul_le_of_stepanov p hΨ hirr hder hmΨ hΨw hR hD hkp hkq hV hcount S
        (by rwa [← hab])).trans hfin
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    -- `σ ≤ 2 k √q`
    have hσk : (σ : ℝ) ≤ 2 * k * √((p : ℝ) ^ e) := by
      rw [show (2 * k * √((p : ℝ) ^ e) : ℝ) = √((2 * k) ^ 2 * (p : ℝ) ^ e) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hq]
      have h1 : (σ : ℝ) ≤ 4 * k ^ 2 * ρ := by exact_mod_cast hkσ
      have h2 : (0 : ℝ) ≤ σ := by positivity
      nlinarith
    have hcard : (S.card : ℝ) ≤ ρ * σ + C₀ * (σ / k) := by
      have h : (k : ℝ) * S.card ≤ k * ρ * σ + σ * C₀ := by exact_mod_cast hmain
      have e : (ρ : ℝ) * σ + C₀ * (σ / k) = (k * ρ * σ + σ * C₀) / k := by
        field_simp
      rw [e, le_div_iff₀ hk0]
      linarith
    calc (S.card : ℝ) ≤ ρ * σ + C₀ * (σ / k) := hcard
      _ ≤ ρ * σ + C₀ * (2 * √((p : ℝ) ^ e)) := by
          gcongr
          rw [div_le_iff₀ hk0]
          linarith
      _ = (p : ℝ) ^ e + (2 * C₀) * √((p : ℝ) ^ e) := by rw [hq]; ring
      _ ≤ (p : ℝ) ^ e + max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀) * √((p : ℝ) ^ e) := by
          gcongr
          exact le_max_left _ _
  · push Not at hσ
    have hq1 : 1 < p ^ e := Nat.one_lt_pow he.ne' hp.one_lt
    have htriv := card_le_mul_of_frobenius hΨ hq1 S fun P hP => ⟨(hS P hP).1, (hS P hP).2.2.1⟩
    rw [hmΨ] at htriv
    have hρσ : ρ ≤ σ := Nat.pow_le_pow_right hp.pos (by omega)
    have hsq : (p : ℝ) ^ e ≤ σ₀ * √((p : ℝ) ^ e) := by
      have hσ0 : (0 : ℝ) ≤ σ := by positivity
      have h1 : (p : ℝ) ^ e ≤ (σ : ℝ) ^ 2 := by
        rw [hq, sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hρσ) hσ0
      have h2 : √((p : ℝ) ^ e) ≤ σ₀ :=
        ((Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hσ0)).trans (by exact_mod_cast hσ.le)
      calc (p : ℝ) ^ e = √((p : ℝ) ^ e) * √((p : ℝ) ^ e) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ σ₀ * √((p : ℝ) ^ e) := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    calc (S.card : ℝ) ≤ (p : ℝ) ^ e * m := by exact_mod_cast htriv
      _ = (p : ℝ) ^ e + (m - 1) * (p : ℝ) ^ e := by ring
      _ ≤ (p : ℝ) ^ e + (m - 1) * (σ₀ * √((p : ℝ) ^ e)) := by
          gcongr
      _ = (p : ℝ) ^ e + ((m - 1) * σ₀) * √((p : ℝ) ^ e) := by ring
      _ ≤ (p : ℝ) ^ e + max (2 * (C₀ : ℝ)) (((m : ℝ) - 1) * σ₀) * √((p : ℝ) ^ e) := by
          gcongr
          exact le_max_right _ _

end Polynomial.Bivariate
-- from Conjectures.AsgarliGhiocaYipPlaneDegree.lean

/-! # The plane degree bound for the resolvent and its factors -/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial

variable {K : Type*} [Field K]

/-- Total degree, not the degree of the outer polynomial variable. -/
noncomputable def planeTotalDegree (P : PlanePolynomial K) : ℕ :=
  (Bivariate.equivMvPolynomial K P).totalDegree

private theorem planeTotalDegree_C_le (p : K[X]) : planeTotalDegree (C p) ≤ p.natDegree := by
  unfold planeTotalDegree
  nth_rw 1 [p.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
    exact Nat.le_of_lt_succ (mem_range.mp hj))

theorem planeTotalDegree_le {P : PlanePolynomial K} {N : ℕ} (hN : P.natDegree ≤ N)
    (hcoeff : ∀ j, (P.coeff j).natDegree ≤ N - j) : planeTotalDegree P ≤ N := by
  unfold planeTotalDegree
  nth_rw 1 [P.as_sum_range_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, Bivariate.equivMvPolynomial_X]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  have hjN : j ≤ N := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hN
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X_pow]
  exact (Nat.add_le_add_right ((planeTotalDegree_C_le _).trans (hcoeff j)) _).trans_eq
    (Nat.sub_add_cancel hjN)

theorem planeTotalDegree_le_of_dvd {F P : PlanePolynomial K} (h : F ∣ P) (hP : P ≠ 0) :
    planeTotalDegree F ≤ planeTotalDegree P := by
  obtain ⟨Q, hQ⟩ := h
  have hF : F ≠ 0 := by intro hf; simp [hQ, hf] at hP
  have hQ' : Q ≠ 0 := by intro hq; simp [hQ, hq] at hP
  let e := Bivariate.equivMvPolynomial K
  have hF' : e F ≠ 0 := by simpa only [map_zero] using e.injective.ne hF
  have hQ'' : e Q ≠ 0 := by simpa only [map_zero] using e.injective.ne hQ'
  change (e F).totalDegree ≤ (e P).totalDegree
  rw [hQ, map_mul, MvPolynomial.totalDegree_mul_of_isDomain hF' hQ'']
  exact Nat.le_add_right ..

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipTwistUpper.lean

/-! # The polynomial Stepanov bound with the AGY error budget -/

namespace Conjectures.AsgarliGhiocaYip

open Polynomial Finset
open scoped Polynomial.Bivariate

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E] [IsAlgClosed E]

omit [Fintype K] [Field K] [Algebra K E] [IsAlgClosed E] in
/-- A monic divisor of a plane polynomial with total degree equal to its
ordinate degree again has total degree equal to its ordinate degree. -/
theorem weightedDegree_one_of_monic_divisor {P F : PlanePolynomial E} (hP : P.Monic)
    (hF : F.Monic) (hd : F ∣ P) (hcoeff : ∀ j, (P.coeff j).natDegree ≤ P.natDegree - j) :
    Bivariate.WeightedDegreeLE 1 F.natDegree F := by
  obtain ⟨H, hH⟩ := hd
  have hmH : H.Monic := hF.of_mul_monic_left (hH ▸ hP)
  have htot := planeTotalDegree_le le_rfl hcoeff
  have hF0 : Bivariate.equivMvPolynomial E F ≠ 0 := by
    simpa only [map_zero] using (Bivariate.equivMvPolynomial E).injective.ne hF.ne_zero
  have hH0 : Bivariate.equivMvPolynomial E H ≠ 0 := by
    simpa only [map_zero] using (Bivariate.equivMvPolynomial E).injective.ne hmH.ne_zero
  have hHdeg := Bivariate.natDegree_le_totalDegree H
  unfold planeTotalDegree at htot
  rw [hH, map_mul, MvPolynomial.totalDegree_mul_of_isDomain hF0 hH0, hF.natDegree_mul hmH] at htot
  intro j hj
  have hj' := Bivariate.natDegree_coeff_add_le_totalDegree F j hj
  simp only [one_mul]
  omega

set_option maxHeartbeats 800000 in
/-- Bound the number of good points on one geometric factor satisfying one
twisted Frobenius equation. No descent of the curve or of the twist is needed. -/
theorem card_twisted_frobenius_le {F R B : PlanePolynomial E} (hF : F.Monic)
    (hi : Irreducible F) (hder : F.derivative ≠ 0) {N D : ℕ} (hN : 0 < N)
    (hmN : F.natDegree ≤ N) (hND : 2 * N ≤ D) (hq : D^8 ≤ Fintype.card K)
    (hw : Bivariate.WeightedDegreeLE 1 F.natDegree F)
    (hR : Bivariate.WeightedDegreeLE 1 N R) (hB : Bivariate.WeightedDegreeLE 1 N B)
    (S : Finset (E × E))
    (hS : ∀ P ∈ S, planeEval P.1 P.2 F = 0 ∧ planeEval P.1 P.2 F.derivative ≠ 0 ∧
      P.1 ^ Fintype.card K = P.1 ∧ planeEval P.1 P.2 B ≠ 0 ∧
      planeEval P.1 P.2 B * P.2 ^ Fintype.card K = planeEval P.1 P.2 R) :
    (S.card : ℝ) ≤ Fintype.card K + 8 * (N : ℝ)^2 * Real.sqrt (Fintype.card K) := by
  classical
  let q := Fintype.card K
  let m := F.natDegree
  have hm : 0 < m := hF.natDegree_pos_of_not_isUnit hi.not_isUnit
  obtain ⟨p, hpK, n, hp, hcard⟩ := FiniteField.card' K
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := hpK
  let : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let : PerfectRing E p := PerfectField.toPerfectRing p
  let e : ℕ := n
  let a := e / 2
  let b := e - a
  let ρ := p ^ a
  let σ := p ^ b
  have hab : a + b = e := by dsimp [b]; omega
  have hqe : q = p ^ e := hcard
  have hqrs : q = ρ * σ := by rw [hqe, ← hab, pow_add]
  have he : 0 < e := n.pos
  have hρ : 1 ≤ ρ := Nat.one_le_pow _ _ hp.pos
  obtain ⟨l, hl, hlp, hlρ, hσl⟩ := Bivariate.exists_stepanov_k p e hp
  change l^2 * ρ ≤ σ at hlρ
  change σ ≤ 4 * l^2 * ρ at hσl
  have hqrs' : (q : ℝ) = (ρ : ℝ) * σ := by exact_mod_cast hqrs
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hroot0 := Real.sqrt_nonneg (q : ℝ)
  have hrootSq := Real.sq_sqrt hq0
  have hlroot : (l : ℝ) * Real.sqrt q ≤ σ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, hrootSq, hqrs']
    have h : (l : ℝ)^2 * ρ ≤ σ := by exact_mod_cast hlρ
    nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ σ by positivity)]
  have hσroot : (σ : ℝ) ≤ 2 * l * Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [mul_pow, hrootSq, hqrs']
    have h : (σ : ℝ) ≤ 4 * (l : ℝ)^2 * ρ := by exact_mod_cast hσl
    nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ σ by positivity)]
  have hDroot : (D : ℝ)^4 ≤ Real.sqrt q := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [← pow_mul, hrootSq]
    exact_mod_cast hq
  have hNroot : 16 * (N : ℝ)^4 ≤ Real.sqrt q := by
    have h : 2 * (N : ℝ) ≤ D := by exact_mod_cast hND
    calc
      _ = (2 * (N : ℝ))^4 := by ring
      _ ≤ (D : ℝ)^4 := by gcongr
      _ ≤ _ := hDroot
  let A := m * (1 * (m - 1) + 1)
  let c := A + 1 * m^2 + 1
  let C₀ := 1 + c + m * (1 * (m - 1))
  let V := c + m * (N * m + 1)
  have hA : A = m^2 := by
    dsimp [A]; rw [one_mul, Nat.sub_add_cancel hm, pow_two]
  have hc : c = 2 * m^2 + 1 := by simp [c, hA, two_mul]
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hNm : (m : ℝ)^2 ≤ (N : ℝ)^2 := by gcongr
  have hn₂ : (1 : ℝ) ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hn₄ : (N : ℝ)^2 ≤ (N : ℝ)^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hn₂ (sq_nonneg (N : ℝ))]
  have hC₀ : (C₀ : ℝ) ≤ 4 * (N : ℝ)^2 := by
    have hm₁ : 1 ≤ m := hm
    dsimp [C₀]; rw [hc, one_mul]
    push_cast [Nat.cast_sub hm₁]
    nlinarith [sq_nonneg ((m : ℝ) - 1), show (1 : ℝ) ≤ m by exact_mod_cast hm₁]
  have hσ1 : 2 * (A * (c + 1)) + 1 ≤ σ := by
    rw [hA, hc]
    have hh : (m : ℝ)^4 ≤ (N : ℝ)^4 := by gcongr
    have hbnd : (2 : ℝ) * ((m : ℝ)^2 * (2 * (m : ℝ)^2 + 1 + 1)) + 1 ≤ σ := by
      nlinarith [mul_le_mul_of_nonneg_right hl' hroot0]
    exact_mod_cast hbnd
  have hσ2 : 2 * (l * V) ≤ σ := by
    have hV : (2 : ℝ) * V ≤ Real.sqrt q := by
      have hN3 : (N : ℝ)^3 ≤ (N : ℝ)^4 := by
        nlinarith [mul_le_mul_of_nonneg_right hN' (show (0 : ℝ) ≤ (N : ℝ)^3 by positivity)]
      have hNm' : (m : ℝ) * (N * (m : ℝ) + 1) ≤ (N : ℝ) * (N * (N : ℝ) + 1) := by gcongr
      have hNN : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N : ℝ) - 1)]
      dsimp [V]; rw [hc]
      push_cast
      nlinarith
    have h := (mul_le_mul_of_nonneg_left hV (show (0 : ℝ) ≤ l by positivity)).trans hlroot
    exact_mod_cast (show (2 : ℝ) * (l * (V : ℝ)) ≤ σ by linarith)
  obtain ⟨aV, aW, hV, hcount, hfin⟩ :=
    Bivariate.stepanov_parameters_with_threshold m 1 N hm ρ σ l hl hρ hlρ hσ1 hσ2
  have hlq : l * ρ ≤ p ^ (a + b) := by
    rw [hab, ← hqe, hqrs]
    exact ((Nat.mul_le_mul_right ρ (Nat.le_self_pow two_ne_zero l)).trans hlρ).trans
      (Nat.le_mul_of_pos_left _ hρ)
  have hpoints : ∀ P ∈ S, F.evalEval P.1 P.2 = 0 ∧ F.derivative.evalEval P.1 P.2 ≠ 0 ∧
      P.1 ^ p ^ (a + b) = P.1 ∧ B.evalEval P.1 P.2 ≠ 0 ∧
      B.evalEval P.1 P.2 * P.2 ^ p ^ (a + b) = R.evalEval P.1 P.2 := by
    intro P hP
    rw [hab, ← hqe]
    simpa [planeEval, specialize, map_evalRingHom_eval] using hS P hP
  have hmain : l * S.card ≤ l * ρ * σ + σ * C₀ :=
    (Bivariate.card_mul_le_of_stepanov p hF hi hder (w := 1) (rfl : F.natDegree = m)
      (by simpa only [one_mul] using hw) hR hB hlp hlq hV hcount S hpoints).trans hfin
  have hmain' : (l : ℝ) * S.card ≤ l * ρ * σ + σ * C₀ := by exact_mod_cast hmain
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < l by linarith)
  have h1 := mul_le_mul_of_nonneg_right hσroot (show (0 : ℝ) ≤ C₀ by positivity)
  have h2 := mul_le_mul_of_nonneg_right hC₀ (show (0 : ℝ) ≤ 2 * l * Real.sqrt q by positivity)
  nlinarith

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipTwistedModel.lean

/-! # A single plane model for every twist of the cover

Use a separator with coefficients in the ground field. Right translation on
the labels is represented by a rational function on one plane model; its
denominator is the ordinate derivative of that model, not its discriminant.
-/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial
open scoped Classical

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {k d : ℕ}

private noncomputable def coordinatePolynomial (v : Fin k → Fin d → E) : E[X] :=
  ∑ e : Fin (k * d), monomial e.val
    (v (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2)

private theorem coeff_coordinatePolynomial (v : Fin k → Fin d → E) (e : Fin (k * d)) :
    (coordinatePolynomial v).coeff e.val =
      v (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2 := by
  rw [coordinatePolynomial, finsetSum_coeff, sum_eq_single e]
  · exact coeff_monomial_same ..
  · intro l _ hl
    exact coeff_monomial_of_ne _ (fun h ↦ hl (Fin.ext h.symm))
  · simp

/-- Base-field coefficients separate the orderings at the common seed. -/
theorem exists_ground_separator [Fintype K] (hd : 2 ≤ d) (hk : 0 < k)
    (hq : (d ^ (d * k)) ^ 8 ≤ Fintype.card K) {r : Fin d → E} (hr : Function.Injective r) :
    ∃ w : Fin k → Fin d → K, Function.Injective
      (linearOrderingValue (fun i j ↦ algebraMap K E (w i j)) (fun _ ↦ r)) := by
  let V (π : LabelPermutations k d) (i : Fin k) (j : Fin d) : E := r (π i j)
  have hpoly : Function.Injective (fun π ↦ coordinatePolynomial (V π)) := by
    intro π ρ h
    funext i; apply Equiv.ext; intro j
    apply hr
    have hv := congrArg (fun p : E[X] ↦ p.coeff (finProdFinEquiv (i, j)).val) h
    simpa only [coeff_coordinatePolynomial, Equiv.symm_apply_apply, V] using hv
  have hdeg (π : LabelPermutations k d) : (coordinatePolynomial (V π)).natDegree ≤ k * d - 1 := by
    unfold coordinatePolynomial
    apply natDegree_sum_le_of_forall_le
    intro e _
    exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt e.isLt)
  obtain ⟨s, hs⟩ := exists_injective_evaluation (K := K) hpoly hdeg (label_collision_budget hd hk hq)
  let w (i : Fin k) (j : Fin d) := s ^ (finProdFinEquiv (i,j)).val
  have he (π : LabelPermutations k d) : (coordinatePolynomial (V π)).eval (algebraMap K E s) =
      linearOrderingValue (fun i j ↦ algebraMap K E (w i j)) (fun _ ↦ r) π := by
    simp only [coordinatePolynomial, eval_finsetSum, eval_monomial]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, V, linearOrderingValue, w, map_pow]
    simp only [mul_comm]
  exact ⟨w, by simpa only [he] using hs⟩

variable (A : Fin k → PlanePolynomial K)

private noncomputable def twistInput (a : Fin k × Fin d) : K[X] :=
  (-1) ^ (a.2.val + 1) * (A a.1).coeff (d - (a.2.val + 1))

private theorem natDegree_twistInput_le (hA : ∀ i j, ((A i).coeff j).natDegree ≤ d - j)
    (a : Fin k × Fin d) : (twistInput A a).natDegree ≤ a.2.val + 1 := by
  have hm : a.2.val + 1 ≤ d := a.2.isLt
  have hs : (-1 : K[X]) ^ (a.2.val + 1) = C ((-1 : K) ^ (a.2.val + 1)) := by simp
  rw [twistInput, hs]
  exact (natDegree_C_mul_le _ _).trans (by
    simpa only [Nat.sub_sub_self hm] using (hA a.1 (d - (a.2.val + 1))))

/-- The monic plane resolvent for a ground-field separator. -/
noncomputable def groundResolvent (w : Fin k → Fin d → K) : PlanePolynomial K :=
  (coefficientResolvent w).map (MvPolynomial.aeval (twistInput A)).toRingHom

/-- The numerator for the right translation by `τ`. -/
noncomputable def groundTwist (w : Fin k → Fin d → K) (τ : LabelPermutations k d) : PlanePolynomial K :=
  (coefficientTwist w τ).map (MvPolynomial.aeval (twistInput A)).toRingHom

variable (w : Fin k → Fin d → K)

theorem groundResolvent_monic : (groundResolvent A w).Monic := (coefficientResolvent_monic w).map _

theorem natDegree_groundResolvent : (groundResolvent A w).natDegree = d.factorial ^ k :=
  ((coefficientResolvent_monic w).natDegree_map _).trans (natDegree_coefficientResolvent w)

theorem natDegree_coeff_groundResolvent_le (hA : ∀ i j, ((A i).coeff j).natDegree ≤ d - j) (j : ℕ) :
    ((groundResolvent A w).coeff j).natDegree ≤ d.factorial ^ k - j := by
  rw [groundResolvent, coeff_map]
  exact natDegree_aeval_le_of_weightedHomogeneous (natDegree_twistInput_le A hA)
    (coeff_coefficientResolvent_weighted w j)

theorem natDegree_groundTwist_le (τ : LabelPermutations k d) :
    (groundTwist A w τ).natDegree ≤ d.factorial ^ k - 1 :=
  natDegree_map_le.trans (natDegree_coefficientTwist_le w τ)

theorem natDegree_coeff_groundTwist_le (hA : ∀ i j, ((A i).coeff j).natDegree ≤ d - j)
    (τ : LabelPermutations k d) (j : ℕ) :
    ((groundTwist A w τ).coeff j).natDegree ≤ d.factorial ^ k - j := by
  rw [groundTwist, coeff_map]
  exact natDegree_aeval_le_of_weightedHomogeneous (natDegree_twistInput_le A hA)
    (coeff_coefficientTwist_weighted w τ j)

section Evaluate

variable {S : Type*} [CommRing S] (f : K[X] →+* S) (v : Fin k → Fin d → S)
variable (hv : ∀ i, (A i).map f = ∏ j, (X - C (v i j)))

include hv

private theorem map_twistInput (a : Fin k × Fin d) : f (twistInput A a) =
    ((univ : Finset (Fin d)).val.map (v a.1)).esymm (a.2.val + 1) := by
  let m := a.2.val + 1
  let roots := (univ : Finset (Fin d)).val.map (v a.1)
  have hm : m ≤ d := a.2.isLt
  have hcard : roots.card = d := by simp [roots]
  have hprod : (roots.map fun x ↦ X - C x).prod = (A a.1).map f := by
    rw [hv]
    simp only [roots, Multiset.map_map, Function.comp_def]
    rfl
  have hcoeff := roots.prod_X_sub_C_coeff (k := d - m) (by rw [hcard]; omega)
  rw [hcard, Nat.sub_sub_self hm, hprod, coeff_map] at hcoeff
  change f ((-1) ^ m * (A a.1).coeff (d - m)) = roots.esymm m
  simp only [map_mul, map_pow, map_neg, map_one]
  rw [hcoeff, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

theorem groundResolvent_map : (groundResolvent A w).map f =
    ∏ π : LabelPermutations k d,
      (X - C (linearOrderingValue (fun i j ↦ f (C (w i j))) v π)) := by
  rw [groundResolvent, Polynomial.map_map]
  change (coefficientResolvent w).map (f.comp (MvPolynomial.eval₂Hom C (twistInput A))) = _
  rw [MvPolynomial.comp_eval₂Hom]
  simp_rw [map_twistInput A f v hv]
  exact coefficientResolvent_eval_of_roots (f.comp C) w v

private theorem groundTwist_map (τ : LabelPermutations k d) : (groundTwist A w τ).map f =
    ∑ π : LabelPermutations k d, C (linearOrderingValue (fun i j ↦ f (C (w i j))) v (π * τ)) *
      ∏ π' ∈ univ.erase π, (X - C (linearOrderingValue (fun i j ↦ f (C (w i j))) v π')) := by
  rw [groundTwist, Polynomial.map_map]
  change (coefficientTwist w τ).map (f.comp (MvPolynomial.eval₂Hom C (twistInput A))) = _
  rw [MvPolynomial.comp_eval₂Hom]
  simp_rw [map_twistInput A f v hv]
  exact coefficientTwist_eval_of_roots (f.comp C) w v τ

/-- At an ordering root, the interpolation numerator equals the derivative
times the value of the translated ordering. This holds even with collisions. -/
theorem eval_groundTwist (π τ : LabelPermutations k d) :
    let x := linearOrderingValue (fun i j ↦ f (C (w i j))) v
    ((groundTwist A w τ).map f).eval (x π) =
      ((groundResolvent A w).derivative.map f).eval (x π) * x (π * τ) := by
  dsimp only
  rw [groundTwist_map A w f v hv, ← derivative_map, groundResolvent_map A w f v hv,
    derivative_prod_finset]
  let x := linearOrderingValue (fun i j ↦ f (C (w i j))) v
  simp only [eval_finsetSum, eval_mul, eval_C, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, eval_prod, eval_sub, eval_X, sum_mul]
  apply sum_congr rfl
  intro ρ _
  by_cases h : ρ = π
  · subst ρ; exact mul_comm ..
  · have hz : (∏ ρ' ∈ univ.erase ρ, (x π - x ρ')) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨fun he ↦ h he.symm, mem_univ _⟩) (sub_self _)
    change x (ρ * τ) * _ = _ * x (π * τ)
    rw [hz, zero_mul, mul_zero]

end Evaluate

end Conjectures.AsgarliGhiocaYip
-- from Conjectures.AsgarliGhiocaYipComplete.lean

/-! # The blocking-pencil point estimate by twist averaging -/

namespace Conjectures.AsgarliGhiocaYip

open Finset Polynomial
open scoped Classical

variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 1200000 in
/-- The ordering estimate follows from the polynomial Stepanov upper bound
and exact averaging over all twists of the ordering cover. -/
theorem regularOrderingEstimate {d : ℕ} (hd : 2 ≤ d) : RegularOrderingEstimate K d := by
  classical
  intro k g c hk hlarge hc hg u _ a
  let p := seed c u d - C a
  change p.Separable → (∀ y : K, p.eval y ≠ 0) → _
  intro hsep _
  let E := AlgebraicClosure K
  let base := algebraMap K E
  let G := LabelPermutations k d
  let A (i : Fin k) := monicIntersectionFamily (g i) d c u a
  have hA (i j) : ((A i).coeff j).natDegree ≤ d - j :=
    natDegree_coeff_monicIntersectionFamily_le (g i) d c u a j
  have hAm (i) : (A i).Monic ∧ (A i).natDegree = d :=
    monic_monicIntersectionFamily (g i) hd hc (hg i).1 (hg i).2 u a
  have hcard : Fintype.card (p.rootSet E) = d := by
    rw [card_rootSet_eq_natDegree (K := E) hsep (IsAlgClosed.splits _)]
    exact (natDegree_sub_C ..).trans (seed_degree hc u hd)
  let e : Fin d ≃ p.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let r (j : Fin d) : E := (e j).val
  let τ : G := fun _ ↦ labelFrobenius e
  have hr : Function.Injective r := fun _ _ he ↦ e.injective (Subtype.ext he)
  obtain ⟨w, hw⟩ := exists_ground_separator hd hk hlarge hr
  let P := groundResolvent A w
  let P' := planeMap base P
  let R (h : G) := planeMap base (groundTwist A w h)
  let w' (i : Fin k) (j : Fin d) := base (w i j)
  choose v hv hv' using fun (t : K) (i : Fin k) ↦
    exists_intersection_enumeration (g i) hd hc (hg i).1 (hg i).2 u a t
  let x (t : K) := linearOrderingValue w' (v t)
  have hP : P.Monic := groundResolvent_monic A w
  have hP' : P'.Monic := hP.map _
  let f (t : K) := (evalRingHom (base t)).comp (mapRingHom base)
  have hf (t : K) : f t = base.comp (evalRingHom t) := RingHom.ext fun y ↦ by
    change (y.map base).eval (base t) = base (y.eval t)
    exact eval_map_apply ..
  have hfc (t : K) (y : K) : f t (C y) = base y := by rw [hf]; simp
  have hfac (t : K) (i : Fin k) : (A i).map (f t) = ∏ j, (X - C (v t i j)) := by
    rw [hf, ← Polynomial.map_map]
    exact hv' t i
  have hspec (t : K) : specialize (base t) P' = ∏ j : G, (X - C (x t j)) := by
    change (P.map (mapRingHom base)).map (evalRingHom (base t)) = _
    rw [Polynomial.map_map]
    change P.map (f t) = _
    simpa only [hfc] using groundResolvent_map A w (f t) (v t) (hfac t)
  have hinterp (t : K) (j h : G) : planeEval (base t) (x t j) (R h) =
      planeEval (base t) (x t j) P'.derivative * x t (j * h) := by
    change (((groundTwist A w h).map (mapRingHom base)).map (evalRingHom (base t))).eval (x t j) =
      ((planeMap base P).derivative.map (evalRingHom (base t))).eval (x t j) * _
    rw [Polynomial.map_map, derivative_planeMap]
    change ((groundTwist A w h).map (f t)).eval _ =
      ((P.derivative.map (mapRingHom base)).map (evalRingHom (base t))).eval _ * _
    rw [Polynomial.map_map]
    change ((groundTwist A w h).map (f t)).eval _ = (P.derivative.map (f t)).eval _ * _
    simpa only [hfc] using eval_groundTwist A w (f t) (v t) (hfac t) j h
  -- The ordering at the seed is the one that labels each root by itself.
  have hrange₀ (i : Fin k) : Set.range (v 0 i) = p.rootSet E := by
    rw [hv, intersection_at_zero _ (hg i).1, (hg i).2]
  let b₀ (i : Fin k) (j : Fin d) : p.rootSet E := ⟨v 0 i j, by
    rw [← hrange₀ i]; exact Set.mem_range_self j⟩
  have hsurj (i) : Function.Surjective (e.symm ∘ b₀ i) := by
    intro j
    have hmem : (e j).val ∈ Set.range (v 0 i) := by rw [hrange₀]; exact (e j).property
    obtain ⟨y, hy⟩ := hmem
    exact ⟨y, (congrArg e.symm (show b₀ i y = e j from Subtype.ext hy)).trans (e.symm_apply_apply j)⟩
  let β (i : Fin k) : Equiv.Perm (Fin d) :=
    Equiv.ofBijective (e.symm ∘ b₀ i) ⟨Finite.injective_iff_surjective.mpr (hsurj i), hsurj i⟩
  let γ (i : Fin k) : Equiv.Perm (Fin d) := (β i).symm
  have hγ (i j) : v 0 i (γ i j) = r j := by
    have he : e.symm (b₀ i (γ i j)) = j := (β i).apply_symm_apply j
    exact congrArg Subtype.val (by simpa only [Equiv.apply_symm_apply] using congrArg e he)
  have hxγ (j : G) : x 0 (γ * j) = linearOrderingValue w' (fun _ ↦ r) j := by
    unfold x linearOrderingValue
    apply sum_congr rfl
    intro i _; apply sum_congr rfl; intro l _
    change w' i l * v 0 i (γ i (j i l)) = w' i l * r (j i l)
    rw [hγ]
  have hxInj : Function.Injective (x 0) := by
    intro i j h
    obtain ⟨s, rfl⟩ := (Equiv.mulLeft γ).surjective i
    obtain ⟨t, rfl⟩ := (Equiv.mulLeft γ).surjective j
    change x 0 (γ * s) = x 0 (γ * t) at h
    rw [hxγ, hxγ] at h
    exact congrArg (Equiv.mulLeft γ) (hw h)
  have hreg₀' : (specialize (base 0) P').Separable := by
    rw [hspec]
    exact separable_prod_X_sub_C_iff.mpr hxInj
  have hreg₀ : (exceptionalPolynomial P).eval 0 ≠ 0 := by
    change (specialize (base 0) (planeMap base P)).Separable at hreg₀'
    rw [specialize_planeMap] at hreg₀'
    exact (separable_specialize_iff hP 0).mp ((separable_map base).mp hreg₀')
  have hseed : x 0 (γ * τ) = (x 0 γ)^Fintype.card K := by
    have hγ₁ : x 0 γ = linearOrderingValue w' (fun _ ↦ r) 1 := by simpa only [mul_one] using hxγ 1
    rw [hxγ, hγ₁]
    simpa only [mul_one] using frobenius_linearOrderingValue w (fun _ ↦ r) τ
      (fun _ j ↦ labelFrobenius_val e j) 1
  obtain ⟨M⟩ := GeometricFactors.exists_of_separable_map hP' (evalRingHom (base 0)) hreg₀'
  -- Construct the action on the components over the generic parameter.
  let H := FractionRing E[X]
  let L := AlgebraicClosure H
  let ψ := (algebraMap H L).comp (algebraMap E[X] H)
  let ψ₀ := ψ.comp (mapRingHom base)
  have hmap (U : PlanePolynomial K) : (planeMap base U).map ψ = U.map ψ₀ := Polynomial.map_map ..
  have hinjψ : Function.Injective ψ₀ := (algebraMap H L).injective.comp
    ((IsFractionRing.injective E[X] H).comp (Polynomial.map_injective _ base.injective))
  have hEx : exceptionalPolynomial P ≠ 0 := fun h ↦ hreg₀ (by rw [h, eval_zero])
  have hgen : (P'.map ψ).Separable := by
    rw [show P'.map ψ = P.map ψ₀ from hmap P]
    exact (separable_map_iff_exceptional hP ψ₀).mpr (by simpa only [map_zero] using hinjψ.ne hEx)
  choose vg hvg using fun i : Fin k ↦ exists_monic_root_factorization
    ((hAm i).1.map ψ₀) (((hAm i).1.natDegree_map ψ₀).trans (hAm i).2)
  let xg := linearOrderingValue (fun i j ↦ ψ₀ (C (w i j))) vg
  have hsplit : P'.map ψ = ∏ j : G, (X - C (xg j)) :=
    (hmap P).trans (groundResolvent_map A w ψ₀ vg hvg)
  have hgenD (j : G) : (P'.derivative.map ψ).eval (xg j) ≠ 0 := by
    have hr : (P'.map ψ).eval (xg j) = 0 := by
      rw [hsplit, eval_prod]
      exact prod_eq_zero (mem_univ j) (by simp)
    rw [← derivative_map]
    exact hgen.eval₂_derivative_ne_zero (RingHom.id L) hr
  have hgenR (j h : G) : ((R h).map ψ).eval (xg j) =
      (P'.derivative.map ψ).eval (xg j) * xg (j * h) := by
    change _ = ((planeMap base P).derivative.map ψ).eval (xg j) * _
    rw [show (R h).map ψ = (groundTwist A w h).map ψ₀ from hmap _, derivative_planeMap, hmap]
    exact eval_groundTwist A w ψ₀ vg hvg j h
  obtain ⟨act⟩ := componentTranslations_of_generic M R P'.derivative xg hsplit hgen hgenD hgenR
  let N := d.factorial ^ k
  have hPN : P.natDegree = N := natDegree_groundResolvent A w
  have hN : 0 < N := by dsimp [N]; positivity
  have hR (h : G) : Bivariate.WeightedDegreeLE 1 N (R h) := by
    intro j hj
    have hdeg : (R h).natDegree ≤ N - 1 :=
      natDegree_map_le.trans (natDegree_groundTwist_le A w h)
    have hjN : j ≤ N := (le_natDegree_of_ne_zero hj).trans (hdeg.trans (Nat.sub_le ..))
    have hcoeff : ((R h).coeff j).natDegree ≤ N - j := by
      change (((groundTwist A w h).map (mapRingHom base)).coeff j).natDegree ≤ _
      rw [coeff_map]
      exact natDegree_map_le.trans (natDegree_coeff_groundTwist_le A w hA h j)
    simp only [one_mul]; omega
  have hd' : P'.natDegree = N := (hP.natDegree_map _).trans hPN
  have hc' (j : ℕ) : (P'.coeff j).natDegree ≤ N - j := by
    change ((P.map (mapRingHom base)).coeff j).natDegree ≤ _
    rw [coeff_map]
    exact natDegree_map_le.trans (natDegree_coeff_groundResolvent_le A w hA j)
  have hwP : Bivariate.WeightedDegreeLE 1 N P' := by
    intro j hj
    have h := hc' j
    have hle := (le_natDegree_of_ne_zero hj).trans hd'.le
    simp only [one_mul]; omega
  have hEstimate (i : M.Component × G) (S : Finset (E × E))
      (hS : ∀ z ∈ S, planeEval z.1 z.2 i.1.val = 0 ∧ planeEval z.1 z.2 i.1.val.derivative ≠ 0 ∧
        z.1^Fintype.card K = z.1 ∧ planeEval z.1 z.2 P'.derivative ≠ 0 ∧
        planeEval z.1 z.2 P'.derivative * z.2^Fintype.card K = planeEval z.1 z.2 (R i.2)) :
      (S.card : ℝ) ≤ Fintype.card K + 8 * (N : ℝ)^2 * Real.sqrt (Fintype.card K) := by
    by_cases hS' : S.Nonempty
    · obtain ⟨z, hz⟩ := hS'
      have hder : i.1.val.derivative ≠ 0 := fun h ↦ (hS z hz).2.1 (by rw [h, map_zero])
      have hm := M.monic i.1.val i.1.property
      have hi := M.irred i.1.val i.1.property
      have hdiv := M.dvd i.1
      have hmN := (natDegree_le_of_dvd hdiv hP'.ne_zero).trans hd'.le
      have hdw := weightedDegree_one_of_monic_divisor hP' hm hdiv (by simpa only [hd'] using hc')
      exact card_twisted_frobenius_le (K := K) hm hi hder hN hmN
        (twice_factorial_pow_le hd hk) hlarge hdw (hR i.2) hwP.derivative S hS
    · rw [not_nonempty_iff_eq_empty.mp hS', card_empty, Nat.cast_zero]
      positivity
  have hcount := half_le_twist_fibers hP R M act x hspec hinterp hreg₀ ⟨γ, hseed⟩ hN
    (card_labelPermutations (k := k) (d := d)) hPN (natDegree_coeff_groundResolvent_le A w hA)
    hEstimate (twice_factorial_pow_le hd hk) (four_le_ordering_degree_bound hd hk) hlarge
  refine hcount.trans (Nat.mul_le_mul_left 2 ?_)
  unfold orderedPointCount
  refine (sum_le_sum (fun t ht ↦ ?_)).trans (sum_le_sum_of_subset ?_)
  · have hsepT : (specialize (base t) P').Separable := by
      rw [specialize_planeMap]
      exact ((separable_specialize_iff hP t).mpr (mem_regularParameters.mp ht).2).map
    have hi : Function.Injective (x t) := by
      rw [hspec] at hsepT
      exact separable_prod_X_sub_C_iff.mp hsepT
    let b i := enumerationEquiv (v t i) (injective_array_of_linearValue hi i) (hv t i)
    let α : G := fun i ↦ labelFrobenius (b i)
    have ha (i j) : v t i (α i j) = v t i j ^ Fintype.card K := labelFrobenius_val (b i) j
    let T := (univ : Finset G).filter fun j ↦ x t (j * τ) = (x t j)^Fintype.card K
    have htau (j : T) : α * j.val = j.val * τ := hi ((frobenius_linearOrderingValue w (v t) α ha j.val).trans
      ((mem_filter.mp j.property).2).symm)
    let order (j : T) : Ordering g d p u a t := orderingOfCompatibleLabels e b j.val
      (fun i ↦ congrFun (htau j) i)
    have ho : Function.Injective order := fun j l h ↦ Subtype.ext (orderingOfCompatibleLabels_injective e b h)
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_le_of_injective order ho
  · intro t ht
    exact mem_erase.mpr ⟨(mem_regularParameters.mp ht).1, mem_univ _⟩

/-- The all-graph missing-line lower bound, unconditionally. -/
theorem missing_lines {d k : ℕ} (hd : 2 ≤ d) (hk : 0 < k)
    (hq : 4 * d^2 ≤ Fintype.card K) (g : Fin k → K[X]) {c : K} (hc : c ≠ 0)
    (hg : ∀ i, (g i).natDegree = d ∧ (g i).leadingCoeff = c)
    (hlog : (k : ℝ) ≤ Real.log (Fintype.card K) / (8*d*Real.log d)) :
    Fintype.card K^2 ≤ 8*d*(d-1)*d^(d*k)*(missingLines g d).card :=
  missing_lines_of_ordering_estimate hd hk hq g hc hg hlog (regularOrderingEstimate hd)

/-- Both explicit blocking-pencil logarithmic bounds, unconditionally. -/
theorem pencil_bounds {d : ℕ} (hd : 2 ≤ d) (hq : 4*d^2 ≤ Fintype.card K) :
    Real.log (Fintype.card K) / (8*d*Real.log d) < blockingNumber K d ∧
    blockingNumber K d ≤ ⌊2 * Real.log (Fintype.card K) / (-Real.log (1 - 1 / (d : ℝ)))⌋₊ + 1 :=
  pencil_bounds_of_ordering_estimate hd hq (regularOrderingEstimate hd)

end Conjectures.AsgarliGhiocaYip

/-! ## Bridge to the platform definitions (added for this submission) -/

namespace AGYBridge

open Conjectures.AsgarliGhiocaYip

theorem blocks_iff {K : Type} [Field K] {d : ℕ} (hd : 2 ≤ d) (S : Finset K) :
    Prove2MeProjectiveBlockingPencil.Blocks d S ↔ Blocks d S := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hd1 : e + 2 - 1 = e + 1 := by omega
  constructor
  · rintro ⟨⟨s0, hs0⟩, h⟩ A B C hABC
    by_cases hB : B ≠ 0
    · obtain ⟨s, hs, x, hx⟩ := h (-A/B) (-C/B)
      refine ⟨s, hs, x, -A/B*x + -C/B, 1, Or.inr (Or.inr one_ne_zero), ?_, ?_⟩
      · field_simp; ring
      · rw [hd1, one_pow, mul_one, one_pow, mul_one, hx]
    push_neg at hB
    by_cases hA : A ≠ 0
    · refine ⟨s0, hs0, -C/A, (-C/A)^(e+2) - s0, 1, Or.inr (Or.inr one_ne_zero), ?_, ?_⟩
      · rw [hB]; field_simp; ring
      · rw [hd1]; simp
    push_neg at hA
    have hC : C ≠ 0 := by
      rcases hABC with h1 | h1 | h1
      · exact absurd hA h1
      · exact absurd hB h1
      · exact h1
    refine ⟨s0, hs0, 0, 1, 0, Or.inr (Or.inl one_ne_zero), ?_, ?_⟩
    · rw [hA, hB]; ring
    · rw [hd1]; simp
  · intro h
    have hne : S.Nonempty := by
      obtain ⟨s, hs, -⟩ := h 0 0 1 (Or.inr (Or.inr one_ne_zero))
      exact ⟨s, hs⟩
    refine ⟨hne, fun u v => ?_⟩
    obtain ⟨s, hs, x1, y1, z1, hnz, hline, hcurve⟩ := h u (-1) v (Or.inr (Or.inl (by norm_num)))
    rw [hd1] at hcurve
    have hz1 : z1 ≠ 0 := by
      intro hz
      rw [hz] at hcurve hline
      have hx : x1 = 0 := by
        have h0 : x1 ^ (e+2) = 0 := by simpa using hcurve.symm
        exact (pow_eq_zero_iff (by omega)).mp h0
      have hy : y1 = 0 := by rw [hx] at hline; linear_combination (-1 : K) * hline
      rcases hnz with h1 | h1 | h1
      · exact h1 hx
      · exact h1 hy
      · exact h1 hz
    refine ⟨s, hs, x1 / z1, ?_⟩
    have hy1 : y1 = u * x1 + v * z1 := by linear_combination (-1 : K) * hline
    rw [hy1] at hcurve
    have hzd : z1 ^ (e + 2) ≠ 0 := pow_ne_zero _ hz1
    have h1 : (x1 / z1)^(e+2) - s = (x1^(e+2) - s * z1^(e+2)) / z1^(e+2) := by
      rw [div_pow]; field_simp
    rw [h1, ← hcurve, pow_succ z1 (e+1), mul_comm (z1^(e+1)) z1,
      mul_div_mul_right _ _ (pow_ne_zero _ hz1)]
    field_simp

theorem minimum_eq {K : Type} [Field K] {d : ℕ} (hd : 2 ≤ d) :
    Prove2MeProjectiveBlockingPencil.minimumBlocking K d = blockingNumber K d := by
  unfold Prove2MeProjectiveBlockingPencil.minimumBlocking blockingNumber
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, blocks_iff hd]

end AGYBridge

theorem solution (d : ℕ) (hd : 2 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
      ∀ (K : Type) [Field K] [Fintype K], N ≤ Fintype.card K →
        c * Real.log (Fintype.card K) ≤ (Prove2MeProjectiveBlockingPencil.minimumBlocking K d : ℝ) ∧
        (Prove2MeProjectiveBlockingPencil.minimumBlocking K d : ℝ) ≤ C * Real.log (Fintype.card K) := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log d := Real.log_pos hd1
  have hdpos : (0 : ℝ) < d := by linarith
  set L := -Real.log (1 - 1 / (d : ℝ)) with hL
  have hLpos : 0 < L := by
    have h1 : 0 < 1 - 1 / (d : ℝ) := by
      rw [sub_pos, div_lt_one hdpos]; exact hd1
    have h2 : 1 - 1 / (d : ℝ) < 1 := by
      have : 0 < 1 / (d : ℝ) := by positivity
      linarith
    have := Real.log_neg h1 h2
    linarith
  refine ⟨1 / (8 * d * Real.log d), 2 / L + 1, by positivity, by positivity, 4 * d ^ 2, ?_⟩
  intro K _ _ hq
  rw [AGYBridge.minimum_eq hd]
  obtain ⟨hlo, hhi⟩ := Conjectures.AsgarliGhiocaYip.pencil_bounds (K := K) hd hq
  have hq16 : (16 : ℝ) ≤ Fintype.card K := by
    have : 16 ≤ Fintype.card K := le_trans (by nlinarith) hq
    exact_mod_cast this
  have hlogq : 1 ≤ Real.log (Fintype.card K) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  constructor
  · rw [one_div_mul_eq_div]
    exact hlo.le
  · have hfl : (⌊2 * Real.log (Fintype.card K) / L⌋₊ : ℝ) ≤ 2 * Real.log (Fintype.card K) / L :=
      Nat.floor_le (by positivity)
    have hcast : (Conjectures.AsgarliGhiocaYip.blockingNumber K d : ℝ) ≤
        (⌊2 * Real.log (Fintype.card K) / L⌋₊ : ℝ) + 1 := by exact_mod_cast hhi
    calc (Conjectures.AsgarliGhiocaYip.blockingNumber K d : ℝ)
        ≤ 2 * Real.log (Fintype.card K) / L + 1 := by linarith
      _ ≤ (2 / L + 1) * Real.log (Fintype.card K) := by
        rw [add_mul, one_mul, div_mul_eq_mul_div]
        linarith
