-- Prove2me | solution 1 for OAI.Computability.BorderVNP.Diagonal.geometric_branch_excludes_unit_evaluator
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T16:01:20.734609+00:00
-- url     : https://prove2.me/submissions/09d51be6-612a-4f97-96f0-8baa931142e9

import Mathlib
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
-- OAI.Computability.VPVNP.LinearNormalizationTower
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]

theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayRows
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K : Type*} {t : ℕ} {ι : Type*}

/-- Each of the `t` exponents admits at most `D + 1` choices. -/
theorem card_boundedMonomial_le (t D : ℕ) :
    Fintype.card (BoundedMonomial t D) ≤ (D + 1) ^ t := by
  simpa using Fintype.card_le_of_injective (BoundedMonomial.encode (t := t) (D := D))
    BoundedMonomial.encode_injective

section

variable [CommSemiring K]

/-- The coefficient of a monomial multiple is the original coefficient with its
exponent shifted, or zero if one of the exponents is too small. -/
theorem macaulayMatrix_apply (F : ι → MvPolynomial (Fin t) K) {L D : ℕ}
    (r : ι × BoundedMonomial t L) (j : BoundedMonomial t D) :
    macaulayMatrix F L D r j =
      if r.2.val ≤ j.val then (F r.1).coeff (j.val - r.2.val) else 0 := by
  change (monomial r.2.val 1 * F r.1).coeff j.val = _
  simp [coeff_monomial_mul']

private theorem rowSpan_eq (F : ι → MvPolynomial (Fin t) K) (L D : ℕ) :
    Submodule.span K (Set.range (macaulayMatrix F L D).row) =
      (polynomialRows F L).map (coefficientRow D) := by
  rw [polynomialRows, Submodule.map_span, ← Set.range_comp]
  rfl

private theorem mul_mem_rows (F : ι → MvPolynomial (Fin t) K) {L : ℕ} (i : ι)
    (g : MvPolynomial (Fin t) K) (hg : g.totalDegree ≤ L) : g * F i ∈ polynomialRows F L := by
  have he : g * F i = ∑ a ∈ g.support, g.coeff a • (monomial a 1 * F i) := by
    conv_lhs => rw [g.as_sum, Finset.sum_mul]
    simp only [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.sum_mem _ fun a ha ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(i, ⟨a, (le_totalDegree ha).trans hg⟩), rfl⟩

/-- Bounded multipliers express the coefficient row of a polynomial combination
in the span of the Macaulay rows, over any commutative semiring. -/
theorem coefficientRow_sum_mul_mem [Fintype ι] (F A : ι → MvPolynomial (Fin t) K)
    {L : ℕ} (D : ℕ) (hA : ∀ i, (A i).totalDegree ≤ L) :
    coefficientRow D (∑ i, A i * F i) ∈ Submodule.span K (Set.range (macaulayMatrix F L D).row) := by
  rw [rowSpan_eq]
  exact ⟨_, Submodule.sum_mem _ fun i _ ↦ mul_mem_rows F i _ (hA i), rfl⟩

end

variable [Field K]

private theorem eq_of_coefficientRow_eq {D : ℕ} {p q : MvPolynomial (Fin t) K}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (he : coefficientRow D p = coefficientRow D q) : p = q := by
  ext a
  by_cases ha : a.sum (fun _ e ↦ e) ≤ D
  · exact congrFun he ⟨a, ha⟩
  · have hp' : a ∉ p.support := fun h ↦ ha ((le_totalDegree h).trans hp)
    have hq' : a ∉ q.support := fun h ↦ ha ((le_totalDegree h).trans hq)
    simp_all [mem_support_iff]

private theorem rows_degree_le (F : ι → MvPolynomial (Fin t) K) {d L : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ d) :
    polynomialRows F L ≤ restrictTotalDegree (Fin t) K (L + d) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨i, a⟩, rfl⟩
  apply (mem_restrictTotalDegree ..).mpr
  exact (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_monomial_le _ _).trans a.prop) (hF i))

/-- A coefficient row in the Macaulay row space vanishes at all common zeros of the
equations, including zeros in arbitrary extension fields. -/
theorem aeval_eq_zero_of_row_mem {E : Type*} [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) {L d : ℕ} (hF : ∀ i, (F i).totalDegree ≤ d)
    (p : MvPolynomial (Fin t) K) (hp : p.totalDegree ≤ L + d)
    (hrow : coefficientRow (L + d) p ∈ Submodule.span K (Set.range (macaulayMatrix F L (L + d)).row))
    (x : Fin t → E) (hx : ∀ i, aeval x (F i) = 0) : aeval x p = 0 := by
  rw [rowSpan_eq] at hrow
  obtain ⟨q, hq, he⟩ := hrow
  have hdeg := (mem_restrictTotalDegree ..).mp (rows_degree_le F hF hq)
  have heq := eq_of_coefficientRow_eq hdeg hp he
  subst p
  have hker : polynomialRows F L ≤ LinearMap.ker (aeval x).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change aeval x (monomial a.val 1 * F i) = 0
    simp [hx i]
  exact hker hq

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayRelations
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Membership of a row over the base field descends through any field extension.
Apply a base-linear retraction of the scalar inclusion to the coefficient equations. -/
theorem rowSpan_descent {I J : Type*} [Fintype I] (M : Matrix I J K) (v : J → K)
    (hv : (fun j ↦ algebraMap K E (v j)) ∈
      Submodule.span E (Set.range (M.map (algebraMap K E)).row)) :
    v ∈ Submodule.span K (Set.range M.row) := by
  let φ := Algebra.linearMap K E
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K E).injective)
  have hfix (k : K) : ψ (algebraMap K E k) = k := DFunLike.congr_fun hψ k
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hv
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ ψ (c i), ?_⟩
  ext j
  have hj : ∑ i, (M i j) • c i = algebraMap K E (v j) := by
    simpa [Algebra.smul_def, mul_comm, Matrix.row, Matrix.map_apply,
      Finset.sum_apply] using congrFun hc j
  simpa [Finset.sum_apply, mul_comm, Matrix.row, hfix] using congrArg ψ hj

variable {t : ℕ} {ι : Type*} [Fintype ι]

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.ParseGrammar
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial

namespace ParseGrammar

variable {R V H : Type*} {n : ℕ}

theorem split_degrees (d : Fin n) (b : Fin d.val) :
    ((leftDegree d b).val + 1) + ((rightDegree d b).val + 1) = d.val + 1 := by
  change b.val + 1 + (d.val - 1 - b.val + 1) = d.val + 1
  have := b.isLt
  omega

variable [Fintype V] [Fintype H] [CommSemiring R]

theorem eval_terminal (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val = 0) (h : H) :
    G.eval d h = ∑ v, C (G.terminal h v) * X v := by
  rw [eval]; simp [hd]

theorem eval_binary (G : ParseGrammar R V H n) {d : Fin n} (hd : d.val ≠ 0) (h : H) :
    G.eval d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * G.eval (leftDegree d b) i * G.eval (rightDegree d b) j := by
  rw [eval]; simp [hd]

/-- The recursive evaluation agrees with every state table that satisfies the grammar
equations, simultaneously for all states and positive degrees through `n`. -/
theorem eval_eq_of_recurrence (G : ParseGrammar R V H n) (f : Fin n → H → MvPolynomial V R)
    (hterminal : ∀ d h, d.val = 0 → f d h = ∑ v, C (G.terminal h v) * X v)
    (hbinary : ∀ d h, d.val ≠ 0 → f d h = ∑ b, ∑ i, ∑ j,
      C (G.binary d h b i j) * f (leftDegree d b) i * f (rightDegree d b) j)
    (d : Fin n) (h : H) : G.eval d h = f d h := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    by_cases hd : d.val = 0
    · rw [eval_terminal _ hd, hterminal _ _ hd]
    · rw [eval_binary _ hd, hbinary _ _ hd]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ih _ (leftDegree_lt d b) i, ih _ (rightDegree_lt d b) j]

variable (G : ParseGrammar R V H n)

/-- Expansion of the state polynomial as a sum over the actual ordered parse trees.
The multiplicative terminal monomial reads the leaves in their left-to-right order. -/
theorem eval_eq_sum (d : Fin n) (h : H) :
    G.eval d h = ∑ p : OrderedParse V H d.val,
      C (G.weight d h p) * (p.leaves.map (X (R := R))).prod := by
  classical
  apply G.eval_eq_of_recurrence
    (fun d h ↦ ∑ p : OrderedParse V H d.val, C (G.weight d h p) * (p.leaves.map X).prod)
  · rintro ⟨d, hd⟩ h rfl
    rw [← (OrderedParse.leafEquiv (V := V) (H := H)).symm.sum_comp]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change C (G.weight ⟨0, hd⟩ h (.leaf v)) * (List.map X [v]).prod = _
    simp
  · rintro ⟨k, hk⟩ h hpos
    cases k with
    | zero => exact (hpos rfl).elim
    | succ k =>
      rw [← (OrderedParse.nodeEquiv (V := V) (H := H) k).symm.sum_comp]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change C (G.weight ⟨k+1, hk⟩ h (.node b i j l r)) *
        (List.map X (l.leaves ++ r.leaves)).prod = _
      simp only [weight_node, map_mul, List.map_append, List.prod_append]
      ac_rfl

end ParseGrammar

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationLine
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]

private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩

private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩

private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]

/-- Restriction to an affine line cannot increase the total degree. -/
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)

/-- Only the top homogeneous component contributes to the coefficient of the
highest possible power of the line parameter. -/
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [ite_eq_right hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationRoot
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]

theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationDirection
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

/-- A monomial of maximal degree survives in the top homogeneous component. -/
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h

/-- Choose a direction avoiding both the coordinate hyperplane and the zero set
of the highest homogeneous part. -/
theorem exists_direction {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) K} (hp : p ≠ 0) :
    ∃ v : Fin (n + 1) → K, v 0 ≠ 0 ∧ eval v (homogeneousComponent p.totalDegree p) ≠ 0 := by
  classical
  by_contra! h
  apply mul_ne_zero (X_ne_zero (R := K) (0 : Fin (n + 1))) (topComponent_ne_zero hp)
  apply MvPolynomial.funext
  intro v
  by_cases hv : v 0 = 0
  · simp [hv]
  · simp [h v hv]

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationStep
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

private theorem aeval_line {K B A I : Type*} [CommSemiring K] [CommSemiring B] [CommSemiring A]
    [Algebra K B] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A) :
    Polynomial.aeval x (line p h v) =
      aeval (fun i => algebraMap B A (h i) + v i • x) p := by
  let f : Polynomial B →ₐ[K] A := (Polynomial.aeval x).restrictScalars K
  change f (aeval _ p) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun z : I → A => aeval z p)
  funext i
  simp [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply K B A]

/-- A nontrivial polynomial relation permits removing one generator by a linear
change of coordinates, with an integral extension of the resulting algebra. -/
theorem exists_integral_shear {K A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {n : ℕ} (g : Fin (n + 1) → A)
    (hg : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n + 1),
      IsIntegral (Algebra.adjoin K (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rcases subsingleton_or_nontrivial A with hs | hs
  · refine ⟨0, fun i => ?_⟩
    rw [Subsingleton.elim (g i) 0]
    exact isIntegral_zero
  rw [injective_iff_map_eq_zero] at hg
  push Not at hg
  obtain ⟨p, hp, hne⟩ := hg
  obtain ⟨v, hv, htop⟩ := exists_direction hne
  let w (j : Fin n) := v j.succ * (v 0)⁻¹
  let sh (j : Fin n) := g j.succ - w j • g 0
  let B := Algebra.adjoin K (Set.range sh)
  let h : Fin (n + 1) → B :=
    Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n + 1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = g 0
      simp [smul_smul, hv]
    · change sh j + v j.succ • ((v 0)⁻¹ • g 0) = g j.succ
      simp [sh, w, smul_smul]
  have hroot : Polynomial.aeval x (line p h v) = 0 := by
    rw [aeval_line, funext coords]
    exact hp
  have hx : IsIntegral B x := isIntegral_of_line_root p h v x htop hroot
  refine ⟨w, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalizationDimension
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

/-- Integrality of an algebra homomorphism makes each target element integral
over its image subalgebra. -/
theorem isIntegral_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : f.IsIntegral)
    (p : B) : IsIntegral f.range p :=
  RingHom.IsIntegralElem.of_comp
    (f := f.rangeRestrict.toRingHom) (g := algebraMap f.range B) (hf p)

/-- Integrality over the image characterizes an integral homomorphism. -/
theorem isIntegral_iff_range {K A B : Type*} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
    f.IsIntegral ↔ ∀ p : B, IsIntegral f.range p := by
  refine ⟨isIntegral_range f, fun h ↦ ?_⟩
  exact RingHom.IsIntegral.trans f.rangeRestrict.toRingHom (algebraMap f.range B)
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective) h

/-- The image of the source variables is a transcendence basis of the target,
so the two polynomial rings have the same number of variables. -/
theorem numVars_eq_of_integral_injective {K : Type*} [Field K] {s m : ℕ}
    (f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K)
    (hf : Function.Injective f) (hi : f.IsIntegral) : s = m := by
  let P := MvPolynomial (Fin s) K
  let Q := MvPolynomial (Fin m) K
  let : Algebra P Q := f.toRingHom.toAlgebra
  let : IsScalarTower K P Q := .of_algebraMap_eq fun k ↦ (f.commutes k).symm
  let : FaithfulSMul P Q := (faithfulSMul_iff_algebraMap_injective P Q).mpr hf
  let : Algebra.IsIntegral P Q := ⟨hi⟩
  have h := (IsTranscendenceBasis.mvPolynomial (Fin s) K).algebraMap_comp (A := Q)
  simpa using h.cardinalMk_eq (IsTranscendenceBasis.mvPolynomial (Fin m) K)

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.LinearNormalization
section

namespace OAI
namespace Computability
namespace VPVNP

namespace LinearNormalization

open MvPolynomial

variable {K A : Type*} [Field K] [Infinite K] [CommRing A] [Nontrivial A] [Algebra K A]

/-- Linear normalization for a tuple whose generated subalgebra has an integral
extension to the whole ambient algebra. -/
theorem exists_of_integral_adjoin {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range g)) a) :
    ∃ (s : ℕ) (Q : Fin s → A),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin s) K →ₐ[K] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin K (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, g, fun j => j.elim0, ?_, hg⟩
    intro p q he
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at he ⊢
    exact congrArg C ((algebraMap K A).injective (by simpa only [aeval_C] using he))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n + 1)) K →ₐ[K] A)
    · exact ⟨n + 1, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := exists_integral_shear g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨s, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin K (Set.range g')) g hv a (hg a))
    refine ⟨s, Q, fun j => ?_, hinj, hint⟩
    have hle : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact hle (hQ j)

/-- An explicitly generated polynomial algebra in `m` variables has an integral
normalization by exactly `m` linear combinations of the given generators. -/
theorem exists_linear_normalization {m : ℕ} {I : Type*} [Fintype I]
    (g : I → MvPolynomial (Fin m) K) (hg : Algebra.adjoin K (Set.range g) = ⊤) :
    ∃ Q : Fin m → MvPolynomial (Fin m) K,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) ∧
      ∀ p : MvPolynomial (Fin m) K, IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K).range p := by
  let g' := g ∘ (Fintype.equivFin I).symm
  have hr : Set.range g' = Set.range g := (Fintype.equivFin I).symm.surjective.range_comp g
  have hgi (p : MvPolynomial (Fin m) K) : IsIntegral (Algebra.adjoin K (Set.range g')) p := by
    let t : Algebra.adjoin K (Set.range g') := ⟨p, by rw [hr, hg]; trivial⟩
    exact isIntegral_algebraMap (x := t)
  obtain ⟨s, Q, hspan, hinj, hint⟩ := exists_of_integral_adjoin g' hgi
  let f : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin m) K := aeval Q
  have h : ∀ p : MvPolynomial (Fin m) K, IsIntegral f.range p := by
    have hrange : Algebra.adjoin K (Set.range Q) = f.range := Algebra.adjoin_range_eq_range_aeval K Q
    exact hrange ▸ hint
  have hsm := numVars_eq_of_integral_injective f hinj ((isIntegral_iff_range f).2 h)
  subst s
  exact ⟨Q, fun j => hr ▸ hspan j, hinj, h⟩

end LinearNormalization

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronSimplex
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- There are strictly more input monomials in the two blocks than there are
output monomials of the possible substituted degrees. -/
theorem perron_simplex_card_lt (m D : ℕ) :
    Fintype.card (Simplex m (perronSimplexBound m D * D)) <
      Fintype.card (Fin (perronRadius m D + 1) × Simplex m (perronRadius m D)) := by
  let B := perronRadius m D
  let q := 2 * (D + 1)
  have hq : 0 < q := Nat.mul_pos Nat.zero_lt_two (Nat.succ_pos D)
  have hd : perronSimplexBound m D * D ≤ B * q := by
    change 2 * B * D ≤ B * (2 * (D + 1))
    rw [Nat.mul_comm 2 B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hle := Fintype.card_le_of_embedding (divideSimplex (m := m) hq hd)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hle ⊢
  change _ ≤ Fintype.card (Simplex m B) * B at hle
  have : Nonempty (Simplex m B) := ⟨⟨fun _ ↦ 0, by simp⟩⟩
  exact hle.trans_lt (by rw [Nat.mul_comm]; exact
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self B) Fintype.card_pos)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronRelation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E : Type*} [Field E]

private theorem relation_of_count {X Y I J : Type*}
    [Fintype X] [Fintype I] [Fintype J] (g : X → MvPolynomial Y E)
    {D b : ℕ} (hg : ∀ i, (g i).totalDegree ≤ D)
    (s : I → X →₀ ℕ) (hinj : Function.Injective s)
    (hdeg : ∀ i, ∑ x, s i x ≤ b) (t : J → Y →₀ ℕ)
    (hcovers : ∀ d : Y →₀ ℕ, d.sum (fun _ n => n) ≤ b * D → ∃ j, t j = d)
    (hcard : Fintype.card J < Fintype.card I) :
    ∃ W : MvPolynomial X E, W ≠ 0 ∧ W.totalDegree ≤ b ∧ aeval g W = 0 := by
  classical
  let image (i : I) : MvPolynomial Y E := ∏ x, g x ^ s i x
  have image_deg (i : I) : (image i).totalDegree ≤ b * D := calc
    _ ≤ ∑ x, (g x ^ s i x).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ x, s i x * D := Finset.sum_le_sum fun x _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg x))
    _ ≤ b * D := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (hdeg i)
  let vectors (i : I) (j : J) := (image i).coeff (t j)
  have hdep : ¬ LinearIndependent E vectors := by
    intro h
    exact hcard.not_ge (by simpa only [Module.finrank_pi] using h.fintype_card_le_finrank)
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let W : MvPolynomial X E := ∑ u, monomial (s u) (a u)
  have nonzero : W ≠ 0 := by
    intro hz
    have h := congrArg (fun p : MvPolynomial X E => p.coeff (s i)) hz
    exact hi (by simpa [W, coeff_sum, coeff_monomial, hinj.eq_iff] using h)
  refine ⟨W, nonzero, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact hdeg u
  · have him : aeval g W = ∑ u, a u • image u := by
      simp only [W, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finsupp.prod_fintype _ _ (by simp)]
    rw [him]
    let p := ∑ u, a u • image u
    change p = 0
    have hp : p.totalDegree ≤ b * D := totalDegree_finsetSum_le fun u _ =>
      (totalDegree_smul_le (a u) (image u)).trans (image_deg u)
    apply MvPolynomial.ext
    intro d
    by_cases hmem : d ∈ p.support
    · obtain ⟨j, rfl⟩ := hcovers d ((le_totalDegree hmem).trans hp)
      simpa [p, vectors, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun ha j
    · simpa using not_ne_iff.mp (mt mem_support_iff.mpr hmem)

private theorem sourceDegree_injective {m b : ℕ} :
    Function.Injective (sourceDegree (m := m) (b := b)) := by
  intro u v h
  apply Prod.ext
  · exact Fin.ext (DFunLike.congr_fun h 0)
  · apply Subtype.ext
    funext i
    exact Fin.ext (DFunLike.congr_fun h i.succ)

private theorem sum_sourceDegree_le {m b : ℕ} (u : Fin (b + 1) × Simplex m b) :
    ∑ x, sourceDegree u x ≤ 2 * b := by
  rw [Fin.sum_univ_succ, two_mul]
  exact Nat.add_le_add (Nat.le_of_lt_succ u.1.isLt) u.2.property

private theorem targetDegree_covers {m T : ℕ} (d : Fin m →₀ ℕ)
    (h : d.sum (fun _ n => n) ≤ T) : ∃ v : Simplex m T, targetDegree v = d := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  have hb (i : Fin m) : d i ≤ T :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans h
  refine ⟨⟨fun i => ⟨d i, Nat.lt_succ_of_le (hb i)⟩, h⟩, ?_⟩
  ext i
  rfl

/-- Any `m + 1` polynomials of degree at most `D` in `m` variables satisfy a
nonzero formal polynomial relation of total degree at most `2 * (2 * (D + 1)) ^ m`. -/
theorem perron_relation {m D : ℕ} (g : Fin (m + 1) → MvPolynomial (Fin m) E)
    (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ W : MvPolynomial (Fin (m + 1)) E,
      W ≠ 0 ∧ W.totalDegree ≤ perronSimplexBound m D ∧ aeval g W = 0 :=
  relation_of_count g hg (sourceDegree (b := perronRadius m D)) sourceDegree_injective
    sum_sourceDegree_le targetDegree targetDegree_covers (perron_simplex_card_lt m D)

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RankMinors
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open Set
open Set.powersetCard
open VPVNP.Crossing

variable {K : Type*} [Field K] {n m q : ℕ}

private theorem det_submatrix_ne_zero_iff (M : Matrix (Fin n) (Fin m) K)
    (hq : M.rank = q) (rows : Fin q → Fin n) (cols : Fin q → Fin m) :
    (M.submatrix rows cols).det ≠ 0 ↔
      LinearIndependent K (M.row ∘ rows) ∧ LinearIndependent K (M.col ∘ cols) := by
  let restrict := LinearMap.funLeft K K cols
  constructor
  · intro h
    exact ⟨LinearIndependent.of_comp restrict (Matrix.linearIndependent_rows_of_det_ne_zero h),
      LinearIndependent.of_comp (LinearMap.funLeft K K rows)
        (Matrix.linearIndependent_cols_of_det_ne_zero h)⟩
  · rintro ⟨hrows, hcols⟩
    -- The selected rows span the whole row space before restriction to the columns.
    have hspan : Submodule.span K (range (M.row ∘ rows)) = Submodule.span K (range M.row) := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact Submodule.span_mono (range_comp_subset_range ..)
      · rw [← M.rank_eq_finrank_span_row, hq]
        simpa [Set.finrank] using (linearIndependent_iff_card_eq_finrank_span.mp hrows).symm
    -- Restricting both equal spaces to the selected columns preserves equality.
    have hrank : (M.submatrix rows cols).rank = (M.submatrix id cols).rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      have hs := congrArg (Submodule.map restrict) hspan
      rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at hs
      exact congrArg (fun S : Submodule K (Fin q → K) => Module.finrank K S) hs
    have hfull : (M.submatrix rows cols).rank = Fintype.card (Fin q) := by
      rw [hrank, Matrix.rank_eq_finrank_span_cols]
      exact (linearIndependent_iff_card_eq_finrank_span.mp hcols).symm
    have h : LinearIndependent K (M.submatrix rows cols).row := by
      apply linearIndependent_iff_card_eq_finrank_span.mpr
      exact hfull.symm.trans (Matrix.rank_eq_finrank_span_row _)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)).ne_zero

/-- At the rank of the matrix, the nonzero minors are precisely the pairs of
independent row and column selections. -/
theorem compound_ne_zero_iff (M : Matrix (Fin n) (Fin m) K) (hq : M.rank = q)
    (I : powersetCard (Fin n) q) (J : powersetCard (Fin m) q) :
    compound q M I J ≠ 0 ↔
      LinearIndependent K (fun i : I.val => M.row i.val) ∧
      LinearIndependent K (fun j : J.val => M.col j.val) := by
  rw [compound, det_submatrix_ne_zero_iff M hq]
  apply and_congr
  · exact linearIndependent_equiv (R := K) (f := fun i : I.val => M.row i.val)
      (orderIsoOfFin I).toEquiv
  · exact linearIndependent_equiv (R := K) (f := fun j : J.val => M.col j.val)
      (orderIsoOfFin J).toEquiv

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueBox
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Each coordinate of an embedded polynomial monomial is between zero and the total degree. -/
theorem polynomial_coordinate_bounds (g : MvPolynomial (Option σ) E)
    {e : Exponent σ} (he : e ∈ (toLaurent g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ g.totalDegree := by
  classical
  change e ∈ ((AddMonoidAlgebra.coeff g).mapDomain (polynomialExponents _)).support at he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  change 0 ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ g.totalDegree
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (g.degreeOf_le_totalDegree i)⟩

/-- The interval of possible shifts of a test exponent, including possible cancellations. -/
theorem equationProduct_coordinate_bounds [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) {e : Exponent σ}
    (he : e ∈ (equationProduct q g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ ((q - 1) * ∑ j, (g j).totalDegree : ℕ) := by
  obtain ⟨hl, hu⟩ := polynomial_coordinate_bounds _ he i
  refine ⟨hl, hu.trans ?_⟩
  exact_mod_cast calc
    (∏ j, g j ^ (q - 1)).totalDegree ≤ ∑ j, (g j ^ (q - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j, (q - 1) * (g j).totalDegree := Finset.sum_le_sum fun j _ =>
      MvPolynomial.totalDegree_pow _ _
    _ = _ := (Finset.mul_sum ..).symm

private theorem mem_source_of_mem_extract {q : ℕ} {hq : 0 < q} {root : E →+* E}
    {f : Laurent σ E} {d : Exponent σ} (hd : d ∈ (extract q hq root f).coeff.support) :
    sourceIndex q d ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff] at hd ⊢
  intro hz
  exact hd ((extract_coeff ..).trans (by rw [hz, map_zero]))

/-- Each exponent before extraction is the sum of an exponent of the test and a
nonnegative shift whose coordinates are bounded by `(q − 1) S`. -/
theorem before_extraction_bounds [Fintype ι] (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (f : Laurent σ E) {j : Exponent σ} (hj : j ∈ (f * equationProduct q g).coeff.support) :
    ∃ e ∈ f.coeff.support, ∀ i, e i ≤ j i ∧
      j i ≤ e i + ((q - 1) * ∑ k, (g k).totalDegree : ℕ) := by
  classical
  obtain ⟨e, he, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := equationProduct_coordinate_bounds q g ha i
  change e i ≤ e i + a i ∧ e i + a i ≤ _
  omega

private theorem extracted_nonnegative {q d : ℤ} (hq : 0 < q) (hl : 0 ≤ q * d + q - 1) :
    0 ≤ d := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hq.le
  linarith

private theorem extracted_lower {q H d : ℤ} (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hl : -H ≤ q * d + q - 1) : -H ≤ d := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show d ≤ -H - 1 by omega) (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hH]

private theorem extracted_upper {q S L d : ℤ} (hq : 2 ≤ q) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hu : q * d + q - 1 ≤ 4 * (L + S + 2) + (q - 1) * S) :
    d + L ≤ 4 * (L + S + 2) := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show 4 * (L + S + 2) - L + 1 ≤ d by omega)
    (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3 * L + 3 * S + 10 by omega)]

/-- The support of (10.3) stays in the same box. The shift `μ` has zero Laurent coordinate
and coordinate bounds `0 ≤ μᵢ ≤ L`, as follows in particular from its total degree bound. -/
theorem row_supported [Fintype ι] {q L : ℕ} (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) (he : InBox (radius L (∑ k, (g k).totalDegree)) e)
    (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    {k : Exponent σ} (hk : k ∈ (rowPolynomial q (by omega) g root a b e μ).coeff.support) :
    InBox (radius L (∑ j, (g j).totalDegree)) k := by
  classical
  let S := ∑ j, (g j).totalDegree
  let H := radius L S
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hk)
  have hs := mem_source_of_mem_extract hd
  obtain ⟨u, hu, hb⟩ := before_extraction_bounds q g _ hs
  have hue : u = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  have hh (i : Option σ) := hb i
  have hwidth : (((q - 1) * S : ℕ) : ℤ) = ((q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have upper (i : Option σ) (hi : e i ≤ H) : d i + L ≤ H := by
    apply le_trans (extracted_upper hq' (Int.natCast_nonneg S) (Int.natCast_nonneg L) ?_) hH.ge
    have h := (hh i).2
    change (q : ℤ) * d i + q - 1 ≤ e i + (((q - 1) * S : ℕ) : ℤ) at h
    rw [hwidth] at h
    linarith
  constructor
  · change - (H : ℤ) ≤ μ none + d none ∧ μ none + d none ≤ H
    rw [hμt, zero_add]
    refine ⟨extracted_lower (by omega) (Int.natCast_nonneg H) (he.1.1.trans (hh none).1), ?_⟩
    have := upper none he.1.2
    omega
  · intro i
    have hpos := extracted_nonnegative (by omega : (0 : ℤ) < q) ((he.2 i).1.trans (hh _).1)
    have htop := upper _ (he.2 i).2
    have := hμ i
    change 0 ≤ μ (some i) + d (some i) ∧ μ (some i) + d (some i) ≤ H
    omega

/-- For any test in `E[X,t,t⁻¹]`, taking `Q` larger than the absolute values of its
exponents brings the extracted test into the fixed box, independently of the test's degree. -/
theorem large_extraction_supported [Fintype ι] {Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i))
    (hlarge : ∀ e ∈ f.coeff.support, ∀ i, (e i).natAbs < Q)
    {d : Exponent σ} (hd : d ∈ (extract Q hQ root (f * equationProduct Q g)).coeff.support) :
    InBox (radius L (∑ k, (g k).totalDegree)) d := by
  let S := ∑ k, (g k).totalDegree
  let H := radius L S
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hS : (0 : ℤ) ≤ S := Int.natCast_nonneg S
  have hwidth : (((Q - 1) * S : ℕ) : ℤ) = ((Q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨e, he, hspan⟩ := before_extraction_bounds Q g f (mem_source_of_mem_extract hd)
  have hsmall (i : Option σ) : - (Q : ℤ) < e i ∧ e i < Q := by
    have h := hlarge e he i
    omega
  have upper (i : Option σ) : d i ≤ S := by
    have hu := (hspan i).2
    change (Q : ℤ) * d i + Q - 1 ≤ e i + (((Q - 1) * S : ℕ) : ℤ) at hu
    rw [hwidth] at hu
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left (show (S : ℤ) + 1 ≤ d i by omega) hQ'.le
    nlinarith [(hsmall i).2]
  constructor
  · have hl := (hspan none).1
    change e none ≤ (Q : ℤ) * d none + Q - 1 at hl
    have hlow : -1 ≤ d none := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show d none ≤ -2 by omega) hQ'.le
      linarith [(hsmall none).1]
    have hu := upper none
    change - (H : ℤ) ≤ d none ∧ d none ≤ H
    omega
  · intro i
    have hpos := extracted_nonnegative hQ' ((hpoly e he i).trans (hspan _).1)
    have hu := upper (some i)
    change 0 ≤ d (some i) ∧ d (some i) ≤ H
    omega

/-- A positive power of any integer `p ≥ 2` suffices to compress a prescribed finite test
into the box. This auxiliary power may depend on the test. -/
theorem exists_large_extraction [Fintype ι] [Fintype σ] {p : ℕ} (hp : 2 ≤ p) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i)) :
    ∃ u > 0, ∀ root : E →+* E, ∀ d ∈
      (extract (p ^ u) (pow_pos (by omega) _) root (f * equationProduct (p ^ u) g)).coeff.support,
      InBox (radius L (∑ k, (g k).totalDegree)) d := by
  classical
  let T := ∑ e ∈ f.coeff.support, ∑ i, (e i).natAbs
  refine ⟨T + 1, by omega, fun root d hd => ?_⟩
  apply large_extraction_supported _ L g root f hpoly _ hd
  intro e he i
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (e j).natAbs) (Finset.mem_univ i)
  have he' := Finset.single_le_sum (fun e' _ => Nat.zero_le (∑ j, (e' j).natAbs)) he
  have h : (e i).natAbs ≤ T := hi.trans he'
  exact (h.trans (Nat.le_succ T)).trans_lt (Nat.lt_pow_self (by omega))

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueBoxIndex
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

variable {σ : Type*}

/-- The number of Laurent monomial tests in the residue pin vector. -/
theorem box_card [Fintype σ] (H : ℕ) :
    Fintype.card {e : Exponent σ // InBox H e} =
      (2 * H + 1) * (H + 1) ^ Fintype.card σ := by
  classical
  rw [Fintype.card_congr (boxEquiv H), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end ResidueBox

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsBasis
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E k : Type*} [Field E] [Field k] [Algebra k E] [Fintype σ] [Fintype ι] [Fintype β]

/-- A supported Laurent polynomial is the sum of its single monomials over the finite box. -/
theorem sum_box_single (H : ℕ) (f : Laurent σ E)
    (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    ∑ i : {e : Exponent σ // InBox H e}, AddMonoidAlgebra.single i.val (f.coeff i.val) = f := by
  classical
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext e
  simp only [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  by_cases he : InBox H e
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
    · simp
  · have hz : f.coeff e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hs e h))
    rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.single_eq_of_ne (fun h => he (h.symm ▸ j.property))

/-- The dual pairing of the prime-field coordinates with the pin vector recovers the
functional on any Laurent polynomial supported in the box. -/
theorem coordinates_pair (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    (∑ i : Index β σ H, B.repr (f.coeff i.2.val) i.1 * pin B H ℓ i) = ℓ f := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ e : {e : Exponent σ // InBox H e}, ℓ (AddMonoidAlgebra.single e.val (f.coeff e.val)) := by
      apply Finset.sum_congr rfl
      intro e _
      let L := ℓ.comp (AddMonoidAlgebra.lsingle (R := k) e.val)
      have h := congrArg L (B.sum_repr (f.coeff e.val))
      simpa only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
        AddMonoidAlgebra.lsingle_apply, pin, test] using h
    _ = _ := by rw [← map_sum, sum_box_single H f hs]

/-- Multiplication by the concrete coefficient matrix evaluates each transformed basis test. -/
theorem weights_mul_pin (B : Basis β k E) (L q : ℕ) (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a : E)
    (μ : Exponent σ) (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (ℓ : Laurent σ E →ₗ[k] k) :
    let H := radius L (∑ t, (g t).totalDegree)
    weights B H q (by omega) g root μ a *ᵥ pin B H ℓ =
      fun i => ℓ (rowPolynomial q (by omega) g root a (B i.1) i.2.val μ) := by
  funext i
  apply coordinates_pair
  exact fun _ he => row_supported hq g root a (B i.1) i.2.val μ i.2.property hμt hμ he

/-- One nonzero test supported in the box suffices for nonvanishing of the concrete pin. -/
theorem exists_nonzero_pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) (hne : ℓ f ≠ 0) :
    ∃ i, pin B H ℓ i ≠ 0 := by
  by_contra! h
  apply hne
  rw [← coordinates_pair B H ℓ f hs]
  simp [h]

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAmbientCartier
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped Classical

variable {K σ : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The output coefficient is the inverse Frobenius of the coefficient at the shifted index. -/
theorem ambientCartier_coeff (f : Laurent σ K) (d : Exponent σ) :
    (ambientCartier p u f).coeff d =
    (iterateFrobeniusEquiv K p u).symm (f.coeff (sourceIndex (p ^ u) d)) := rfl

/-- Extraction respects addition, including cancellation of Laurent monomials. -/
theorem ambientCartier_add (f g : Laurent σ K) :
    ambientCartier p u (f + g) = ambientCartier p u f + ambientCartier p u g := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

/-- Extracting from zero returns zero. -/
theorem ambientCartier_zero : ambientCartier p u (0 : Laurent σ K) = 0 := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

/-- Two successive ambient extractions give the extraction at the product of their powers. -/
theorem ambientCartier_comp (v : ℕ) (f : Laurent σ K) :
    ambientCartier p u (ambientCartier p v f) = ambientCartier p (u + v) f := by
  ext d
  simp only [ambientCartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  funext i
  simp only [sourceIndex, pow_add, Nat.cast_mul]
  ring

private theorem sourceIndex_sub (q : ℕ) (d e : Exponent σ) :
    sourceIndex q (-e + d) = -(q • e) + sourceIndex q d := by
  funext i
  change (q : ℤ) * (-e i + d i) + q - 1 = -(q • e i) + ((q : ℤ) * d i + q - 1)
  rw [nsmul_eq_mul]
  ring

/-- A `q`-th power can be pulled through the ambient Cartier operator. -/
theorem ambientCartier_pow_mul (D f : Laurent σ K) :
    ambientCartier p u (D ^ p ^ u * f) = D * ambientCartier p u f := by
  let : ExpChar (Laurent σ K) p := expChar_of_injective_ringHom
    (f := AddMonoidAlgebra.singleZeroRingHom) (RingHom.injective _) p
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (expChar_pow_pos K p u).ne', ambientCartier_zero]
  | add D G hD hG => rw [add_pow_expChar_pow, add_mul, ambientCartier_add, hD, hG, add_mul]
  | single e b =>
    ext d
    rw [ambientCartier_coeff, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, ambientCartier_coeff, sourceIndex_sub, map_mul]
    exact congrArg (· * _) ((iterateFrobeniusEquiv K p u).symm_apply_apply b)

/-- On a monomial with exponents between `0` and `q−1`, the extractor reads just the
top corner of the box. -/
theorem ambientCartier_reduced_single (r : Option σ → ℕ) (hr : ∀ i, r i < p ^ u) :
    ambientCartier p u (AddMonoidAlgebra.single (fun i => (r i : ℤ)) (1 : K)) =
      if r = (fun _ => p ^ u - 1) then 1 else 0 := by
  classical
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hit (d : Exponent σ) :
      (fun i => (r i : ℤ)) = sourceIndex q d ↔ r = (fun _ => q - 1) ∧ d = 0 := by
    constructor
    · intro h
      have hd (i : Option σ) : d i = 0 := by
        have h' := congrFun h i
        change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
        have hupper : (r i : ℤ) < q := by exact_mod_cast hr i
        rcases lt_trichotomy (d i) 0 with hh | hh | hh
        · have := mul_le_mul_of_nonneg_left (show d i ≤ -1 by omega) hq'.le
          linarith [Int.natCast_nonneg (r i)]
        · exact hh
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ d i by omega) hq'.le
          linarith
      refine ⟨?_, funext hd⟩
      funext i
      have h' := congrFun h i
      change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
      rw [hd, mul_zero, zero_add] at h'
      omega
    · rintro ⟨rfl, rfl⟩
      funext i
      change ((q - 1 : ℕ) : ℤ) = (q : ℤ) * 0 + q - 1
      rw [Nat.cast_sub (by omega), Nat.cast_one, mul_zero, zero_add]
  ext d
  rw [ambientCartier_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (iterateFrobeniusEquiv K p u).symm (if _ = sourceIndex q d then 1 else 0) =
    (if r = (fun _ => q - 1) then (1 : Laurent σ K) else 0).coeff d
  rw [hit d]
  by_cases ht : r = (fun _ => q - 1)
  · by_cases hd : d = 0
    · simp [ht, hd]
    · simp [ht, hd, AddMonoidAlgebra.one_def]
  · simp [ht]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueAmbientJet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped BigOperators
open ResidueBox

variable {ι σ K B A : Type*}

/-- Translation by constants preserves the coefficient of the top box monomial on reduced
representatives. The hypothesis describes the values of the coefficient functional on the
monomial basis. -/
theorem jet_top_translate [Fintype ι] [CommRing B] [CommRing A] [Algebra B A]
    (n : ℕ) (top : A →ₗ[B] B) (v : ι → B) (ε : ι → A)
    (hbasis : ∀ b : ι → ℕ, (∀ i, b i ≤ n) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => n) then 1 else 0)
    (r : ι → ℕ) (hr : ∀ i, r i ≤ n) :
    top (∏ i, (algebraMap B A (v i) + ε i) ^ r i) = if r = (fun _ => n) then 1 else 0 := by
  classical
  let s := Fintype.piFinset fun i => Finset.range (r i + 1)
  let c (b : ι → ℕ) := ∏ i, (v i ^ (r i - b i)) * (r i).choose (b i)
  have expand : (∏ i, (algebraMap B A (v i) + ε i) ^ r i) =
      ∑ b ∈ s, algebraMap B A (c b) * ∏ i, ε i ^ b i := by
    simp only [add_comm (algebraMap B A _), add_pow, Finset.prod_univ_sum, s]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [c]
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [expand, map_sum]
  have term (b : ι → ℕ) (hb : b ∈ s) :
      top (algebraMap B A (c b) * ∏ i, ε i ^ b i) =
        c b * (if b = (fun _ => n) then 1 else 0) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, hbasis]
    intro i
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
    exact Nat.le_trans (by omega) (hr i)
  by_cases h : r = (fun _ => n)
  · subst r
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (fun _ : ι => n)
      (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
    · rw [term _ (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
      simp [c]
    · intro b hb hn
      simp [term b hb, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ (fun _ => n) := by
      intro he
      apply h
      funext i
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
      rw [congrFun he i] at hi
      exact le_antisymm (hr i) (by omega)
    simp [term b hb, hbn]

/-- The embedding preserves individual chart monomials and coefficients. -/
theorem mixedToLaurent_single [CommSemiring K] (e : (σ → ℕ) × ℤ) (c : K) :
    mixedToLaurent (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (mixedIndex e) c :=
  AddMonoidAlgebra.mapDomain_single

/-- Formula for evaluation on a single chart monomial. -/
theorem mixedEval_single [Fintype σ] [CommRing K] [CommRing B] (φ : K →+* B)
    (v : σ → B) (t : Bˣ) (e : (σ → ℕ) × ℤ) (c : K) :
    mixedEval φ v t (AddMonoidAlgebra.single e c) = φ c * ((↑(t ^ e.2) : B) * ∏ i, v i ^ e.1 i) :=
  AddMonoidAlgebra.liftNCRingHom_single ..

/-- Evaluation commutes with a homomorphism of the target rings, including on negative
powers of the base parameter. -/
theorem mixedEval_map [Fintype σ] [CommRing K] [CommRing B] [CommRing A]
    (φ : K →+* B) (ψ : B →+* A) (v : σ → B) (t : Bˣ) (f : Mixed σ K) :
    ψ (mixedEval φ v t f) =
      mixedEval (ψ.comp φ) (fun i => ψ (v i)) (Units.map ψ.toMonoidHom t) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e c =>
    rw [mixedEval_single, mixedEval_single, map_mul, map_mul, map_prod]
    simp only [map_pow, RingHom.comp_apply]
    have ht := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) t e.2)
    rw [← ht]
    rfl

private theorem mixedEval_jet_pow [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar A p] (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ)
    (ε : Option σ → A) (hτ : (τ : A) = algebraMap B A (t : B) + ε none)
    (hε : ∀ i, ε i ^ p ^ u = 0) (f : Mixed σ K) :
    (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) ^ p ^ u =
      algebraMap B A ((mixedEval φ v t f) ^ p ^ u) := by
  let T := iterateFrobenius A p u
  rw [map_pow (algebraMap B A)]
  change T (mixedEval _ _ _ _) = T (algebraMap B A (mixedEval φ v t f))
  rw [mixedEval_map, mixedEval_map φ (algebraMap B A), mixedEval_map]
  congr 2
  · funext i
    change (algebraMap B A (v i) + ε (some i)) ^ p ^ u = (algebraMap B A (v i)) ^ p ^ u
    rw [add_pow_expChar_pow, hε, add_zero]
  · apply Units.ext
    change (τ : A) ^ p ^ u = (algebraMap B A (t : B)) ^ p ^ u
    rw [hτ, add_pow_expChar_pow, hε, add_zero]

/-- The ambient top coefficient after jet evaluation is the Frobenius power of the
point evaluation of `Λ_q f`. The ordinary chart coordinates may vanish, and the base
parameter may have negative exponents. The nilpotents and the functional can belong
to any truncated algebra satisfying the monomial basis identities. -/
theorem ambient_top_jet [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar K p] [PerfectRing K p] [ExpChar B p] [ExpChar A p]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ) (ε : Option σ → A)
    (hτ : (τ : A) = algebraMap B A (t : B) + ε none) (hε : ∀ i, ε i ^ p ^ u = 0)
    (top : A →ₗ[B] B) (hbasis : ∀ b : Option σ → ℕ, (∀ i, b i ≤ p ^ u - 1) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => p ^ u - 1) then 1 else 0) (f : Mixed σ K) :
    ∃ g : Mixed σ K, mixedToLaurent g = ambientCartier p u (mixedToLaurent f) ∧
      top (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) =
        (mixedEval φ v t g) ^ p ^ u := by
  classical
  let q := p ^ u
  have hq : 0 < q := expChar_pow_pos K p u
  let jet := mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ
  let point := mixedEval φ v t
  change ∃ g : Mixed σ K, _ ∧ top (jet f) = (point g) ^ q
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [ambientCartier_zero], by simp [zero_pow hq.ne']⟩
  | add f h hf hh =>
    obtain ⟨g, hg, ht⟩ := hf
    obtain ⟨k, hk, hu⟩ := hh
    exact ⟨g + k, by rw [map_add, map_add, ambientCartier_add, hg, hk],
      by rw [map_add, map_add, ht, hu, map_add, add_pow_expChar_pow (p := p)]⟩
  | single e c =>
    let d : (σ → ℕ) × ℤ := (fun i => e.1 i / q, e.2 / q)
    let r : Option σ → ℕ := fun i => i.elim (e.2 % q).toNat (fun k => e.1 k % q)
    let m : (σ → ℕ) × ℤ := (fun i => r (some i), r none)
    let D : Mixed σ K := AddMonoidAlgebra.single d ((iterateFrobeniusEquiv K p u).symm c)
    let M : Mixed σ K := AddMonoidAlgebra.single m 1
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hrt : (r none : ℤ) = e.2 % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
    have hr (i : Option σ) : r i < q := by
      cases i with
      | none =>
        exact_mod_cast hrt.trans_lt (Int.emod_lt_of_pos _ hq')
      | some k => exact Nat.mod_lt _ hq
    have hfact : D ^ q * M = AddMonoidAlgebra.single e c := by
      rw [show D = AddMonoidAlgebra.single d _ by rfl, AddMonoidAlgebra.single_pow,
        show M = AddMonoidAlgebra.single m _ by rfl, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      · apply Prod.ext
        · funext i
          change q • (e.1 i / q) + e.1 i % q = e.1 i
          rw [nsmul_eq_mul, add_comm]
          exact Nat.mod_add_div (e.1 i) q
        · change q • (e.2 / (q : ℤ)) + (r none : ℤ) = e.2
          rw [nsmul_eq_mul, hrt, Int.mul_ediv_add_emod]
      · exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
    have hindex : mixedIndex m = fun i => (r i : ℤ) := by funext i; cases i <;> rfl
    have hM : ambientCartier p u (mixedToLaurent M) =
        if r = (fun _ => q - 1) then 1 else 0 := by
      change ambientCartier p u (mixedToLaurent (AddMonoidAlgebra.single m 1)) = _
      rw [mixedToLaurent_single, hindex]
      rw [ambientCartier_reduced_single p u r hr]
      dsimp only [q]
      split_ifs <;> rfl
    have htop : top (jet M) = if r = (fun _ => q - 1) then 1 else 0 := by
      have heval : jet M =
          ∏ i : Option σ, (algebraMap B A (i.elim (t : B) v) + ε i) ^ r i := by
        rw [Fintype.prod_option, show jet M = _ from mixedEval_single _ _ _ m (1 : K)]
        simp only [map_one, one_mul]
        change (↑(τ ^ (r none : ℤ)) : A) * _ = (algebraMap B A (t : B) + ε none) ^ r none * _
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hτ]
        rfl
      rw [heval, jet_top_translate _ top _ ε hbasis r (fun i => Nat.le_sub_one_of_lt (hr i))]
    rw [← hfact, map_mul, map_pow, ambientCartier_pow_mul, hM, map_mul, map_pow,
      mixedEval_jet_pow p u φ v t τ ε hτ hε D, ← Algebra.smul_def, map_smul, htop, smul_eq_mul]
    by_cases h : r = (fun _ => q - 1)
    · exact ⟨D, by simp [h], by simp [h, point, q]⟩
    · exact ⟨0, by simp [h], by simp [h, zero_pow hq.ne']⟩

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsEval
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox
open scoped BigOperators Classical

variable {σ E A : Type*} [CommSemiring E]

/-- Restriction is a left inverse to the embedding of the mixed chart. -/
theorem restrictChart_embed (f : Mixed σ E) : restrictChart (mixedToLaurent f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  exact Finsupp.comapDomain_mapDomain mixedIndex mixedIndex_injective f.coeff

/-- Reembedding a chart-supported coefficient array recovers all of it. -/
theorem embed_restrictChart (f : Laurent σ E) (hf : chartSupported f) :
    mixedToLaurent (restrictChart f) = f := by
  apply AddMonoidAlgebra.mapDomain_comapDomain (hf := mixedIndex_injective)
  intro d hd
  refine ⟨(fun i => (d (some i)).toNat, d none), ?_⟩
  funext i
  cases i with
  | none => rfl
  | some i => exact Int.toNat_of_nonneg (hf d hd i)

/-- A single monomial with nonnegative polynomial coordinates belongs to the chart. -/
theorem chartSupported_single (d : Exponent σ) (a : E) (hd : ∀ i, 0 ≤ d (some i)) :
    chartSupported (AddMonoidAlgebra.single d a) := by
  intro e he
  have : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  rwa [this]

/-- The embedded chart has no negative exponents in its polynomial coordinates. -/
theorem chartSupported_embed (f : Mixed σ E) : chartSupported (mixedToLaurent f) := by
  intro d hd
  change d ∈ (f.coeff.mapDomain mixedIndex).support at hd
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
  exact fun i => Int.natCast_nonneg (e.1 i)

variable [Fintype σ]

/-- Evaluation of an embedded chart polynomial is its ordinary mixed evaluation. -/
theorem evaluate_embed {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f : Mixed σ F) :
    evaluate φ x t (mixedToLaurent f) = mixedEval φ x t f := by
  change mixedEval φ x t (restrictChart (mixedToLaurent f)) = _
  rw [restrictChart_embed]

/-- The monomial value of the basis test, allowing a negative time exponent. -/
theorem evaluate_test {k F β : Type*} [Field k] [Field F] [Algebra k F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) (B : Module.Basis β k F)
    {H : ℕ} (i : Index β σ H) :
    evaluate φ x t (test B i) = φ (B i.1) *
      ((↑(t ^ i.2.val none) : A) * ∏ s, x s ^ (i.2.val (some s)).toNat) := by
  let d : (σ → ℕ) × ℤ := (fun s => (i.2.val (some s)).toNat, i.2.val none)
  have hd : mixedIndex d = i.2.val := by
    funext j
    cases j with
    | none => rfl
    | some s => exact Int.toNat_of_nonneg (i.2.property.2 s).1
  change evaluate φ x t (AddMonoidAlgebra.single i.2.val (B i.1)) = _
  rw [← hd, ← mixedToLaurent_single, evaluate_embed, mixedEval_single]
  rfl

/-- The extended evaluation is multiplicative on the actual chart. -/
theorem evaluate_mul {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f g : Laurent σ F) (hf : chartSupported f) (hg : chartSupported g) :
    evaluate φ x t (f * g) = evaluate φ x t f * evaluate φ x t g := by
  conv_lhs => rw [← embed_restrictChart f hf, ← embed_restrictChart g hg, ← map_mul]
  rw [evaluate_embed, map_mul]
  rfl

omit [Fintype σ] in
/-- The output of the box test extraction has nonnegative polynomial coordinates. -/
theorem chartSupported_extracted_test {ι F : Type*} [Fintype ι] [CommSemiring F]
    (L q : ℕ) (hq : 2 ≤ q) (g : ι → MvPolynomial (Option σ) F) (root : F →+* F)
    (b : F) (e : Exponent σ) (he : InBox (radius L (∑ i, (g i).totalDegree)) e) :
    chartSupported (extract q (by omega) root (AddMonoidAlgebra.single e b * equationProduct q g)) := by
  intro d hd i
  have hrow : d ∈ (rowPolynomial q (by omega) g root 1 b e 0).coeff.support := by
    change d ∈ ((1 : Laurent σ F) * extract q (by omega) root
      (AddMonoidAlgebra.single e b * equationProduct q g)).coeff.support
    simpa only [one_mul] using hd
  exact ((row_supported hq g root 1 b e 0 he rfl (fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩)
    hrow).2 i).1

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueLaurent
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

variable (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- Cartier extracts the inverse Frobenius of the residue. -/
theorem res_cartier (η : LaurentSeries K) :
    res (cartier p u η) = (iterateFrobeniusEquiv K p u).symm (res η) := by
  simp [res, cartier_coeff]

/-- Multiplication by a q-th power before Cartier becomes ordinary multiplication after it. -/
theorem cartier_pow_mul (D η : LaurentSeries K) :
    cartier p u (D ^ p ^ u * η) = D * cartier p u η := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  let j : ℤ := q * k + q - 1
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (expChar_pow_pos K p u).ne'
  let e := iterateFrobeniusEquiv K p u
  apply e.injective
  change e (e.symm ((D ^ p ^ u * η).coeff j)) = e ((D * cartier p u η).coeff k)
  rw [e.apply_symm_apply, coeff_mul, coeff_mul, map_sum]
  symm
  have indexEq {a b : ℤ} (hab : a + b = k) :
      j - q * a = q * b + q - 1 := by dsimp [j]; rw [← hab]; ring
  have leftDiv {a : ℤ} (h : (D ^ p ^ u).coeff a ≠ 0) : q ∣ a :=
    by_contra fun hn => h (coeff_pow_frobenius_of_not_dvd p u D a hn)
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (q * ab.1, j - q * ab.1))
    (fun ab : ℤ × ℤ => (ab.1 / q, k - ab.1 / q))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, hk⟩ := hab
    rw [coeff_pow_frobenius_mul, indexEq hk]
    exact ⟨pow_ne_zero _ ha, fun hz => hb (by rw [cartier_coeff, hz, map_zero]), by
      dsimp [j]; rw [← hk]; ring⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, h⟩ := hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ha)
    have hkb : q * (k - a / q) + q - 1 = b := by
      dsimp [j] at h
      rw [mul_sub, hqa]
      omega
    refine ⟨?_, ?_, by omega⟩
    · rw [← hqa, coeff_pow_frobenius_mul] at ha
      exact fun hz => ha (by rw [hz, zero_pow (expChar_pow_pos K p u).ne'])
    · rw [cartier_coeff, hkb]
      simpa only [map_zero] using e.symm.injective.ne hb
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    simp only [Int.mul_ediv_cancel_left _ hq, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, _, h⟩ := Finset.mem_antidiagonal.mp hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ((mem_support _ _).mp ha))
    simp only [hqa, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    rw [map_mul, coeff_pow_frobenius_mul, indexEq hk, cartier_coeff]
    change D.coeff a ^ p ^ u * e (e.symm _) = _
    rw [e.apply_symm_apply]

omit [PerfectRing K p] in
/-- If A is regular, its nonconstant part vanishes to positive order. Raising it to
q cancels every pole of the test of order at most q, even when the monomials
which sum to A individually have poles. -/
theorem res_pow_mul_of_regular (A η : LaurentSeries K) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    res (A ^ p ^ u * η) = A.coeff 0 ^ p ^ u * res η := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  let z := A.coeff 0
  let d := A - C z
  have hq := expChar_pow_pos K p u
  have cancel : res (d ^ p ^ u * η) = 0 := by
    by_cases hd : d = 0
    · simp [hd, res, zero_pow hq.ne']
    by_cases he : η = 0
    · simp [he, res]
    have hpos : 1 ≤ d.order := by
      apply (le_order_iff_forall hd).mpr
      intro j hj
      change (A - C z).coeff j = 0
      rw [coeff_sub, C_apply]
      rcases eq_or_lt_of_le (show j ≤ 0 by omega) with rfl | hj'
      · simp [z]
      · rw [coeff_eq_zero_of_lt_order (hj'.trans_le hA), coeff_single_of_ne hj'.ne, sub_zero]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul (pow_ne_zero _ hd) he, order_pow, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hpos
      (show 0 ≤ ((p ^ u : ℕ) : ℤ) from Int.natCast_nonneg _)
    linarith
  have hr := sub_pow_expChar_pow (p := p) A (C z) u
  change (d ^ p ^ u * η).coeff (-1) = 0 at cancel
  rw [show d ^ p ^ u = A ^ p ^ u - C (z ^ p ^ u) by simpa [d] using hr,
    sub_mul, coeff_sub, C_apply, coeff_single_mul] at cancel
  simpa only [res, sub_zero, z] using sub_eq_zero.mp cancel

/-- Absolute trace is invariant under the inverse coefficient Frobenius. -/
theorem tracedRes_cartier [Algebra (ZMod p) K] (η : LaurentSeries K) :
    tracedRes p (cartier p u η) = tracedRes p η := by
  rw [tracedRes, res_cartier, tracedRes]
  let e := (iterateFrobeniusEquiv K p u).symm
  have he : ∀ x : ZMod p, e (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x :=
    DFunLike.congr_fun (RingHom.ext_zmod (e.toRingHom.comp (algebraMap _ _)) (algebraMap _ _))
  exact Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv he) (res η)

/-- In the prime field the complete regular sum acts on every traced residue test
by its special value. This is the scalar equality behind (10.1). -/
theorem tracedRes_mul_cartier_of_regular [Algebra (ZMod p) K] (A η : LaurentSeries K)
    (z : ZMod p) (hz : A.coeff 0 = algebraMap (ZMod p) K z) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    tracedRes p (A * cartier p u η) = z * tracedRes p η := by
  rw [← cartier_pow_mul, tracedRes_cartier, tracedRes, res_pow_mul_of_regular p u A η hA hη, hz]
  have hpow : (algebraMap (ZMod p) K z) ^ p ^ u = algebraMap (ZMod p) K z :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((iterateFrobenius K p u).comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) z
  rw [hpow, ← Algebra.smul_def, map_smul, smul_eq_mul, tracedRes]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueLaurentJet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The last Frobenius coordinate is exactly the Cartier operator on differentials. -/
theorem section_last (D : LaurentSeries K) :
    sectionSeries p u (p ^ u - 1) D = cartier p u D := by
  ext k
  rw [sectionSeries_coeff, cartier_coeff, Nat.cast_sub (expChar_pow_pos K p u), Nat.cast_one]
  congr 2
  ring

variable {R : Type*} [CommRing R]

/-- On a monomial times a q-th power, the jet substitutes v for s and leaves the
q-th power in the coefficient ring. -/
theorem jetHom_term (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetHom p u f v hv (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) :=
  jetAdd_term_any p u f v hv r U

/-- Evaluating the representative at a nilpotent element gives the Taylor homomorphism. -/
theorem eval_jetPolynomial [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).eval₂ f δ = taylorJet p u f δ hδ D := by
  change (jetPolynomial p u D).eval₂ f δ =
    ∑ r ∈ Finset.range (p ^ u), (f (parameter K) + δ) ^ r * f (sectionSeries p u r D ^ p ^ u)
  simp only [jetPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, mul_comm]

/-- The coefficient of the last surviving Taylor term, u^(q−1), is the q-th power
of the Laurent coefficient series of the Cartier differential. -/
theorem jetPolynomial_top_coeff (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff (p ^ u - 1) = cartier p u D ^ p ^ u := by
  classical
  have hq := expChar_pow_pos K p u
  rw [jetPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem (p ^ u - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, section_last]
    simp
  · intro i hi hne
    have hlt : i < p ^ u - 1 := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hlt]
    simp

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueLaurentDerivative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The derivative with respect to the Laurent parameter has coefficient
(k+1) a_{k+1} at k, also for negative k. -/
theorem laurentDerivative_coeff (D : LaurentSeries K) (k : ℤ) :
    (LaurentSeries.derivative K D).coeff k = ((k + 1 : ℤ) : K) * D.coeff (k + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem parameterTerm_coeff (r : ℕ) (V : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * V).coeff k = V.coeff (k - r) := by
  rw [parameter, single_pow, coeff_single_mul]
  simp

omit [PerfectRing K p] in
/-- The derivative differentiates the power of s and kills every q-th power. -/
theorem laurentDerivative_term (hu : 0 < u) (r : ℕ) (U : LaurentSeries K) :
    LaurentSeries.derivative K (parameter K ^ r * U ^ p ^ u) =
      r • (parameter K ^ (r - 1) * U ^ p ^ u) := by
  ext k
  rw [laurentDerivative_coeff, parameterTerm_coeff, coeff_smul, nsmul_eq_mul, parameterTerm_coeff]
  by_cases h : ((p ^ u : ℕ) : ℤ) ∣ k + 1 - r
  · obtain ⟨j, hj⟩ := h
    have hz : ((k + 1 : ℤ) : K) = (r : K) := by
      have hcast := congrArg (fun x : ℤ => (x : K)) hj
      push_cast at hcast ⊢
      rw [CharP.cast_eq_zero K p, zero_pow hu.ne', zero_mul] at hcast
      exact sub_eq_zero.mp hcast
    rw [hz]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k + 1 - r = k - (r - 1) by ring]
  · rw [coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k - (r - 1) = k + 1 - r by ring,
        coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]

variable {R : Type*} [CommRing R] [ExpChar R p]

/-- Differentiating the polynomial representative before substitution agrees with
substituting in the Laurent derivative, for any nilpotent perturbation of order q. -/
theorem eval_jetPolynomial_derivative (hu : 0 < u) (f : LaurentSeries K →+* R)
    (δ : R) (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).derivative.eval₂ f δ =
      taylorJet p u f δ hδ (LaurentSeries.derivative K D) := by
  rw [jetPolynomial, Polynomial.derivative_sum, Polynomial.eval₂_finsetSum]
  conv_rhs => rw [← sum_sections p u D]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_add_C_pow, laurentDerivative_term p u hu,
    map_nsmul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [Polynomial.eval₂_C]
  change f (_ ^ p ^ u) * (f r * (δ + f (parameter K)) ^ (r - 1)) =
    r • jetHom p u f (f (parameter K) + δ) _ (parameter K ^ (r - 1) * _ ^ p ^ u)
  rw [jetHom_term, nsmul_eq_mul, map_natCast, add_comm]
  ring

/-- The value of a Taylor jet at zero is the given Laurent series. -/
theorem taylorJet_zero (f : LaurentSeries K →+* R) (D : LaurentSeries K) :
    taylorJet p u f 0 (zero_pow (expChar_pow_pos K p u).ne') D = f D := by
  change ∑ r ∈ Finset.range _, (f (parameter K) + 0) ^ r * f (sectionSeries p u r D ^ p ^ u) = _
  simpa only [map_sum, map_mul, map_pow, add_zero] using congrArg f (sum_sections p u D)

/-- The coefficient of degree one in the jet gives the Laurent derivative. -/
theorem jetPolynomial_coeff_one (hu : 0 < u) (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff 1 = LaurentSeries.derivative K D := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  have h := eval_jetPolynomial_derivative p u hu (RingHom.id (LaurentSeries K)) 0
    (zero_pow (expChar_pow_pos K p u).ne') D
  rw [taylorJet_zero] at h
  simpa [← Polynomial.eval₂_at_apply, Polynomial.coeff_derivative] using h

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePins
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]
variable (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
variable (η₀ : LaurentSeries κ)

/-- Definition of the pin functional in the branch coordinate. -/
theorem testFunctional_apply (f : Laurent σ E) :
    testFunctional p φ x t η₀ f = tracedRes p (evaluate φ x t f * η₀) := rfl

variable [CharP κ p] [PerfectRing κ p]

omit [Algebra (ZMod p) E] [Algebra (ZMod p) κ] in
private theorem compatibility_of_supported (u : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (root : E →+* E) (h : CartierCompatibility p φ x t η₀ u g root)
    (f : Laurent σ E) (hf : chartSupported f) :
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (evaluate φ x t f * η₀) := by
  have h' := h (restrictChart f)
  rwa [embed_restrictChart f hf] at h'

/-- The rows of (10.3) act on the traced residue pin as multiplication by the residue of
the complete regular polynomial, proving the eigenvector calculation of (10.1). -/
theorem eigenvector (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : Laurent σ E) (z : ZMod p)
    (hμ : ∀ μ ∈ A.coeff.support, μ none = 0 ∧ ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (hregular : 0 ≤ (evaluate φ x t A).order)
    (hvalue : (evaluate φ x t A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.coeff.support, weights B H (p ^ u) (by omega) g root μ (A.coeff μ)) *ᵥ Ω =
      z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let ℓ := testFunctional p φ x t η₀
  funext i
  let η := evaluate φ x t (test B i) * η₀
  have hi : chartSupported (test B i) :=
    chartSupported_single i.2.val (B i.1) fun j => (i.2.property.2 j).1
  have row (μ : Exponent σ) (hmem : μ ∈ A.coeff.support) :
      (weights B H (p ^ u) (by omega) g root μ (A.coeff μ) *ᵥ pin B H ℓ) i =
        traceResidueHom p (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) := by
    obtain ⟨ht, hpos⟩ := hμ μ hmem
    rw [weights_mul_pin B L (p ^ u) hq g root (A.coeff μ) μ ht hpos ℓ]
    change tracedRes p (evaluate φ x t (AddMonoidAlgebra.single μ (A.coeff μ) *
      extract (p ^ u) (by omega) root (test B i * equationProduct (p ^ u) g)) * η₀) = _
    have hTest : chartSupported (extract (p ^ u) (by omega) root
        (test B i * equationProduct (p ^ u) g)) :=
      chartSupported_extracted_test L _ hq g root (B i.1) i.2.val i.2.property
    rw [evaluate_mul φ x t _ _ (chartSupported_single μ (A.coeff μ) (fun j => (hpos j).1))
      hTest, mul_assoc,
      compatibility_of_supported p φ x t η₀ u g root hCartier (test B i) hi]
    rfl
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  calc
    _ = ∑ μ ∈ A.coeff.support, traceResidueHom p
        (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) :=
      Finset.sum_congr rfl row
    _ = tracedRes p (evaluate φ x t A * cartier p u η) := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum]
      exact congrArg (fun f => traceResidueHom p (evaluate φ x t f * cartier p u η))
        (AddMonoidAlgebra.sum_coeff_single A)
    _ = _ := tracedRes_mul_cartier_of_regular p u _ η z hvalue hregular (hpole i)

/-- A trace-one polynomial test, of any initial degree, implies that a coordinate of
the fixed finite pin vector is nonzero. Only this proof chooses a larger Frobenius power. -/
theorem nonzero_of_trace_one (B : Basis β (ZMod p) E) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : ℕ → (E →+* E))
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g (root u))
    (f : Mixed σ E) (hf : tracedRes p (mixedEval φ x t f * η₀) = 1) :
    ∃ i, pin B (radius L (∑ j, (g j).totalDegree)) (testFunctional p φ x t η₀) i ≠ 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨u, hu, hbox⟩ := exists_large_extraction hp L g (mixedToLaurent f) (chartSupported_embed f)
  let f' := extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) (root u)
    (mixedToLaurent f * equationProduct (p ^ u) g)
  apply exists_nonzero_pin B _ _ f' (hbox (root u))
  rw [testFunctional_apply, show evaluate φ x t f' * η₀ = cartier p u (mixedEval φ x t f * η₀)
    from hCartier u hu f, tracedRes_cartier, hf]
  exact one_ne_zero

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueOutputSpecialization
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries MvPolynomial
open scoped PowerSeries

variable {κ k σ ι : Type*} [Field κ] [CommRing k]

/-- A regular Laurent series is the image of the power series formed from its
nonnegative coefficients. -/
theorem of_nonnegative_coeffs {D : LaurentSeries κ} (h : 0 ≤ D.order) :
    ofPowerSeries ℤ κ (PowerSeries.mk fun i => D.coeff i) = D := by
  ext i
  change ((PowerSeries.mk fun n : ℕ => D.coeff n : PowerSeries κ) : LaurentSeries κ).coeff i = _
  rw [PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [ite_eq_left hi, coeff_eq_zero_of_lt_order (hi.trans_le h)]
  · rw [ite_eq_right hi, PowerSeries.coeff_mk]
    congr 1
    omega

/-- Laurent series coming from power series have nonnegative order, including zero. -/
theorem ofPowerSeries_nonnegative (f : PowerSeries κ) : 0 ≤ (ofPowerSeries ℤ κ f).order := by
  by_cases hf : ofPowerSeries ℤ κ f = 0
  · simp [hf]
  · apply (le_order_iff_forall hf).mpr
    intro i hi
    exact (PowerSeries.coeff_coe f i).trans (ite_eq_left hi)

/-- Simultaneous specialization for any formal polynomial in the regular table
outputs, including every pin-indexed contraction in Section 11. -/
theorem output_specializes (ψ : k →+* κ) (Y : ι → LaurentSeries κ) (c : ι → k)
    (hy : ∀ i, 0 ≤ (Y i).order) (hc : ∀ i, (Y i).coeff 0 = ψ (c i))
    (P : MvPolynomial ι k) :
    let A := eval₂Hom (HahnSeries.C.comp ψ) Y P
    0 ≤ A.order ∧ A.coeff 0 = ψ (eval c P) := by
  let v (i : ι) : PowerSeries κ := PowerSeries.mk fun n => (Y i).coeff n
  let F := eval₂Hom (PowerSeries.C.comp ψ) v P
  have hF : ofPowerSeries ℤ κ F = eval₂Hom (HahnSeries.C.comp ψ) Y P := by
    dsimp only [F]
    rw [map_eval₂Hom]
    congr 2
    · exact RingHom.ext fun a => ofPowerSeries_C (Γ := ℤ) (ψ a)
    · exact funext fun i => of_nonnegative_coeffs (hy i)
  rw [← hF]
  refine ⟨ofPowerSeries_nonnegative F, ?_⟩
  rw [show ((ofPowerSeries ℤ κ) F).coeff 0 = PowerSeries.constantCoeff F from
    (ofPowerSeries_apply_coeff F 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply F)]
  dsimp only [F]
  rw [map_eval₂Hom]
  have hmap : (PowerSeries.constantCoeff : PowerSeries κ →+* κ).comp (PowerSeries.C.comp ψ) = ψ := by
    ext a
    simp
  have hval : (fun i => PowerSeries.constantCoeff (v i)) = ψ ∘ c := by
    funext i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact hc i
  rw [hmap, hval]
  exact (map_eval₂Hom (RingHom.id k) c ψ P).symm

/-- Specialization after formal substitution over an extension of the prime field.
This form takes the parameter polynomial whose degree enters the pin bound. -/
theorem substituted_output_specializes {E : Type*} [CommRing E] (p : ℕ)
    (ψ : ZMod p →+* κ) (φ : E →+* LaurentSeries κ) (base : ZMod p →+* E)
    (x : σ → LaurentSeries κ) (Y : ι → MvPolynomial σ E) (c : ι → ZMod p)
    (hy : ∀ i, 0 ≤ (eval₂Hom φ x (Y i)).order)
    (hc : ∀ i, (eval₂Hom φ x (Y i)).coeff 0 = ψ (c i)) (P : MvPolynomial ι (ZMod p)) :
    let A := eval₂Hom (MvPolynomial.C.comp base) Y P
    0 ≤ (eval₂Hom φ x A).order ∧ (eval₂Hom φ x A).coeff 0 = ψ (eval c P) := by
  have hb : (eval₂Hom φ x).comp (MvPolynomial.C.comp base) = HahnSeries.C.comp ψ :=
    RingHom.ext_zmod _ _
  have h := map_eval₂Hom (MvPolynomial.C.comp base) Y (eval₂Hom φ x) P
  rw [hb] at h
  dsimp only
  rw [h]
  exact output_specializes ψ _ c hy hc P

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsPolynomial
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]

/-- Evaluating an ordinary polynomial in the chart agrees with formal polynomial evaluation. -/
theorem polynomialChart_eval {A : Type*} [CommRing A] (φ : E →+* A) (x : σ → A)
    (t : Aˣ) : (mixedEval φ x t).comp polynomialChart = MvPolynomial.eval₂Hom φ x := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex (.single 0 c)) = φ c
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp
  · intro i
    rw [MvPolynomial.eval₂Hom_X']
    change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialIndex
      (.single (Finsupp.single i 1) 1)) = x i
    rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
    simp only [polynomialIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
      zpow_zero, Units.val_one]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- The eigenvector identity for every degree-bounded ordinary polynomial regular at the
branch with value in the prime field. The matrix indices on the left are its own monomials. -/
theorem polynomial_eigenvector (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : MvPolynomial σ E) (hL : A.totalDegree ≤ L) (z : ZMod p)
    (hregular : 0 ≤ (MvPolynomial.eval₂ φ x A).order)
    (hvalue : (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.support,
      weights B H (p ^ u) (by omega) g root (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω =
        z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let F := mixedToLaurent (polynomialChart A)
  let I := mixedIndex.comp (polynomialIndex (σ := σ))
  have hcoeff : F.coeff = (AddMonoidAlgebra.coeff A).mapDomain I := by
    change ((AddMonoidAlgebra.coeff A).mapDomain polynomialIndex).mapDomain mixedIndex = _
    exact Finsupp.mapDomain_comp.symm
  have hb (d : Exponent σ) (hd : d ∈ F.coeff.support) :
      d none = 0 ∧ ∀ i, 0 ≤ d (some i) ∧ d (some i) ≤ L := by
    rw [hcoeff] at hd
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
    refine ⟨rfl, fun i => ⟨Int.natCast_nonneg _, ?_⟩⟩
    change (μ i : ℤ) ≤ (L : ℤ)
    exact_mod_cast (MvPolynomial.le_degreeOf_of_mem_support i hμ).trans
      ((A.degreeOf_le_totalDegree i).trans hL)
  have heval : evaluate φ x t F = MvPolynomial.eval₂ φ x A := by
    rw [show F = mixedToLaurent (polynomialChart A) from rfl, evaluate_embed]
    exact RingHom.congr_fun (polynomialChart_eval φ x t) A
  have he := eigenvector p φ x t η₀ B L u hq g root hCartier F z hb
    (heval ▸ hregular) (heval ▸ hvalue) hpole
  let W := weights B H (p ^ u) (by omega) g root
  have hs : F.coeff.sum (fun d c => W d c) = (AddMonoidAlgebra.coeff A).sum (fun μ a => W (I μ) a) := by
    rw [hcoeff]
    exact Finsupp.sum_mapDomain_index_addMonoidHom (fun d => (W d).toAddMonoidHom)
  change F.coeff.sum (fun d c => W d c) *ᵥ _ = _ at he
  rw [hs] at he
  exact he

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries

variable {κ : Type*} [Field κ]

private theorem order_inv {x : LaurentSeries κ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one] at h
  omega

private theorem order_zpow {x : LaurentSeries κ} (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).order = n * x.order := by
  cases n with
  | ofNat n => simp [order_pow]
  | negSucc n => rw [zpow_negSucc, order_inv (pow_ne_zero _ hx), order_pow, Int.negSucc_eq]; simp; ring

private theorem leading_pow (x : LaurentSeries κ) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, leadingCoeff_mul, ih, pow_succ]

private theorem zpow_mem {S : Subring (LaurentSeries κ)} {t : LaurentSeries κ}
    (ht : t ∈ S) (hti : t⁻¹ ∈ S) (n : ℤ) : t ^ n ∈ S := by
  cases n with
  | ofNat n => exact S.pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hti _

/-- Every nonzero denominator times a Laurent-polynomial multiplier can be
made congruent to one in the residue field. -/
theorem exists_normalized_denominator [Fintype κ] (S : Subring (LaurentSeries κ))
    {t b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (hb : b ∈ S) (hb0 : b ≠ 0) : ∃ c ∈ S, 0 < (1 - b * c).orderTop := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at hv
  let j := t.order.toNat - 1
  let k := Fintype.card κ - 2
  have hj : (j + 1 : ℕ) = t.order.toNat := by dsimp [j]; omega
  have hk : k + 1 = Fintype.card κ - 1 := by
    dsimp [k]; have := Fintype.one_lt_card (α := κ); omega
  let v := b ^ j * t ^ (-b.order)
  let u := b * v
  have hm : v ∈ S := S.mul_mem (S.pow_mem hb _) (zpow_mem ht hti _)
  have hu : u ∈ S := S.mul_mem hb hm
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0)
  have hu0 : u ≠ 0 := mul_ne_zero hb0 hv0
  have horder : u.order = 0 := by
    change (b * (b ^ j * t ^ (-b.order))).order = 0
    rw [order_mul hb0 hv0, order_mul (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0), order_pow,
      order_zpow ht0, nsmul_eq_mul]
    have hcast : (j : ℤ) + 1 = t.order := by omega
    rw [← hcast]; ring
  refine ⟨v * u ^ k, S.mul_mem hm (S.pow_mem hu _), ?_⟩
  have he : b * (v * u ^ k) = u ^ (k + 1) := by rw [← mul_assoc, pow_succ']
  rw [he, ← neg_sub, orderTop_neg, orderTop_self_sub_one_pos_iff,
    ← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hu0), order_pow, horder, nsmul_zero,
    leading_pow, hk]
  exact ⟨rfl, FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_eq_zero.not.mpr hu0)⟩

/-- Approximate a quotient by an element of the Laurent-polynomial ring at
an arbitrary prescribed order, allowing the difference to be exactly zero. -/
theorem approximate_quotient [Fintype κ] (S : Subring (LaurentSeries κ))
    {t a b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (ha : a ∈ S) (hb : b ∈ S) (N : ℤ) : ∃ f ∈ S, (N : WithTop ℤ) ≤ (a / b - f).orderTop := by
  by_cases hx : a / b = 0
  · exact ⟨0, S.zero_mem, by simp [hx]⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨c, hc, hres⟩ := exists_normalized_denominator S ht hti hv hb hb0
  let d := 1 - b * c
  let n := (N - (a / b).order).toNat + 1
  let G := ∑ i ∈ Finset.range n, d ^ i
  have hd : d ∈ S := S.sub_mem S.one_mem (S.mul_mem hb hc)
  have hg : G ∈ S := S.sum_mem fun i _ => S.pow_mem hd i
  refine ⟨a * c * G, S.mul_mem (S.mul_mem ha hc) hg, ?_⟩
  have hg' : G * (b * c) = 1 - d ^ n := by simpa [G, d] using geom_sum_mul_neg d n
  have he : a / b - a * c * G = a / b * d ^ n := by
    field_simp [hb0]; linear_combination -a * hg'
  rw [he]
  by_cases hd0 : d = 0
  · simp [hd0, n]
  · have hdpos : 0 < d.order := by
      change 0 < d.orderTop at hres
      rwa [← order_eq_orderTop_of_ne_zero hd0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hres
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hx (pow_ne_zero _ hd0)), WithTop.coe_le_coe,
      order_mul hx (pow_ne_zero _ hd0), order_pow, nsmul_eq_mul]
    have hn : N - (a / b).order ≤ (n : ℤ) := by dsimp [n]; omega
    exact (by nlinarith [(show 0 ≤ (n : ℤ) by positivity),
      mul_nonneg (show 0 ≤ (n : ℤ) by positivity) (show 0 ≤ d.order - 1 by omega)])

/-- Rational functions in the coordinates can be replaced by explicit polynomials
in `x`, `t` and `t⁻¹` without changing their residue against a given differential. -/
theorem exists_residue_polynomial [Fintype κ] {E ι : Type*} [Field E] [Algebra E (LaurentSeries κ)]
    (x : ι → LaurentSeries κ) {t z : LaurentSeries κ} (ht : 0 < t.order)
    (hz : z ∈ IntermediateField.adjoin E (Set.range (branchCoordinates x t))) (η : LaurentSeries κ) :
    ∃ f : MvPolynomial (ι ⊕ Bool) E,
      res (MvPolynomial.aeval (branchCoordinates x t) f * η) = res (z * η) := by
  let y := branchCoordinates x t
  let A := Algebra.adjoin E (Set.range y)
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have h1 : t ∈ A := Algebra.subset_adjoin ⟨Sum.inr true, rfl⟩
  have h2 : t⁻¹ ∈ A := Algebra.subset_adjoin ⟨Sum.inr false, rfl⟩
  obtain ⟨v, hmem, hv⟩ := approximate_quotient A.toSubring h1 h2 ht ha hb (-η.order)
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ι ⊕ Bool) E, MvPolynomial.aeval y f = v := by
    have hv' : v ∈ (MvPolynomial.aeval (R := E) y).range := by
      rw [MvPolynomial.aeval_range]; exact hmem
    exact hv'
  refine ⟨f, ?_⟩
  change res (MvPolynomial.aeval y f * η) = _
  rw [hf]
  by_cases he : η = 0
  · simp [he]
  by_cases h : a / b - v = 0
  · rw [sub_eq_zero.mp h]
  have hval : -η.order ≤ (a / b - v).order := by
    rwa [← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe] at hv
  have hdiff : res ((a / b - v) * η) = 0 :=
    coeff_eq_zero_of_lt_order (by rw [order_mul h he]; omega)
  symm
  simpa only [res, sub_mul, coeff_sub, sub_eq_zero] using hdiff

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueCartierIteration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped LaurentSeries BigOperators

variable {σ ι E K : Type*} [Field E] [Field K]

/-- Two successive extractions on a branch have the product Frobenius power. -/
theorem branchCartier_comp (p u v : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p u (cartier p v D) = cartier p (u + v) D := by
  ext i
  simp only [cartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  simp only [pow_add, Nat.cast_mul]
  ring

/-- At the zeroth Frobenius iterate the Laurent polynomial coefficient operator is the identity. -/
theorem ambientCartier_iter_zero (p : ℕ) [ExpChar E p] [PerfectRing E p] (f : Laurent σ E) :
    ambientCartier p 0 f = f := by
  ext e
  rw [ambientCartier_coeff]
  apply (iterateFrobeniusEquiv E p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  congr 1
  funext i
  simp [sourceIndex]

/-- At the zeroth Frobenius iterate the Laurent series coefficient operator is the identity. -/
theorem branchCartier_iter_zero (p : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p 0 D = D := by
  ext i
  rw [cartier_coeff]
  apply (iterateFrobeniusEquiv K p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  simp

private theorem equationProduct_eq_pow [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) :
    equationProduct q g = (toLaurent (∏ i, g i)) ^ (q - 1) := by
  rw [equationProduct, Finset.prod_pow, map_pow]

/-- The two weights before two ambient extractions give precisely the equation product
for their combined exponent. -/
theorem ambientCartier_equations_comp [Fintype ι] (p u v : ℕ)
    [ExpChar E p] [PerfectRing E p] (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E) :
    ambientCartier p u (ambientCartier p v (f * equationProduct (p ^ v) g) *
      equationProduct (p ^ u) g) =
    ambientCartier p (u + v) (f * equationProduct (p ^ (u + v)) g) := by
  simp only [equationProduct_eq_pow]
  let G := toLaurent (∏ i, g i)
  let a := p ^ u - 1
  let b := p ^ v - 1
  change ambientCartier p u (ambientCartier p v (f * G^b) * G^a) =
    ambientCartier p (u + v) (f * G ^ (p ^ (u + v) - 1))
  have hexp : a * p ^ v + b = p ^ (u + v) - 1 := by
    have hu := expChar_pow_pos E p u
    have hv := expChar_pow_pos E p v
    have ha : a + 1 = p ^ u := Nat.sub_add_cancel hu
    have hb : b + 1 = p ^ v := Nat.sub_add_cancel hv
    rw [pow_add, ← ha, add_mul, one_mul]
    omega
  rw [mul_comm _ (G ^ a), ← ambientCartier_pow_mul, ambientCartier_comp, ← pow_mul, ← hexp,
    pow_add]
  ring_nf

/-- The characteristic-power case of (10.2) implies all positive iterates, for the same
branch differential, chart equations and coefficient embedding. -/
theorem branch_formula_iterate [Fintype σ] [Fintype ι] (p : ℕ)
    [ExpChar E p] [PerfectRing E p] [ExpChar K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) (f : Mixed σ E) : ∃ z : Mixed σ E,
      mixedToLaurent z = ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  induction u with
  | zero => exact ⟨f, by simp [equationProduct_eq_pow, ambientCartier_iter_zero],
      by rw [branchCartier_iter_zero]⟩
  | succ u ih =>
    obtain ⟨z, hpoly, hbranch⟩ := ih
    obtain ⟨w, hpol', hbranch'⟩ := step z
    refine ⟨w, ?_, ?_⟩
    · rw [hpol', hpoly, ambientCartier_equations_comp, Nat.add_comm 1 u]
    · rw [Nat.add_comm u 1, ← branchCartier_comp, hbranch, hbranch']

/-- The iterated formula supplies the change-of-coordinates input to the actual matrix pins. -/
theorem pin_compatibility_iterate [Fintype σ] [Fintype ι] (p : ℕ) [Fact p.Prime]
    [CharP E p] [PerfectRing E p] [CharP K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) : ResiduePins.CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom := by
  intro f
  obtain ⟨z, hpoly, hbranch⟩ := branch_formula_iterate p g φ x t η₀ step u f
  change ResiduePins.evaluate φ x t (ambientCartier p u
    (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ = _
  rw [← hpoly, ResiduePins.evaluate_embed, hbranch]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsFinite
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

/-- The exact number of rows (and of columns) in (10.1). -/
theorem pin_dimension {σ β E k : Type*} [Fintype σ] [Fintype β] [Field E] [Field k]
    [Algebra k E] (B : Basis β k E) (H : ℕ) :
    Fintype.card (Index β σ H) =
      Module.finrank k E * (H + 1) ^ Fintype.card σ * (2 * H + 1) := by
  change Fintype.card (β × {e : Exponent σ // InBox H e}) = _
  rw [Fintype.card_prod, box_card, Module.finrank_eq_card_basis B]
  ac_rfl

/-- The first positive power of the ground-field cardinality above a pole budget.
The integer exponent is expressed as a power of the characteristic to use Cartier. -/
theorem exists_pin_power (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Fintype E]
    [CharP E p] [PerfectRing E p] (D : ℕ) :
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧
      (iterateFrobeniusEquiv E p u).symm.toRingHom = RingHom.id E := by
  obtain ⟨e, _, he⟩ := FiniteField.card E p
  let m := Nat.log (Fintype.card E) D + 1
  have hpow : p ^ ((e : ℕ) * m) = Fintype.card E ^ m := by rw [he, pow_mul]
  refine ⟨(e : ℕ) * m, Nat.mul_pos e.pos (Nat.succ_pos _), ?_, ?_, ?_⟩
  · rw [hpow]
    exact Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  · rw [hpow, show m = Nat.log (Fintype.card E) D + 1 from rfl, pow_succ']
    apply Nat.mul_le_mul_left
    rcases D with _ | n
    · simp
    · exact (Nat.pow_log_le_self _ n.succ_ne_zero).trans (le_max_left ..)
  · ext a
    apply (iterateFrobeniusEquiv E p ((e : ℕ) * m)).injective
    change (iterateFrobeniusEquiv E p ((e : ℕ) * m))
      ((iterateFrobeniusEquiv E p ((e : ℕ) * m)).symm a) = a ^ p ^ ((e : ℕ) * m)
    rw [RingEquiv.apply_symm_apply, hpow, FiniteField.pow_card_pow]

/-- The finite residue-pin construction of Lemma 10.1 from the coordinate Cartier formula,
one trace-one test, and a common bound on the test poles. The fixed pin and power serve every
regular polynomial of the prescribed degree, and the matrices use the identity coefficient map. -/
theorem residue_pins_of_branch {σ ι β E κ : Type*} [Fintype σ] [Fintype ι] [Fintype β]
    [Field E] [Fintype E] [Field κ]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [CharP E p] [PerfectRing E p]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L D : ℕ)
    (g : ι → MvPolynomial (Option σ) E)
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom)
    (htrace : ∃ f : Mixed σ E, tracedRes p (mixedEval φ x t f * η₀) = 1)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -(D : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ (A : MvPolynomial σ E), A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ x A).order →
        (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  obtain ⟨u, hu, hD, hbound, hroot⟩ := exists_pin_power p E D
  obtain ⟨f, hf⟩ := htrace
  have hpin := nonzero_of_trace_one p φ x t η₀ B L g _ hCartier f hf
  have hfix (a : E) : a ^ (p^u) = a := by
    have h := (iterateFrobeniusEquiv E p u).apply_symm_apply a
    have hs : (iterateFrobeniusEquiv E p u).symm a = a := RingHom.congr_fun hroot a
    rw [hs] at h
    exact h
  refine ⟨u, hu, hD, hbound, hfix, hpin, ?_⟩
  intro A hL z hr hz
  apply polynomial_eigenvector p φ x t η₀ B L u _ g (RingHom.id E) _ A hL z hr hz
  · exact fun i => le_trans (by exact_mod_cast (neg_le_neg (by exact_mod_cast hD.le : (D : ℤ) ≤ p ^ u))) (hpole i)
  · exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hu.ne' p)
  · exact hroot ▸ hCartier u hu

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetRing
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable (ι B : Type*) [CommRing B] (d : ℕ)

variable {ι B}

/-- The defining nilpotence relation. -/
theorem coord_pow (i : ι) : (coord d i : Carrier ι B d) ^ (d+1) = 0 := by
  rw [coord, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

variable [Fintype ι]

/-- Coefficient on polynomial representatives. -/
theorem top_mk (f : MvPolynomial ι B) :
    top d (mk d f) = f.coeff (Finsupp.equivFunOnFinite.symm fun _ : ι => d) := rfl

private theorem prod_coord_eq_monomial (b : ι → ℕ) :
    (∏ i, coord d i ^ b i : Carrier ι B d) =
      mk d (monomial (Finsupp.equivFunOnFinite.symm b) 1) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

/-- The value of the top coefficient functional on every coordinate monomial. -/
theorem top_monomial (b : ι → ℕ) :
    top d (∏ i, coord d i ^ b i : Carrier ι B d) = if b = (fun _ => d) then 1 else 0 := by
  rw [prod_coord_eq_monomial, top_mk, coeff_monomial]
  simp

/-- Every polynomial with only terms of degree greater than the top degree is zero in the jet ring. -/
theorem high_degree_vanish {f : MvPolynomial ι B}
    (hf : f ∈ idealOfVars ι B ^ (Fintype.card ι * d + 1)) : mk d f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal]
  intro m hm
  by_contra! h
  have hl := (mem_pow_idealOfVars_iff _ f).mp hf m hm
  rw [Finsupp.degree_eq_sum] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact (Nat.not_succ_le_self _) (hl.trans (by simpa using hu))

private theorem socle_rep_mem :
    (∏ i : ι, (X i : MvPolynomial ι B) ^ d) ∈ idealOfVars ι B ^ (Fintype.card ι * d) := by
  rw [prod_X_pow]
  by_cases h : (1 : B) = 0
  · simp [h]
  rw [monomial_mem_pow_idealOfVars_iff _ _ h, Finsupp.degree_eq_sum]
  simp

/-- Only the constant term of a polynomial survives multiplication by the socle. -/
theorem mul_socle (f : MvPolynomial ι B) :
    mk d f * socle (ι := ι) (B := B) d = algebraMap B _ (constantCoeff f) * socle d := by
  have h : f - C (constantCoeff f) ∈ idealOfVars ι B ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro m hm
    have hz : m = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    simp [hz, constantCoeff_eq]
  have ht := Ideal.mul_mem_mul h (socle_rep_mem (ι := ι) (B := B) d)
  rw [← pow_add, Nat.add_comm 1] at ht
  have hv := high_degree_vanish d ht
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hv
  change mk d f * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d) =
    mk d (C (constantCoeff f)) * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d)
  simpa only [map_prod, map_pow] using hv

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetChange
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Polynomial

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem top_monomial_change (T : K[X]) (hT : T.coeff 0 = 0) (j : ℕ) :
    (T ^ j * T.derivative).coeff (p - 1) =
      if j = p - 1 then (T.coeff 1) ^ p else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rcases lt_trichotomy j (p - 1) with hj | rfl | hj
  · rw [ite_eq_right hj.ne]
    have hn : ((j+1 : ℕ) : K) ≠ 0 := by
      intro hj0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega : j+1 < p)
        ((CharP.cast_eq_zero_iff K p _).mp hj0)
    have h := coeff_derivative (T ^ (j+1)) (p-1)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hd, CharP.cast_eq_zero K p, mul_zero, derivative_pow, Nat.add_sub_cancel,
      mul_assoc, coeff_C_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_left rfl, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hB : (X * B).coeff 1 = B.coeff 0 := by simp
    rw [hB, coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_derivative, hB]
    simp [← pow_succ, hd]
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_right hj.ne', mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right hj.not_ge]

/-- Substituting a local parameter in a differential preserves its top jet coefficient
up to the Frobenius of the Jacobian, even for a nonlinear substitution. -/
theorem top_jet_change (P T : K[X]) (hT : T.coeff 0 = 0) :
    ((P.comp T) * T.derivative).coeff (p - 1) = P.coeff (p-1) * (T.coeff 1)^p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [add_mul, hP, hQ]
  | monomial j a =>
    rw [monomial_comp, mul_assoc, coeff_C_mul, top_monomial_change p T hT, coeff_monomial]
    by_cases h : j = p - 1 <;> simp [h]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueBranchJet
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.BranchJet

open Polynomial
open scoped LaurentSeries

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

omit [CharP K p] [PerfectRing K p] in
/-- Multiples of the truncating monomial have zero top coefficient. -/
theorem top_mk (f : (LaurentSeries K)[X]) :
    top p (AdjoinRoot.mk (modulus p) f) = f.coeff (p-1) := by
  change (f %ₘ (X ^ p)).coeff (p-1) = _
  rw [modByMonic_eq_sub_mul_div, coeff_sub, coeff_X_pow_mul', ite_eq_right, sub_zero]
  have := (Fact.out : p.Prime).pos
  omega

/-- The jet equals the class of its Taylor polynomial representative. -/
theorem jet_eq_mk (D : LaurentSeries K) :
    jet p D = AdjoinRoot.mk (modulus p) (jetPolynomial p 1 D) := by
  rw [jet, ← eval_jetPolynomial, ← AdjoinRoot.aeval_eq, aeval_def]
  rfl

/-- Taking the top coefficient of a branch Taylor jet is Frobenius of Cartier. -/
theorem top_jet (D : LaurentSeries K) : top p (jet p D) = cartier p 1 D ^ p := by
  rw [jet_eq_mk, top_mk]
  simpa using jetPolynomial_top_coeff p 1 D

/-- Taylor substitution fixes Frobenius powers of Laurent functions. -/
theorem jet_pow (D : LaurentSeries K) :
    jet p (D ^ p) = algebraMap (LaurentSeries K) (Ring K p) (D ^ p) := by
  unfold jet taylorJet
  simpa using jetHom_term p 1 (AdjoinRoot.of (modulus (K := K) p))
    ((AdjoinRoot.of (modulus p)) (parameter K) + increment p)
    (by rw [pow_one, add_pow_char, increment_pow, add_zero, map_pow]) 0 D

/-- Taylor substitution fixes every element from a perfect coefficient field. -/
theorem jet_comp_of_perfect {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries K) :
    (jet p).comp φ = (algebraMap _ (Ring K p)).comp φ := by
  ext c
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb]
  simp only [RingHom.comp_apply, map_pow]
  exact (map_pow (jet p) (φ b) p).symm.trans ((jet_pow p (φ b)).trans (map_pow _ _ _))

/-- The Frobenius power of the Jacobian can leave the branch jet before taking
the top coefficient. This is the scalar manipulation in the chart formula. -/
theorem jacobian_weight (J A t' : LaurentSeries K) (hJ : J ≠ 0) :
    (t'^p)⁻¹ * top p (jet p (J^(p-1)) * jet p A * jet p t') =
      ((J / t') * cartier p 1 (A * (t'/J)))^p := by
  have hpow : J ^ p = J ^ (p-1) * J := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have h : J ^ (p-1) * A * t' = J ^ p * (A * (t'/J)) := by
    rw [hpow]
    field_simp
  rw [← map_mul, ← map_mul, h, map_mul, jet_pow, ← Algebra.smul_def, map_smul,
    smul_eq_mul, top_jet, mul_pow, div_pow, div_eq_mul_inv]
  ring

/-- The increment of any Laurent function is killed by the same Frobenius power. -/
theorem jet_sub_pow (D : LaurentSeries K) :
    (jet p D - algebraMap _ (Ring K p) D)^p = 0 := by
  rw [sub_pow_char, ← map_pow, ← map_pow, jet_pow, sub_self]

/-- A change of parameter on the differential jet scales the top coefficient by
the Frobenius of the new parameter's derivative. -/
theorem top_increment_derivative (t : LaurentSeries K) (r : ℕ) :
    top p ((jet p t - algebraMap _ (Ring K p) t)^r *
      jet p (LaurentSeries.derivative K t)) =
    if r = p - 1 then (LaurentSeries.derivative K t)^p else 0 := by
  let T := jetPolynomial p 1 t - C t
  have hzero : T.coeff 0 = 0 := by
    have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries K)) 0
      (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) t
    rw [taylorJet_zero] at h
    change (jetPolynomial p 1 t - C t).coeff 0 = 0
    rw [coeff_sub, coeff_C_zero, sub_eq_zero, coeff_zero_eq_eval_zero]
    exact h
  have hone : T.coeff 1 = LaurentSeries.derivative K t := by
    change (jetPolynomial p 1 t - C t).coeff 1 = _
    rw [coeff_sub, coeff_C, ite_eq_right (by decide), sub_zero, jetPolynomial_coeff_one p 1 (by decide)]
  have hj : jet p t - algebraMap _ (Ring K p) t = AdjoinRoot.mk (modulus p) T := by
    dsimp only [T]
    rw [jet_eq_mk, map_sub, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hder : jet p (LaurentSeries.derivative K t) = AdjoinRoot.mk (modulus p) T.derivative := by
    rw [jet, ← eval_jetPolynomial_derivative p 1 (by decide), ← AdjoinRoot.aeval_eq, aeval_def]
    simp [T, AdjoinRoot.algebraMap_eq, increment]
  rw [hj, hder, ← map_pow, ← map_mul, top_mk]
  have h := top_jet_change p ((X : (LaurentSeries K)[X]) ^ r) T hzero
  simpa [hone, coeff_X_pow, ite_mul, eq_comm] using h

end Residue.BranchJet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueCoordinateJets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.CoordinateJets

open BranchJet JetRing
open scoped BigOperators

noncomputable section

variable {κ σ : Type*} [Field κ] [Fintype σ] (p : ℕ) [Fact p.Prime]
  [CharP κ p] [PerfectRing κ p]

/-- The chart top functional is one on the top monomial and zero on the other
reduced monomials, including when the time function is ramified. -/
theorem chartTop_monomial (x : σ → LaurentSeries κ) (t : LaurentSeries κ)
    (ht : LaurentSeries.derivative κ t ≠ 0) (b : Option σ → ℕ) (hb : ∀ i, b i ≤ p-1) :
    chartTop p t (∏ i, delta p x t i ^ b i) = if b = (fun _ => p-1) then 1 else 0 := by
  classical
  let z (i : σ) := jet p (x i) - algebraMap _ (BranchJet.Ring κ p) (x i)
  have htX := jet_top_translate (p-1) (JetRing.top (ι := σ) (B := BranchJet.Ring κ p) (p-1))
    z (coord (p-1)) (fun b _ => top_monomial (p-1) b) (fun i => b (some i)) (fun i => hb _)
  rw [Fintype.prod_option]
  change ((LaurentSeries.derivative κ t)^p)⁻¹ *
    BranchJet.top p (JetRing.top (p-1)
      ((algebraMap (BranchJet.Ring κ p) _ (jet p t - algebraMap _ _ t)) ^ b none *
        ∏ i, (algebraMap (BranchJet.Ring κ p) _ (z i) + coord (p-1) i)^b (some i)) *
        jet p (LaurentSeries.derivative κ t)) = _
  rw [← map_pow (algebraMap (BranchJet.Ring κ p) (Combined σ κ p)), ← Algebra.smul_def,
    map_smul, smul_eq_mul, htX]
  split_ifs with hx ha
  · rw [mul_one, top_increment_derivative, ite_eq_left (congrFun ha none), inv_mul_cancel₀
      (pow_ne_zero _ ht)]
  · have hn : b none ≠ p - 1 := by
      intro hn
      exact ha (funext fun i => by cases i with
        | none => exact hn
        | some j => exact congrFun hx j)
    rw [mul_one, top_increment_derivative, ite_eq_right hn, mul_zero]
  · rename_i ha
    exact False.elim (hx (by rw [ha]))
  · simp

omit [Fintype σ] in
/-- Every translated increment is nilpotent of the truncation order. -/
theorem delta_pow [ExpChar (Combined σ κ p) p] (x : σ → LaurentSeries κ) (t : LaurentSeries κ)
    (i : Option σ) : delta p x t i ^ p = 0 := by
  cases i with
  | none => rw [delta, ← map_pow, jet_sub_pow, map_zero]
  | some i =>
    rw [delta, add_pow_expChar, ← map_pow, jet_sub_pow, map_zero, zero_add]
    have := coord_pow (B := BranchJet.Ring κ p) (p-1) i
    rwa [Nat.sub_add_cancel (Fact.out : p.Prime).pos] at this

end
end Residue.CoordinateJets

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetRingLinear
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable {ι B : Type*} [CommRing B] [Fintype ι]

/-- Evaluating the linear part in the jet ring uses the linear coefficients as its row. -/
theorem mk_linearPart (d : ℕ) (f : MvPolynomial ι B) :
    mk d (linearPart f) = ∑ i, algebraMap B (Carrier ι B d) (f.coeff (Finsupp.single i 1)) *
      coord d i := by
  simp only [linearPart, map_sum, map_mul]
  rfl

private theorem linearPart_coeff (f : MvPolynomial ι B) (j : ι) :
    (linearPart f).coeff (Finsupp.single j 1) = f.coeff (Finsupp.single j 1) := by
  rw [linearPart, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    intro hs
    have hh := DFunLike.congr_fun hs i
    simp [hij.symm] at hh
  · simp

private theorem linearPart_constant (f : MvPolynomial ι B) : constantCoeff (linearPart f) = 0 := by
  simp [linearPart, map_sum]

omit [Fintype ι] in
private theorem mem_variableIdeal_of_constant_zero (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f ∈ idealOfVars ι B := by
  rw [← pow_one (idealOfVars ι B), mem_pow_idealOfVars_iff']
  intro m hm
  have hz := (Finsupp.degree_eq_zero_iff m).mp (show Finsupp.degree m = 0 by omega)
  simpa only [hz, ← constantCoeff_eq] using hf

private theorem quadratic_error (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f - linearPart f ∈ idealOfVars ι B ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  rcases eq_or_ne (Finsupp.degree m) 0 with h0 | hne
  · have hz := (Finsupp.degree_eq_zero_iff m).mp h0
    simp only [hz, ← constantCoeff_eq, map_sub, hf, linearPart_constant, sub_zero]
  · have hone : m.sum (fun _ n => n) = 1 := show Finsupp.degree m = 1 by omega
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    rw [coeff_sub, linearPart_coeff, sub_self]

private theorem pow_error {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a-b ∈ I ^ 2) (d : ℕ) :
    a ^ d - b ^ d ∈ I ^ (d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ a, pow_succ b, show a ^ d * a - b ^ d * b =
      (a ^ d - b ^ d) * a + b ^ d * (a - b) by ring]
    apply Ideal.add_mem
    · simpa only [pow_succ] using Ideal.mul_mem_mul ih ha
    · simpa only [← pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow hb d) hab

omit [Fintype ι] in
private theorem product_error {R : Type*} [CommRing R] {I : Ideal R} (d : ℕ)
    (a b : ι → R) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i-b i ∈ I ^ 2) (s : Finset ι) :
    (∏ i ∈ s, a i ^ d) - (∏ i ∈ s, b i ^ d) ∈ I ^ (s.card * d + 1) := by
  have prod_mem (g : ι → R) (hg : ∀ i, g i ∈ I) (t : Finset ι) :
      (∏ i ∈ t, g i ^ d) ∈ I ^ (t.card * d) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
        Nat.add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ j ∈ s, a j ^ d
    set B := ∏ j ∈ s, b j ^ d
    rw [show a i ^ d * A - b i ^ d * B = (a i ^ d - b i ^ d) * A + b i ^ d * (A-B) by ring]
    apply Ideal.add_mem
    · have h := Ideal.mul_mem_mul (pow_error (ha i) (hb i) (hab i) d) (prod_mem a ha s)
      rwa [← pow_add, show (d + 1) + s.card * d = (s.card + 1) * d + 1 by ring] at h
    · have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb i) d) ih
      rwa [← pow_add, show d + (s.card * d + 1) = (s.card + 1) * d + 1 by ring] at h

/-- The product of the full equations to power d agrees in the truncated box with
the product of their degree-one parts. -/
theorem prod_pow_eq_linear (d : ℕ) (g : ι → MvPolynomial ι B)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    ∏ i, mk d (g i) ^ d = ∏ i, mk d (linearPart (g i)) ^ d := by
  have h := product_error d g (fun i => linearPart (g i))
    (fun i => mem_variableIdeal_of_constant_zero (g i) (hg i))
    (fun i => mem_variableIdeal_of_constant_zero _ (linearPart_constant (g i)))
    (fun i => quadratic_error (g i) (hg i)) Finset.univ
  rw [Finset.card_univ] at h
  have hz := high_degree_vanish d h
  rw [map_sub, sub_eq_zero, map_prod, map_prod] at hz
  simpa only [map_pow] using hz

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueSocle
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Matrix
open scoped Matrix

variable {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem linearRows_mul (A B : Matrix ι ι F) (x : ι → R) :
    linearRows (A * B) x = linearRows A (linearRows B x) := by
  funext i
  simp only [linearRows, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem nilpotent_shear (d : ℕ) (x y c : R) (hy : y ^ (d + 1) = 0) :
    (x + c * y) ^ d * y ^ d = x ^ d * y ^ d := by
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (x + c * y) x d
  rw [add_sub_cancel_left] at hb
  rw [← sub_eq_zero, ← sub_mul, hb, show c * y * b * y ^ d = c * b * y ^ (d+1) by ring,
    hy, mul_zero]

/-- The top monomial of the `q`-truncated coordinate ring transforms by `det(A)^(q-1)`.
The target may be any commutative algebra with the specified nilpotent coordinates. -/
theorem socle_determinant (p u : ℕ) [ExpChar R p] (A : Matrix ι ι F)
    (x : ι → R) (hx : ∀ i, x i ^ p ^ u = 0) :
    (∏ i, (∑ j, algebraMap F R (A i j) * x j) ^ (p ^ u - 1)) =
      algebraMap F R (A.det ^ (p ^ u - 1)) * ∏ i, x i ^ (p ^ u - 1) := by
  let d := p ^ u - 1
  have hq : d + 1 = p ^ u := Nat.sub_add_cancel (expChar_pow_pos R p u)
  let P := fun B : Matrix ι ι F ↦ ∀ (y : ι → R), (∀ i, y i ^ p ^ u = 0) →
    (∏ i, (linearRows B y i) ^ d) = algebraMap F R (B.det ^ d) * ∏ i, y i ^ d
  refine Matrix.diagonal_transvection_induction P A ?_ ?_ ?_ x hx
  · intro D _ y _
    have hd (i : ι) : linearRows (diagonal D) y i = algebraMap F R (D i) * y i := by
      simp [linearRows, diagonal_apply, apply_ite, ite_mul]
    simp only [hd, mul_pow, Finset.prod_mul_distrib, Matrix.det_diagonal, map_pow, map_prod,
      Finset.prod_pow]
  · intro t y hy
    have hrow (i : ι) : linearRows t.toMatrix y i =
        if i = t.i then y i + algebraMap F R t.c * y t.j else y i := by
      by_cases hi : i = t.i
      · subst i
        simp [linearRows, TransvectionStruct.toMatrix, transvection, single_apply, one_apply,
          add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single t.j]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · simp [linearRows, TransvectionStruct.toMatrix, transvection, one_apply, hi, Ne.symm hi,
          apply_ite, ite_mul]
    rw [t.det, one_pow, map_one, one_mul]
    let S : Finset ι := Finset.univ.erase t.i
    have hj : t.j ∈ S := Finset.mem_erase.mpr ⟨t.hij.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun i ↦ y i ^ d) (Finset.mem_univ t.i), hrow t.i, ite_eq_left rfl]
    have rest : (∏ i ∈ S, (linearRows t.toMatrix y i) ^ d) = ∏ i ∈ S, y i ^ d := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hrow, ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [rest, ← Finset.mul_prod_erase S (fun i ↦ y i ^ d) hj, ← mul_assoc, ← mul_assoc,
      nilpotent_shear d _ _ _ (hq ▸ hy t.j)]
  · intro A B hA hB y hy
    have hb (i : ι) : linearRows B y i ^ p ^ u = 0 := by
      change iterateFrobenius R p u (∑ j, algebraMap F R (B i j) * y j) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      change (algebraMap F R (B i j) * y j) ^ p ^ u = 0
      rw [mul_pow, hy j, mul_zero]
    dsimp only [P] at *
    rw [linearRows_mul, hA _ hb, hB _ hy, Matrix.det_mul, mul_pow, map_mul, mul_assoc]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueJetJacobian
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial Matrix
open scoped Classical

variable {ι E B F : Type*} [CommRing E] [CommRing B]

/-- The coefficient algebra embeds in every truncated box, including the empty box. -/
theorem algebraMap_injective (d : ℕ) : Function.Injective (algebraMap B (Carrier ι B d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  change mk d (C b : MvPolynomial ι B) = 0 at hb
  by_contra h
  obtain ⟨i, hi⟩ := (mem_truncIdeal d (C b : MvPolynomial ι B)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hb) 0 (mem_support_iff.mpr (by simpa using h))
  simp at hi

/-- Evaluating at zero increments recovers the original evaluation. -/
theorem shiftChart_constant (φ : E →+* B) (a : Option ι → B) (f : MvPolynomial (Option ι) E) :
    constantCoeff (shiftChart φ a f) = eval₂Hom φ a f := by
  have h : (constantCoeff : MvPolynomial ι B →+* B).comp (shiftChart φ a) = eval₂Hom φ a := by
    apply ringHom_ext
    · intro c
      simp [shiftChart]
    · rintro (_ | i) <;> simp [shiftChart, shiftedValue]
  exact DFunLike.congr_fun h f

private theorem shiftChart_pderiv (φ : E →+* B) (a : Option ι → B) (i : ι)
    (f : MvPolynomial (Option ι) E) :
    pderiv i (shiftChart φ a f) = shiftChart φ a (pderiv (some i) f) := by
  have hx (j : Option ι) :
      pderiv i (shiftChart φ a (X j)) = shiftChart φ a (pderiv (some i) (X j)) := by
    rcases j with _ | j
    · simp [shiftChart, shiftedValue]
    · by_cases h : j = i
      · subst j
        simp [shiftChart, shiftedValue]
      · simp [shiftChart, shiftedValue, h]
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftChart]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, pderiv_mul, hf, hx, map_add]

/-- The coefficient of an individual parameter increment is the evaluated partial derivative. -/
theorem shiftChart_linear_coeff (φ : E →+* B) (a : Option ι → B)
    (f : MvPolynomial (Option ι) E) (i : ι) :
    (shiftChart φ a f).coeff (Finsupp.single i 1) = eval₂Hom φ a (pderiv (some i) f) := by
  rw [← shiftChart_constant, ← shiftChart_pderiv, constantCoeff_eq, coeff_pderiv]
  simp

variable [Fintype ι] [DecidableEq ι] [Field F]

/-- The top-power product of the chart equations in the parameter jet is their
Jacobian determinant to that power times the socle monomial. The coefficient
map ψ may itself be a Taylor homomorphism into a ring with nilpotents. -/
theorem shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0) :
    ∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^ (p ^ u - 1) =
      algebraMap B _ (ψ ((chartJacobian φ a g).det ^ (p ^ u - 1))) *
        socle (ι := ι) (B := B) (p ^ u - 1) := by
  let d := p ^ u - 1
  let G (i : ι) := shiftChart (ψ.comp φ) (ψ ∘ a) (g i)
  have hG (i : ι) : constantCoeff (G i) = 0 := by
    dsimp only [G]
    rw [shiftChart_constant]
    exact (map_eval₂Hom φ a ψ (g i)).symm.trans ((congrArg ψ (hg i)).trans ψ.map_zero)
  have hcoeff (i j : ι) : (G i).coeff (Finsupp.single j 1) = ψ (chartJacobian φ a g i j) := by
    dsimp only [G]
    rw [shiftChart_linear_coeff]
    exact (map_eval₂Hom φ a ψ (pderiv (some j) (g i))).symm
  let Q := Carrier ι B d
  let ρ : F →+* Q := (algebraMap B Q).comp ψ
  let : Algebra F Q := ρ.toAlgebra
  have : ExpChar Q p := expChar_of_injective_ringHom (algebraMap_injective d) p
  have hx (i : ι) : (coord d i : Q) ^ p ^ u = 0 := by
    simpa only [d, Nat.sub_add_cancel (expChar_pow_pos B p u)] using coord_pow (B := B) d i
  change ∏ i, mk d (G i) ^ d = _
  rw [prod_pow_eq_linear d G hG]
  simp only [mk_linearPart, hcoeff]
  exact socle_determinant p u (chartJacobian φ a g) (fun i => (coord d i : Q)) hx

/-- A further test polynomial contributes its constant term to the Jacobian coefficient. -/
theorem top_shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0)
    (f : MvPolynomial ι B) :
    top (p ^ u - 1) ((∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^
      (p ^ u - 1)) * mk (p ^ u - 1) f) =
      ψ ((chartJacobian φ a g).det ^ (p ^ u - 1)) * constantCoeff f := by
  rw [shiftChart_product p u φ ψ a g hg, mul_assoc, mul_comm (socle _), mul_socle,
    ← Algebra.smul_def, map_smul, ← Algebra.smul_def, map_smul]
  simp [socle, top_monomial]

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueChartMap
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox MvPolynomial
open scoped Classical

variable {σ E B : Type*} [CommRing E] [CommRing B]

/-- Embedding again in the full Laurent algebra agrees with the direct polynomial embedding. -/
theorem mixedToLaurent_polynomialMixed (g : MvPolynomial (Option σ) E) :
    mixedToLaurent (polynomialMixed g) = toLaurent g := by
  have h : mixedIndex.comp (polynomialMixedIndex (σ := σ)) = polynomialExponents (Option σ) := by
    ext m i
    cases i <;> rfl
  change (AddMonoidAlgebra.mapDomainRingHom E mixedIndex).comp
    (AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex) g = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, h]
  rfl

variable [Fintype σ]

/-- Evaluation of embedded chart equations at their parameter and unit time values. -/
theorem mixedEval_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    mixedEval φ x t (polynomialMixed g) = eval₂Hom φ (fun i => i.elim (t : B) x) g := by
  have h : (mixedEval φ x t).comp polynomialMixed = eval₂Hom φ (fun i => i.elim (t : B) x) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [polynomialMixedIndex]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      cases j with
      | none => simp [polynomialMixedIndex]
      | some j =>
        simp only [polynomialMixedIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
          Finsupp.single_apply, eval₂Hom_X', Option.elim_some]
        simp [apply_ite]
  exact DFunLike.congr_fun h g

/-- Its image in the truncated ring is the mixed evaluation at the nilpotent coordinates. -/
theorem mk_shiftMixed (d : ℕ) (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    JetRing.mk d (shiftMixed φ x t f) =
      mixedEval ((algebraMap B (JetRing.Carrier σ B d)).comp φ)
        (fun i => algebraMap B _ (x i) + JetRing.coord d i)
        (Units.map (algebraMap B _).toMonoidHom t) f := by
  rw [shiftMixed, mixedEval_map]
  congr 2

/-- The constant term of a shifted Laurent test is its branch evaluation. -/
theorem shiftMixed_constant (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    constantCoeff (shiftMixed φ x t f) = mixedEval φ x t f := by
  rw [shiftMixed, mixedEval_map]
  congr 2
  · ext c
    simp
  · funext i
    simp
  · apply Units.ext
    simp

/-- On the chart equations the mixed shift is the polynomial shift used for the Jacobian. -/
theorem shiftMixed_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    shiftMixed φ x t (polynomialMixed g) = JetRing.shiftChart φ (fun i => i.elim (t : B) x) g := by
  rw [shiftMixed, mixedEval_polynomialMixed]
  unfold JetRing.shiftChart
  congr 2
  funext i
  cases i <;> rfl

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueChartFormula
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet CoordinateJets JetRing ResidueBox
open scoped BranchJet Classical

variable {E κ σ : Type*} [Field E] [Field κ] [Fintype σ] [DecidableEq σ]
  (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p] [CharP κ p] [PerfectRing κ p]

/-- Lemma 10.2 for one Frobenius extraction in the full chart. -/
theorem branch_formula_prime (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  let F := LaurentSeries κ
  let B := BranchJet.Ring κ p
  let Q := Combined σ κ p
  let d := p-1
  let a (i : Option σ) : F := i.elim (t : F) x
  let J : F := (chartJacobian φ a g).det
  let dt : F := LaurentSeries.derivative κ (t : LaurentSeries κ)
  let ρ := algebraMap B Q
  let ψ : F →+* B := jet p
  let τ := Units.map ψ.toMonoidHom t
  let ε := delta p x (t : F)
  let H := (∏ i, polynomialMixed (g i) ^ d) * f
  have : ExpChar Q p := expChar_of_injective_ringHom (JetRing.algebraMap_injective d) p
  have htime : (↑(Units.map ρ.toMonoidHom τ) : Q) = algebraMap F Q (t : F) + ε none := by
    change ρ (ψ (t : F)) = algebraMap F Q (t : F) + ρ (ψ (t : F) - algebraMap F B (t : F))
    rw [map_sub, IsScalarTower.algebraMap_eq F B Q]
    change _ = ρ _ + (_ - ρ _)
    abel
  obtain ⟨z, hz, htval⟩ := ambient_top_jet p 1 φ x t (Units.map ρ.toMonoidHom τ) ε htime
    (fun i => by simpa using delta_pow p x (t : F) i) (chartTop p (t : F))
    (fun b hb => by simpa using chartTop_monomial p x (t : F) ht b (by simpa using hb)) H
  refine ⟨z, ?_, ?_⟩
  · simpa only [H, equationProduct, map_mul, map_prod, map_pow, mixedToLaurent_polynomialMixed,
      pow_one, mul_comm] using hz
  have hφ : (algebraMap F Q).comp φ = ρ.comp (ψ.comp φ) := by
    rw [IsScalarTower.algebraMap_eq F B Q, jet_comp_of_perfect p φ]
    rfl
  have hx (i : σ) : algebraMap F Q (x i) + ε (some i) = ρ (ψ (x i)) + coord d i := by
    change algebraMap F Q (x i) + (ρ (ψ (x i) - algebraMap F B (x i)) + coord d i) = _
    rw [IsScalarTower.algebraMap_eq F B Q, map_sub]
    change ρ _ + (ρ _ - ρ _ + _) = _
    abel
  rw [hφ, show (fun i => algebraMap F Q (x i) + ε (some i)) =
      (fun i => ρ (ψ (x i)) + coord d i) from funext hx, ← mk_shiftMixed] at htval
  let f' := shiftMixed (ψ.comp φ) (ψ ∘ x) τ f
  have ha : (fun j : Option σ => j.elim (τ : B) (ψ ∘ x)) = ψ ∘ a := by
    funext j
    cases j <;> rfl
  have hrows : JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) =
      ψ (J ^ d) * ψ (mixedEval φ x t f) := by
    simp only [H, map_mul, map_prod, map_pow, shiftMixed_polynomialMixed, ha]
    have h := top_shiftChart_product p 1 φ ψ a g hg f'
    rw [pow_one] at h
    rw [h, shiftMixed_constant]
    exact congrArg₂ (· * ·) (map_pow ψ J d) (mixedEval_map φ ψ x t f).symm
  change (dt ^ p)⁻¹ * BranchJet.top p
    (JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) * ψ dt) =
    (mixedEval φ x t z) ^ p ^ 1 at htval
  rw [hrows, jacobian_weight p J _ dt hJ, pow_one] at htval
  have he := (frobenius F p).injective htval
  change J / dt * cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z at he
  change cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z * (dt / J)
  rw [← he]
  field_simp [show J ≠ 0 from hJ, show dt ≠ 0 from ht]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueSeparableParameter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet MvPolynomial JetRing
open scoped BranchJet Matrix

variable {κ : Type*} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]

omit [Fact p.Prime] [CharP κ p] [PerfectRing κ p] in
private theorem jet_eq_coeff {f h : Polynomial (LaurentSeries κ)} (i : ℕ) (hi : i < p)
    (he : AdjoinRoot.mk (Polynomial.X ^ p) f = AdjoinRoot.mk (Polynomial.X ^ p) h) :
    f.coeff i = h.coeff i := by
  obtain ⟨k, hk⟩ := AdjoinRoot.mk_eq_mk.mp he
  have hd := congrArg (fun a : Polynomial (LaurentSeries κ) => a.coeff i) hk
  simpa only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right hi.not_ge, sub_eq_zero]
    using hd

private theorem jet_constant (A : LaurentSeries κ) : (jetPolynomial p 1 A).coeff 0 = A := by
  have h := eval_jetPolynomial p 1 (RingHom.id (LaurentSeries κ)) 0
    (by simp [zero_pow (Fact.out : p.Prime).ne_zero]) A
  rw [taylorJet_zero] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h

include p in
/-- The ordinary product rule on Laurent series follows from the first coefficient
of their multiplicative Taylor jets, including in characteristic two. -/
theorem branch_derivative_mul (A B : LaurentSeries κ) :
    LaurentSeries.derivative κ (A*B) =
      A * LaurentSeries.derivative κ B + LaurentSeries.derivative κ A * B := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := jet_eq_coeff p 1 hp (show AdjoinRoot.mk (Polynomial.X ^ p) (jetPolynomial p 1 (A*B)) =
      AdjoinRoot.mk _ (jetPolynomial p 1 A * jetPolynomial p 1 B) by
    rw [← jet_eq_mk, map_mul, map_mul, ← jet_eq_mk, ← jet_eq_mk])
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map] at h
  simp only [Finset.sum_map, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (jetPolynomial p 1 (A*B)).coeff 1 = (jetPolynomial p 1 A).coeff 0 *
    (jetPolynomial p 1 B).coeff 1 + (jetPolynomial p 1 A).coeff 1 *
    (jetPolynomial p 1 B).coeff 0 at h
  simpa only [jet_constant, jetPolynomial_coeff_one p 1 (by decide)] using h

omit [PerfectRing κ p] in
/-- The Laurent derivative annihilates scalars from every perfect coefficient field. -/
theorem branch_derivative_scalar {E : Type*} [Field E] [ExpChar E p] [PerfectRing E p]
    (φ : E →+* LaurentSeries κ) (c : E) : LaurentSeries.derivative κ (φ c) = 0 := by
  obtain ⟨b, hb⟩ := surjective_frobenius E p c
  change b ^ p = c at hb
  rw [← hb, map_pow]
  simpa using laurentDerivative_term (K := κ) p 1 (by decide) 0 (φ b)

variable {E σ : Type*} [Field E] [CharP E p] [PerfectRing E p] [Fintype σ]

include p in
private theorem chart_chain_rule (φ : E →+* LaurentSeries κ) (a : σ → LaurentSeries κ)
    (g : MvPolynomial σ E) :
    LaurentSeries.derivative κ (eval₂Hom φ a g) =
      ∑ i, eval₂Hom φ a (pderiv i g) * LaurentSeries.derivative κ (a i) := by
  classical
  have hX (j : σ) : (∑ i, eval₂Hom φ a (pderiv i (X j)) * LaurentSeries.derivative κ (a i)) =
      LaurentSeries.derivative κ (a j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [pderiv_X_of_ne hi.symm]
    · simp
  induction g using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C, branch_derivative_scalar p, pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
  | add f g hf hg => simp only [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | mul_X f j hf =>
    simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', branch_derivative_mul p, hf,
      add_mul, Finset.sum_add_distrib]
    have hleft : (∑ i, (eval₂Hom φ a (pderiv i f) * a j) * LaurentSeries.derivative κ (a i)) =
        (∑ i, eval₂Hom φ a (pderiv i f) * LaurentSeries.derivative κ (a i)) * a j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hleft, show (∑ i, ((eval₂Hom φ a) f * (eval₂Hom φ a) ((pderiv i) (X j))) *
        LaurentSeries.derivative κ (a i)) = (eval₂Hom φ a) f *
        (∑ i, (eval₂Hom φ a) ((pderiv i) (X j)) * LaurentSeries.derivative κ (a i)) by
      simp only [mul_assoc, Finset.mul_sum], hX, add_comm]

include p in
/-- In a function field generated by the chart coordinates, a nonsingular parameter
Jacobian forces the time derivative to be nonzero in the completion. -/
theorem branch_parameter_derivative_ne_zero {K : Type*} [Field K] [Algebra E K]
    [DecidableEq σ] (ρ : K →+* LaurentSeries κ) (x : σ → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (hπ : parameter κ ∈ Set.range ρ) (g : σ → MvPolynomial (Option σ) E)
    (hg : ∀ i, eval₂Hom (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) (g i) = 0)
    (hJ : (chartJacobian (ρ.comp (algebraMap E K)) (fun j => j.elim (ρ t) (ρ ∘ x)) g).det ≠ 0) :
    LaurentSeries.derivative κ (ρ t) ≠ 0 := by
  intro hzero
  let D := LaurentSeries.derivative κ (V := κ)
  let φ := ρ.comp (algebraMap E K)
  let a (j : Option σ) := j.elim (ρ t) (ρ ∘ x)
  let M := chartJacobian φ a g
  have hM : M *ᵥ (fun i => D (ρ (x i))) = 0 := by
    funext i
    have h := chart_chain_rule p φ a (g i)
    rw [hg, map_zero, Fintype.sum_option] at h
    simpa [M, a, chartJacobian, Matrix.mulVec, dotProduct, D, hzero] using h.symm
  have hdx : ∀ i, D (ρ (x i)) = 0 := by
    have h := Matrix.mulVec_injective_of_det_ne_zero hJ (hM.trans (Matrix.mulVec_zero M).symm)
    exact fun i => congrFun h i
  have hall (w : K) : D (ρ w) = 0 := by
    have hw : w ∈ IntermediateField.adjoin E (insert t (Set.range x)) := by simp [hgen]
    induction hw using IntermediateField.adjoin_induction with
    | mem w hw => rcases hw with rfl | ⟨i, rfl⟩ <;> first | exact hzero | exact hdx _
    | algebraMap c => exact branch_derivative_scalar p φ c
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, zero_add]
    | inv w _ hw =>
      by_cases hw0 : w = 0
      · simp [hw0]
      have h := branch_derivative_mul p (ρ w) (ρ w⁻¹)
      rw [← map_mul, mul_inv_cancel₀ hw0, map_one,
        show D 1 = 0 from by simpa [D] using branch_derivative_scalar p φ 1, hw, zero_mul, add_zero]
        at h
      exact (mul_eq_zero.mp h.symm).resolve_left ((map_ne_zero ρ).mpr hw0)
    | mul v w _ _ hv hw => rw [map_mul, branch_derivative_mul p, hv, hw, zero_mul, mul_zero, add_zero]
  obtain ⟨π, hπ⟩ := hπ
  have h := hall π
  rw [hπ] at h
  simp [D, parameter, LaurentSeries.derivative_apply] at h

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueCompletion
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries
open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

variable (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p]
  [Finite (ResidueField O)] (π : O) (hπ : Irreducible π)

include p hπ

/-- The constant term of a regular function's expansion is its residue. -/
theorem coeff_zero_branchExpansion (x : O) :
    PowerSeries.coeff 0 (branchExpansion p π hπ x) = residue O x := by
  apply (ResidueField.map (algebraMap O (BranchCompletion O))).injective
  rw [← (exists_completionSeries p π hπ).choose_spec.2, ResidueField.map_residue]
  change residue _ ((completionSeries p π hπ) ((completionSeries p π hπ).symm _)) = _
  rw [RingEquiv.apply_symm_apply]

/-- The chosen uniformizer expands as the series variable. -/
theorem branchExpansion_uniformizer : branchExpansion p π hπ π = PowerSeries.X :=
  (completionSeries p π hπ).injective <|
    ((completionSeries p π hπ).apply_symm_apply _).trans (exists_completionSeries p π hπ).choose_spec.1.symm

/-- On the valuation ring the Laurent expansion agrees with its power-series expansion. -/
theorem branchLaurentExpansion_regular (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (x : O) : branchLaurentExpansion p π hπ K (algebraMap O K x) =
      algebraMap _ _ (branchExpansion p π hπ x) :=
  IsLocalization.map_eq (M := nonZeroDivisors O) (T := nonZeroDivisors (ResidueField O)⟦X⟧)
    (g := branchExpansion p π hπ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (branchExpansion_injective p π hπ)) x

/-- The original function-field uniformizer expands as the monomial `s`. -/
theorem branchLaurentExpansion_uniformizer (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    branchLaurentExpansion p π hπ K (algebraMap O K π) = HahnSeries.single (1 : ℤ) 1 := by
  rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
  exact HahnSeries.ofPowerSeries_X

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueOutputAtPlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing HahnSeries MvPolynomial

variable {K : Type*} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V]
  (p : ℕ) [Fact p.Prime] [CharP V p] [CharP (ResidueField V) p]
  [Finite (ResidueField V)] [Algebra (ZMod p) K] [Algebra (ZMod p) (ResidueField V)]
  (s : V) (hs : Irreducible s)

/-- Regularity and value of a coefficient on the branch, expressed directly in
the Laurent completion used by the pin tests. -/
theorem completed_prime_output {y : K} (z : ZMod p) (hy : y ∈ V)
    (hz : y - algebraMap (ZMod p) K z ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    0 ≤ (ρ y).order ∧ (ρ y).coeff 0 = algebraMap (ZMod p) (ResidueField V) z := by
  let φ : ZMod p →+* V := ZMod.castHom (by rfl) V
  have hK : V.subtype.comp φ = algebraMap (ZMod p) K := RingHom.ext_zmod _ _
  have hκ : (residue V).comp φ = algebraMap (ZMod p) (ResidueField V) := RingHom.ext_zmod _ _
  let b : V := ⟨y, hy⟩
  have hb : b - φ z ∈ maximalIdeal V := by
    apply V.coe_mem_nonunits_iff.mp
    change y - (V.subtype.comp φ) z ∈ V.nonunits
    rwa [hK]
  have hres := (residue_eq_zero_iff _).mpr hb
  rw [map_sub, sub_eq_zero] at hres
  have he : branchLaurentExpansion p s hs K y =
      ofPowerSeries ℤ (ResidueField V) (branchExpansion p s hs b) :=
    branchLaurentExpansion_regular p s hs K b
  dsimp only
  rw [he]
  refine ⟨ofPowerSeries_nonnegative _, ?_⟩
  have hcoeff := ofPowerSeries_apply_coeff (Γ := ℤ) (branchExpansion p s hs b) 0
  rw [coeff_zero_branchExpansion, hres] at hcoeff
  exact hcoeff.trans (RingHom.congr_fun hκ z)

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximationPlace
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries IsLocalRing
open scoped PowerSeries

private theorem res_shift_regular {κ : Type*} [Field κ] (η : LaurentSeries κ) (w : κ⟦X⟧) :
    res (single (-1 - η.order) (1 : κ) * ofPowerSeries ℤ κ w * η) =
      PowerSeries.coeff 0 w * η.leadingCoeff := by
  let v := η.order
  have he : single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w * η =
      single (-1 : ℤ) 1 * ofPowerSeries ℤ κ (w * η.powerSeriesPart) := by
    calc
      _ = single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w *
            (single v 1 * ofPowerSeries ℤ κ η.powerSeriesPart) := by
              rw [LaurentSeries.single_order_mul_powerSeriesPart]
      _ = (single (-1 - v) (1 : κ) * single v 1) *
            (ofPowerSeries ℤ κ w * ofPowerSeries ℤ κ η.powerSeriesPart) := by ring
      _ = _ := by rw [single_mul_single, sub_add_cancel, one_mul, map_mul]
  rw [he, res, coeff_single_mul, sub_self, one_mul,
    show (0 : ℤ) = ↑(0 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, leadingCoeff_eq]

variable {O K E ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K]
  [Field E] [Algebra E K]

/-- Any residue is attained against a nonzero differential by a function
in the original function field of the branch. -/
theorem exists_function_residue (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0)
    (c : ResidueField O) : ∃ z : K, res (branchLaurentExpansion p π hπ K z * η) = c := by
  obtain ⟨w, hw⟩ := residue_surjective (c / η.leadingCoeff)
  let ρ := branchLaurentExpansion p π hπ K
  have hvar : ρ (algebraMap O K π) = single 1 1 := by
    change branchLaurentExpansion p π hπ K _ = _
    rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
    exact ofPowerSeries_X
  refine ⟨algebraMap O K π ^ (-1 - η.order) * algebraMap O K w, ?_⟩
  change res (ρ (_ * _) * _) = _
  rw [map_mul, map_zpow₀, hvar, ← RatFunc.single_zpow,
    show ρ (algebraMap O K w) = ofPowerSeries ℤ _ (branchExpansion p π hπ w) from
      branchLaurentExpansion_regular p π hπ K w,
    res_shift_regular, coeff_zero_branchExpansion, hw, div_mul_cancel₀ _ (leadingCoeff_eq_zero.not.mpr hη)]

attribute [local instance] branchPrimeAlgebra

/-- Over the function field `E(t,x)`, an actual polynomial in `x,t,t⁻¹` attains
absolute trace one against any nonzero differential at the chosen finite place. -/
theorem exists_trace_one_polynomial (x : ι → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K t).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : MvPolynomial (ι ⊕ Bool) E, tracedRes p
      (MvPolynomial.eval₂ (ρ.comp (algebraMap E K)) (branchCoordinates (ρ ∘ x) (ρ t)) f * η) = 1 := by
  classical
  let κ := ResidueField O
  let := Fintype.ofFinite κ
  let ρ := branchLaurentExpansion p π hπ K
  let : Algebra E (LaurentSeries κ) := (ρ.comp (algebraMap E K)).toAlgebra
  let φ : K →ₐ[E] LaurentSeries κ := ⟨ρ, fun _ => rfl⟩
  let A := IntermediateField.adjoin E (Set.range (branchCoordinates (ρ ∘ x) (ρ t)))
  have hincl : (⊤ : IntermediateField E K) ≤ A.comap φ := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro y (hy | ⟨i, rfl⟩)
    · subst y; exact IntermediateField.subset_adjoin E _ ⟨Sum.inr true, rfl⟩
    · exact IntermediateField.subset_adjoin E _ ⟨Sum.inl i, rfl⟩
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod p) κ 1
  obtain ⟨z, hz⟩ := exists_function_residue (K := K) p π hπ η hη c
  have hmem : ρ z ∈ A := hincl (show z ∈ (⊤ : IntermediateField E K) from trivial)
  obtain ⟨f, hf⟩ := exists_residue_polynomial (E := E) (ρ ∘ x) ht hmem η
  refine ⟨f, ?_⟩
  change Algebra.trace (ZMod p) κ (res (MvPolynomial.aeval (branchCoordinates (ρ ∘ x) (ρ t)) f * η)) = 1
  rw [hf, hz, hc]

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximationMixed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open MvPolynomial HahnSeries IsLocalRing

variable {ι E B : Type*} [Field E] [Field B]

/-- Evaluation after identifying the two time variables agrees with ordinary
polynomial evaluation at the selected tuple. -/
theorem eval_toMixedTest [Fintype ι] (φ : E →+* B) (x : ι → B) (t : Bˣ)
    (f : MvPolynomial (ι ⊕ Bool) E) : mixedEval φ x t (toMixedTest f) =
      eval₂ φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) f := by
  classical
  have h : (mixedEval φ x t).comp toMixedTest =
      eval₂Hom φ (Sum.elim x (fun b => if b then (t : B) else (t : B)⁻¹)) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [signedTimeExponent]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain signedTimeExponent
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      rcases j with (i | b)
      · simp [signedTimeExponent, Finsupp.single_apply, apply_ite]
      · cases b <;> simp [signedTimeExponent]
  exact DFunLike.congr_fun h f

variable {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]

attribute [local instance] branchPrimeAlgebra

/-- Section 10.2's actual mixed Laurent test, before the high Cartier power
compresses its support to the prescribed box. -/
theorem exists_trace_one_mixed [Fintype ι] (x : ι → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K (t : K)).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K))
      (ρ ∘ x) (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  obtain ⟨f, hf⟩ := exists_trace_one_polynomial p π hπ x (t : K) hgen ht η hη
  exact ⟨toMixedTest f, by rw [eval_toMixedTest]; exact hf⟩

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueApproximationParameter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing
open scoped Polynomial

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Algebra E[X] K]
  [IsScalarTower E E[X] K] [Algebra (FractionRing E[X]) K] [IsScalarTower E[X] (FractionRing E[X]) K]

/-- Generators over the rational function field together with its parameter generate over `E`. -/
theorem parameter_adjoin_eq_top (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤) :
    IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x)) = ⊤ := by
  let A := IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x))
  have ht : algebraMap E[X] K Polynomial.X ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hpoly (g : E[X]) : algebraMap E[X] K g ∈ A := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact A.mul_mem (by rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact A.algebraMap_mem a)
        (A.toSubring.pow_mem ht n)
  have hrat (w : FractionRing E[X]) : algebraMap _ K w ∈ A := by
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective E[X] w
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact A.div_mem (hpoly _) (hpoly _)
  let A' : IntermediateField (FractionRing E[X]) K := { A.toSubfield with algebraMap_mem' := hrat }
  have htop : ⊤ ≤ A' := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact top_unique fun z _ => htop (show z ∈ (⊤ : IntermediateField (FractionRing E[X]) K) from trivial)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Algebra O K] [IsFractionRing O K]

attribute [local instance] branchPrimeAlgebra

end Residue

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {σ β O E K : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field E] [Fintype E] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra E K]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  [CharP E p] [Algebra (ZMod p) E]

attribute [local instance] branchPrimeAlgebra

/-- Lemma 10.1's nonzero pin and matrix action on the branch of §9. The branch generates
the function field, the parameter has positive order, the chart equations vanish, and the
Jacobian is nonsingular. The uniformizer proves that the parameter differential is nonzero. A single choice of power works for all
degree-bounded regular input polynomials with prime-field special value. -/
theorem branch_residue_pins (π : O) (hπ : Irreducible π) (x : σ → K) (t : Kˣ)
    (hgen : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤)
    (B : Basis β (ZMod p) E) (L D : ℕ) (g : σ → MvPolynomial (Option σ) E) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let y := fun i : Option σ => i.elim (τ : LaurentSeries (ResidueField O)) v
    let J := (chartJacobian φ y g).det
    let dt := LaurentSeries.derivative (ResidueField O) (τ : LaurentSeries (ResidueField O))
    let η₀ := dt / J
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ v τ η₀)
    0 < (ρ (t : K)).order →
    (∀ i, MvPolynomial.eval₂Hom φ y (g i) = 0) →
    J ≠ 0 →
    (∀ i : Index β σ H, -(D : ℤ) ≤ (evaluate φ v τ (test B i) * η₀).order) →
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial σ E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField O) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ y J dt η₀ H Ω ht hg hJ hpole
  have hparam : parameter (ResidueField O) ∈ Set.range ρ :=
    ⟨algebraMap O K π, branchLaurentExpansion_uniformizer p π hπ K⟩
  have hdt : dt ≠ 0 := branch_parameter_derivative_ne_zero p ρ x (t : K) hgen hparam g hg hJ
  apply residue_pins_of_branch p φ v τ η₀ B L D g _ _ hpole
  · intro u _
    exact pin_compatibility_iterate p g φ v τ η₀ (branch_formula_prime p g φ v τ hg hJ hdt) u
  · exact exists_trace_one_mixed p π hπ x t hgen ht η₀ (div_ne_zero hdt hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GreedyBasis
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RankQuery

open scoped BigOperators

private theorem prefix_weight_balance {n : ℕ} (s : Finset (Fin n)) :
    (∑ i ∈ s, (i.val + 1)) + (∑ j : Fin n, (s.filter (· ≤ j)).card) =
      s.card * (n + 1) := by
  classical
  have hcount (i : Fin n) : (∑ j : Fin n, if i ≤ j then 1 else 0) = n - i.val := by
    rw [← Finset.card_filter]
    have h : Finset.univ.filter (fun j : Fin n => i ≤ j) = Finset.Ici i := by ext; simp
    rw [h, Fin.card_Ici]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]
  simp_rw [hcount]
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i ∈ s, (n + 1) := Finset.sum_congr rfl fun i _ => by have := i.isLt; omega
    _ = _ := by simp

private theorem eq_of_prefix_counts {n : ℕ} {s t : Finset (Fin n)}
    (h : ∀ j : Fin n, (s.filter (· ≤ j)).card = (t.filter (· ≤ j)).card) :
    s = t := by
  classical
  ext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hlt : s.filter (· < j) = t.filter (· < j) := by
      ext i
      by_cases hi : i < j
      · simp [hi, ih i hi]
      · simp [hi]
    have count (u : Finset (Fin n)) :
        (u.filter (· ≤ j)).card = (u.filter (· < j)).card + if j ∈ u then 1 else 0 := by
      by_cases hj : j ∈ u
      · have hu : u.filter (· ≤ j) = insert j (u.filter (· < j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          grind
        simp [hu, hj]
      · have hu : u.filter (· ≤ j) = u.filter (· < j) := by
          ext i
          simp only [Finset.mem_filter]
          grind
        simp [hu, hj]
    have he := h j
    rw [count s, count t, hlt] at he
    by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all

/-- At fixed cardinality, domination of every prefix count strictly lowers the sum of
one-based indices unless the two sets coincide. -/
theorem weight_lt_of_prefix_dominance {n r : ℕ} {S T : Set.powersetCard (Fin n) r}
    (hdom : ∀ j : Fin n, (T.val.filter (· ≤ j)).card ≤ (S.val.filter (· ≤ j)).card)
    (hne : S ≠ T) : (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  classical
  have hstrict : ∃ j : Fin n, (T.val.filter (· ≤ j)).card < (S.val.filter (· ≤ j)).card := by
    by_contra! he
    exact hne (Subtype.ext (eq_of_prefix_counts (fun j => (he j).antisymm (hdom j))))
  obtain ⟨j, hj⟩ := hstrict
  have hsum : (∑ i : Fin n, (T.val.filter (· ≤ i)).card) <
      ∑ i : Fin n, (S.val.filter (· ≤ i)).card :=
    Finset.sum_lt_sum (fun i _ => hdom i) ⟨j, Finset.mem_univ _, hj⟩
  have hs := prefix_weight_balance S.val
  have ht := prefix_weight_balance T.val
  have hcard : S.val.card = T.val.card := S.property.trans T.property.symm
  rw [hcard] at hs
  omega

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
variable {n : ℕ} (v : Fin n → V)

/-- On each prefix the retained rows form an independent spanning family. -/
theorem greedyIndices_prefix (k : ℕ) :
    LinearIndepOn K v ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k}) ∧
      Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
        Submodule.span K (v '' {i | i.val < k}) := by
  classical
  induction k with
  | zero => simp [linearIndepOn_empty]
  | succ k ih =>
    by_cases hk : k < n
    · let j : Fin n := ⟨k, hk⟩
      have hnext : {i : Fin n | i.val < k + 1} = insert j {i | i.val < k} := by
        ext i
        change i.val < k + 1 ↔ i = j ∨ i.val < k
        simp only [Fin.ext_iff, j]
        omega
      have hprev : Set.Iio j = {i : Fin n | i.val < k} := rfl
      rw [hnext, Set.image_insert_eq]
      by_cases hj : j ∈ (greedyIndices K v : Set (Fin n))
      · have hnew := (mem_greedyIndices K v j).mp hj
        rw [hprev] at hnew
        rw [Set.inter_insert_of_mem hj, Set.image_insert_eq]
        constructor
        · apply (linearIndepOn_insert ?_).mpr
          · exact ⟨ih.1, ih.2 ▸ hnew⟩
          · exact fun h => lt_irrefl k h.2
        · rw [Submodule.span_insert, Submodule.span_insert, ih.2]
      · have hdep : v j ∈ Submodule.span K (v '' {i : Fin n | i.val < k}) := by
          by_contra hn
          exact hj ((mem_greedyIndices K v j).mpr (hprev ▸ hn))
        rw [Set.inter_insert_of_notMem hj, Submodule.span_insert_eq_span hdep]
        exact ih
    · have hsame : {i : Fin n | i.val < k + 1} = {i | i.val < k} := by
        ext i
        have hi := i.isLt
        change i.val < k + 1 ↔ i.val < k
        omega
      rwa [hsame]

theorem greedyIndices_span_prefix (k : ℕ) :
    Submodule.span K (v '' ((greedyIndices K v : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i | i.val < k}) :=
  (greedyIndices_prefix K v k).2

theorem greedyIndices_linearIndepOn :
    LinearIndepOn K v (greedyIndices K v : Set (Fin n)) := by
  simpa using (greedyIndices_prefix K v n).1

private theorem card_eq_finrank_image (v : Fin n → V) {S : Finset (Fin n)}
    (hind : LinearIndepOn K v (S : Set (Fin n))) :
    S.card = Module.finrank K (Submodule.span K (v '' (S : Set (Fin n)))) := by
  rw [Set.image_eq_range, finrank_span_eq_card hind]
  simp

private theorem card_prefix_le (v : Fin n → V) {S T : Finset (Fin n)}
    (hS : LinearIndepOn K v (S : Set (Fin n))) (hT : LinearIndepOn K v (T : Set (Fin n)))
    (hspan : ∀ k : ℕ, Submodule.span K (v '' ((S : Set (Fin n)) ∩ {i | i.val < k})) =
      Submodule.span K (v '' {i : Fin n | i.val < k})) (j : Fin n) :
    (T.filter (· ≤ j)).card ≤ (S.filter (· ≤ j)).card := by
  let early := {i : Fin n | i.val < j.val + 1}
  have hp (B : Finset (Fin n)) : ((B.filter (· ≤ j) : Finset (Fin n)) : Set (Fin n)) =
      (B : Set (Fin n)) ∩ early := by
    ext i
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, early, Set.mem_ofPred_eq]
    exact and_congr_right' (Nat.lt_succ_iff.symm : i.val ≤ j.val ↔ i.val < j.val + 1)
  rw [card_eq_finrank_image K v (hT.mono (Finset.filter_subset _ _)),
    card_eq_finrank_image K v (hS.mono (Finset.filter_subset _ _)), hp, hp, hspan]
  let := Module.Finite.span_of_finite K ((Set.toFinite early).image v)
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono Set.inter_subset_right))

/-- Among all independent rank-sized subsets, the first basis selected in index order is
uniquely of smallest total weight. Its indices span the entire family. -/
theorem exists_isolatedBasis {r : ℕ}
    (hr : r = Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ S : Set.powersetCard (Fin n) r,
      LinearIndepOn K v (S : Set (Fin n)) ∧
      Submodule.span K (v '' (S : Set (Fin n))) = Submodule.span K (Set.range v) ∧
      ∀ T : Set.powersetCard (Fin n) r, LinearIndepOn K v (T : Set (Fin n)) → S ≠ T →
        (∑ i ∈ S.val, (i.val + 1)) < ∑ i ∈ T.val, (i.val + 1) := by
  have hspan : Submodule.span K (v '' (greedyIndices K v : Set (Fin n))) =
      Submodule.span K (Set.range v) := by simpa using greedyIndices_span_prefix K v n
  have hind := greedyIndices_linearIndepOn K v
  have hcard : (greedyIndices K v).card = r := by rw [card_eq_finrank_image K v hind, hspan, hr]
  let S : Set.powersetCard (Fin n) r := Set.powersetCard.ofCard hcard
  refine ⟨S, hind, hspan, ?_⟩
  intro T hT hne
  exact weight_lt_of_prefix_dominance (card_prefix_le K v hind hT (greedyIndices_span_prefix K v)) hne

end RankQuery

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.Diagonal
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

section Substitution

variable {Query Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- Specializing the query variables at the live coefficient vector gives
the contraction with one factor per processor. -/
theorem eval_queryPolynomial {k : Type*} [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) (c : Query → k) :
    eval c (queryPolynomial k query) = ∑ links, ∏ proc, c (query links proc) := by
  classical
  simp [queryPolynomial]

/-- Substituting the full polynomial table for each queried coefficient gives
the contraction `A_I` over the parameter ring, before taking a boundary value. -/
theorem substitute_queryPolynomial {k E Param : Type*} [CommSemiring k] [CommSemiring E]
    (base : k →+* E) (Y : Query → MvPolynomial Param E)
    (query : (Wire → Bool) → Proc → Query) :
    eval₂Hom (C.comp base) Y (queryPolynomial k query) =
      ∑ links, ∏ proc, Y (query links proc) := by
  classical
  simp [queryPolynomial]

end Substitution

section Rows

variable {Param I k E : Type*} [CommRing k] [CommSemiring E]

/-- The entry of the whole polynomial is the coefficient-weighted sum from
equation (10.1), even if a coefficient arises by cancellation of assignments. -/
theorem pinEntry_eq_support_sum (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (A : MvPolynomial Param E) :
    pinEntry W i h A = ∑ μ ∈ A.support, W μ i h (A.coeff μ) := by
  nth_rw 1 [A.as_sum]
  simp only [map_sum, pinEntry_monomial]

variable [Fintype I]

/-- Pair the live column equation with the residue vector and use the
substituted row equations. The extra branch would force its chosen nonzero
residue coordinate to vanish. This holds also in characteristic two. -/
theorem incompatible_pin_equations [DecidableEq I] (hstar : I) (Ω Z : I → k)
    (K : I → I → k) (hnonzero : Ω hstar ≠ 0)
    (hrow : ∀ i, ∑ h, K i h * Ω h = Z i * Ω i)
    (hcol : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, K i h) : False := by
  have htotal :
      (∑ h, Z h * Ω h) = Ω hstar + ∑ i, Z i * Ω i := by
    calc
      (∑ h, Z h * Ω h) =
          ∑ h, ((if h = hstar then 1 else 0) + ∑ i, K i h) * Ω h := by
            simp_rw [← hcol]
      _ = (∑ h, (if h = hstar then (1 : k) else 0) * Ω h) +
          ∑ h, ∑ i, K i h * Ω h := by
            simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      _ = Ω hstar + ∑ i, ∑ h, K i h * Ω h := by
            congr 1
            · simp [ite_mul]
            · exact Finset.sum_comm
      _ = Ω hstar + ∑ i, Z i * Ω i := by simp_rw [hrow]
  exact hnonzero ((add_eq_right.mp htotal.symm))

/-- In (11.3) the evaluator guesses one expansion assignment and evaluates
one matrix entry. Additivity converts this path sum into the column equation
for the same row polynomials tested by (10.1). -/
theorem incompatible_assignment_evaluator [DecidableEq I] {Path : I → Type*}
    [∀ i, Fintype (Path i)] (W : (Param →₀ ℕ) → I → I → E →+ k)
    (hstar : I) (Ω Z : I → k) (hnonzero : Ω hstar ≠ 0)
    (A : I → MvPolynomial Param E)
    (μ : ∀ i, Path i → Param →₀ ℕ) (a : ∀ i, Path i → E)
    (hexpand : ∀ i, A i = ∑ e, monomial (μ i e) (a i e))
    (hresidue : ∀ i, ∑ h, pinEntry W i h (A i) * Ω h = Z i * Ω i)
    (hlive : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, ∑ e, W (μ i e) i h (a i e)) :
    False := by
  apply incompatible_pin_equations hstar Ω Z (fun i h => pinEntry W i h (A i)) hnonzero hresidue
  intro h
  simpa only [hexpand, map_sum, pinEntry_monomial] using hlive h

end Rows

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchJacobianDegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Partial differentiation does not increase total degree in any characteristic. -/
theorem pderiv_degree (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans ((Finsupp.degree_mono ?_).trans (le_totalDegree ha))
  exact tsub_le_self

variable [Fintype ι] [DecidableEq ι]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.NullstellensatzGraph
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I : Type*} [Field E] {n : ℕ}

/-- Qualitative Nullstellensatz gives a certificate before any degree bound is imposed. -/
theorem exists_certificate_of_inconsistent [IsAlgClosed E] [Fintype I]
    (F : I → MvPolynomial (Fin n) E) (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, ∑ i, A i * F i = 1 := by
  let J := Ideal.span (Set.range F)
  have hzero : zeroLocus E J = ∅ := by
    rw [zeroLocus_span]
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply hno
    exact ⟨x, fun i => by simpa only [aeval_eq_eval] using hx (F i) ⟨i, rfl⟩⟩
  have hrad : (1 : MvPolynomial (Fin n) E) ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := E), hzero]
    intro x hx
    exact False.elim hx
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hrad
  exact Ideal.mem_span_range_iff_exists_fun.mp (by simpa using hm : 1 ∈ J)

/-- The graph functions generate the full polynomial algebra if the system is inconsistent. -/
theorem graphGenerator_adjoin [IsAlgClosed E] [Fintype I] (F : I → MvPolynomial (Fin n) E)
    (hno : ¬ ∃ x : Fin n → E, ∀ i, eval x (F i) = 0) :
    Algebra.adjoin E (Set.range (graphGenerator F)) = ⊤ := by
  let S := Algebra.adjoin E (Set.range (graphGenerator F))
  have gen (i : Fin n ⊕ I) : graphGenerator F i ∈ S :=
    Algebra.subset_adjoin ⟨i, rfl⟩
  have hrename (p : MvPolynomial (Fin n) E) : rename Fin.succ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using S.algebraMap_mem c
    | add p q hp hq => simpa using S.add_mem hp hq
    | mul_X p j hp => simpa [graphGenerator] using S.mul_mem hp (gen (.inl j))
  obtain ⟨u, hu⟩ := exists_certificate_of_inconsistent F hno
  have ht : X (0 : Fin (n+1)) ∈ S := by
    have h := congrArg (fun p => X (0 : Fin (n+1)) * rename Fin.succ p) hu
    simp only [map_sum, map_mul, map_one, mul_one, Finset.mul_sum] at h
    rw [← h]
    apply S.sum_mem
    intro i _
    simpa only [graphGenerator, mul_left_comm] using S.mul_mem (hrename (u i)) (gen (.inr i))
  apply top_unique
  rw [← adjoin_range_X (σ := Fin (n+1)) (R := E)]
  apply Algebra.adjoin_le
  rintro _ ⟨j, rfl⟩
  exact Fin.cases ht (fun i => gen (.inl i)) j

/-- Every linear combination of the graph functions has the displayed affine-in-`t` form. -/
theorem graphGenerator_span_decompose [Fintype I] (F : I → MvPolynomial (Fin n) E)
    {q : MvPolynomial (Fin (n+1)) E} (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) :
    ∃ (l : Fin n → E) (c : I → E), q = (∑ j, C (l j) * X j.succ) +
      X 0 * ∑ i, C (c i) * rename Fin.succ (F i) := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  refine ⟨fun j => v (.inl j), fun i => v (.inr i), ?_⟩
  rw [← hv, Fintype.sum_sum_type, Finset.mul_sum]
  simp only [graphGenerator, smul_eq_C_mul, mul_left_comm]

/-- Normalization by linear combinations increases the equation degree by at most one. -/
theorem graphGenerator_span_degree [Fintype I] (F : I → MvPolynomial (Fin n) E) {D : ℕ}
    (hF : ∀ i, (F i).totalDegree ≤ D) {q : MvPolynomial (Fin (n+1)) E}
    (hq : q ∈ Submodule.span E (Set.range (graphGenerator F))) : q.totalDegree ≤ D + 1 := by
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hq
  rw [← hv]
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_smul_le ..).trans
  cases i with
  | inl j => simp [graphGenerator]
  | inr i =>
    apply (totalDegree_mul ..).trans
    have h := (totalDegree_rename_le Fin.succ (F i)).trans (hF i)
    rw [totalDegree_X]
    omega

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GraphCertificateExtraction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

variable {E I V W : Type*} [Field E] [Fintype I]

private theorem bounded_substitution_difference
    (F : I → MvPolynomial W E) (a b : V → MvPolynomial W E) (D : ℕ)
    (ha : ∀ v, (a v).totalDegree ≤ D) (hb : ∀ v, (b v).totalDegree ≤ D)
    (c : V → I → MvPolynomial W E) (hc : ∀ v i, (c v i).totalDegree ≤ D)
    (hdiff : ∀ v, ∑ i, c v i * F i = a v - b v) (p : MvPolynomial V E) :
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * p.totalDegree) ∧
      ∑ i, A i * F i = aeval a p - aeval b p := by
  classical
  let property (q : MvPolynomial V E) :=
    (aeval a q).totalDegree ≤ D * q.totalDegree ∧
    ∃ A : I → MvPolynomial W E, (∀ i, (A i).totalDegree ≤ D * q.totalDegree) ∧
      ∑ i, A i * F i = aeval a q - aeval b q
  have mono : ∀ s r, property (monomial s r) := by
    apply induction_on_monomial
    · intro r
      exact ⟨by simp, fun _ => 0, by simp, by simp⟩
    · intro q v hq
      by_cases hz : q = 0
      · subst q
        exact ⟨by simp, fun _ => 0, by simp, by simp⟩
      obtain ⟨hdeg, A, hA, hAsum⟩ := hq
      have htotal : (q * X v).totalDegree = q.totalDegree + 1 := by
        rw [totalDegree_mul_of_isDomain hz (X_ne_zero v), totalDegree_X]
      simp only [property, map_mul, aeval_X, htotal, Nat.mul_add, Nat.mul_one]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hdeg (ha v)), ?_⟩
      refine ⟨fun i => aeval a q * c v i + A i * b v, fun i => ?_, ?_⟩
      · exact (totalDegree_add ..).trans (max_le
          ((totalDegree_mul ..).trans (Nat.add_le_add hdeg (hc v i)))
          ((totalDegree_mul ..).trans (Nat.add_le_add (hA i) (hb v))))
      · simp only [add_mul, Finset.sum_add_distrib]
        calc
          _ = aeval a q * (∑ i, c v i * F i) + (∑ i, A i * F i) * b v := by
            rw [Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
          _ = _ := by rw [hdiff, hAsum]; ring
  choose A hA heq using fun s => (mono s (p.coeff s)).2
  refine ⟨fun i => ∑ s ∈ p.support, A s i, fun i => totalDegree_finsetSum_le fun s hs => ?_, ?_⟩
  · apply (hA s i).trans
    exact Nat.mul_le_mul_left _ ((totalDegree_monomial_le s _).trans (le_totalDegree hs))
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [heq, Finset.sum_sub_distrib, ← map_sum, ← p.as_sum]

private theorem separate_parameter {n : ℕ} (p : MvPolynomial (Fin n) E) :
    finSuccEquiv E n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

/-- Replacing the normalized coordinates by polynomials independent of the
parameter amounts to mapping the coefficients of the univariate relation. -/
private theorem specialize_parameter {n m : ℕ} (L : Fin m → MvPolynomial (Fin n) E)
    (U : MvPolynomial (Fin (m+1)) E) :
    finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U) =
      Polynomial.map (aeval L).toRingHom (finSuccEquiv E m U) := by
  induction U using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Polynomial.map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ, separate_parameter]

/-- Extract the bounded certificate for an inconsistent system from a monic
relation on a linear Noether normalization of its graph. -/
theorem graph_monic_certificate {n m H D : ℕ} (F : I → MvPolynomial (Fin n) E)
    (hF : ∀ i, (F i).totalDegree ≤ D)
    (Q : Fin m → MvPolynomial (Fin (n+1)) E)
    (hQ : ∀ j, Q j ∈ Submodule.span E (Set.range (graphGenerator F)))
    (U : MvPolynomial (Fin (m+1)) E) (hU : U.totalDegree ≤ H)
    (hmonic : (finSuccEquiv E m U).Monic)
    (hzero : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ A : I → MvPolynomial (Fin n) E, (∀ i, (A i).totalDegree ≤ (D+1)*H) ∧
      ∑ i, A i * F i = 1 := by
  classical
  choose l c hl using fun j => graphGenerator_span_decompose F (hQ j)
  let L (j : Fin m) : MvPolynomial (Fin n) E := ∑ i, C (l j i) * X i
  have hlift (j) : rename Fin.succ (L j) = ∑ i, C (l j i) * X i.succ := by simp [L]
  let a : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) (fun j => rename Fin.succ (L j))
  let b : Fin (m+1) → MvPolynomial (Fin (n+1)) E := Fin.cons (X 0) Q
  let diff : Fin (m+1) → I → MvPolynomial (Fin (n+1)) E :=
    Fin.cons (fun _ => 0) (fun j i => -(X 0 * C (c j i)))
  have ha (i) : (a i).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [a]) (fun j => ?_) i
    simp only [a, Fin.cons_succ, hlift]
    apply totalDegree_finsetSum_le
    intro u _
    simpa using (totalDegree_mul (C (l j u) : MvPolynomial (Fin (n+1)) E) (X u.succ)).trans
      (by simp)
  have hb (i) : (b i).totalDegree ≤ D+1 := by
    exact Fin.cases (by simp [b]) (fun j => graphGenerator_span_degree F hF (hQ j)) i
  have hdiff (i) : ∑ v, diff i v * rename Fin.succ (F v) = a i - b i := by
    refine Fin.cases (by simp [a,b,diff]) (fun j => ?_) i
    simp only [diff, a, b, Fin.cons_succ, hl, hlift, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
    abel
  have hd (i j) : (diff i j).totalDegree ≤ D+1 := by
    refine Fin.cases (by simp [diff]) (fun u => ?_) i
    simp only [diff, Fin.cons_succ, totalDegree_neg]
    exact (totalDegree_mul ..).trans (by simp)
  obtain ⟨M, hM, he⟩ := bounded_substitution_difference (fun i => rename Fin.succ (F i))
    a b (D+1) ha hb diff hd hdiff U
  have hz : aeval b U = 0 := hzero
  rw [hz, sub_zero] at he
  let d := (finSuccEquiv E m U).natDegree
  refine ⟨fun i => (finSuccEquiv E n (M i)).coeff d, fun i => ?_, ?_⟩
  · by_cases hc : (finSuccEquiv E n (M i)).coeff d = 0
    · simp [hc]
    · have := totalDegree_coeff_finSuccEquiv_add_le (M i) d hc
      change ((finSuccEquiv E n (M i)).coeff d).totalDegree ≤ _
      exact ((Nat.le_add_right _ d).trans this).trans ((hM i).trans (Nat.mul_le_mul_left _ hU))
  · have ht := congrArg (fun p => (finSuccEquiv E n p).coeff d) he
    change _ = (finSuccEquiv E n (aeval (Fin.cons (X 0) (fun j => rename Fin.succ (L j))) U)).coeff d at ht
    rw [specialize_parameter, Polynomial.coeff_map, hmonic.coeff_natDegree, map_one] at ht
    simpa only [map_sum, map_mul, separate_parameter, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul_C] using ht

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleRatio
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K E I : Type*} [Field K] [Field E] {h : ℕ}

private theorem eval_ratioLift (φ : Polynomial K →+* E) (w : E) (y : Fin (h+1) → E)
    (p : MvPolynomial (Fin h) (Polynomial K)) :
    eval₂ (Polynomial.eval₂RingHom φ w) y (ratioLift p) = eval₂ φ (y ∘ Fin.succ) p := by
  rw [ratioLift, eval₂_map, Polynomial.eval₂RingHom_comp_C, eval₂_rename]

/-- The graph equations admit exactly the ratios at points where the denominator is nonzero. -/
theorem ratioSystem_solution_iff (φ : Polynomial K →+* E) (w : E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K)) :
    (∃ y : Fin (h+1) → E, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0) ↔
      ∃ x : Fin h → E, (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0 ∧
        w = eval₂ φ x A / eval₂ φ x B := by
  constructor
  · rintro ⟨y, hy⟩
    let x := y ∘ Fin.succ
    have hi : y 0 * eval₂ φ x B = 1 := by
      simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr false)
    have hb : eval₂ φ x B ≠ 0 := fun hz => by simp [hz] at hi
    refine ⟨x, fun i => ?_, hb, (eq_div_iff hb).2 ?_⟩
    · simpa [x, ratioSystem, eval_ratioLift] using hy (.inl i)
    · simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr true)
  · rintro ⟨x, hg, hb, rfl⟩
    let y := Fin.cons (α := fun _ => E) (eval₂ φ x B)⁻¹ x
    have hxy : y ∘ Fin.succ = x := by ext i; simp [y]
    refine ⟨y, fun i => ?_⟩
    rcases i with i | ( _ | _ )
    · simpa [ratioSystem, eval_ratioLift, hxy] using hg i
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, y, hb]
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, hb]

/-- Only finiteness of the locus where the denominator is nonzero is needed to
control the value image. -/
theorem finite_ratioSystem_parameters_of_domain (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  apply (hfin.image (fun x => eval₂ φ x A / eval₂ φ x B)).subset
  intro w hw
  obtain ⟨x, hx, hB, rfl⟩ := (ratioSystem_solution_iff φ w g A B).mp hw
  exact ⟨x, ⟨hx, hB⟩, rfl⟩

private theorem degree_ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    (ratioLift p).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_rename_le Fin.succ p)
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree
  exact support_map_subset Polynomial.C _ hm

/-- Total degree in the fiber coordinates and the inverse coordinate. -/
theorem ratioSystem_totalDegree_le {d : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (i : I ⊕ Bool) :
    (ratioSystem g A B i).totalDegree ≤ d+1 := by
  rcases i with i | ( _ | _ )
  · exact (degree_ratioLift _).trans ((hg i).trans (Nat.le_succ d))
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right ((degree_ratioLift _).trans hB) _
    · simp
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_C, zero_add]
      exact (degree_ratioLift _).trans (hB.trans (Nat.le_succ d))
    · exact (degree_ratioLift _).trans (hA.trans (Nat.le_succ d))

private theorem coeff_ratioLift (p : MvPolynomial (Fin h) (Polynomial K))
    (m : Fin (h+1) →₀ ℕ) :
    (ratioLift p).coeff m = Polynomial.C ((rename Fin.succ p).coeff m) := by
  rw [ratioLift, coeff_map]

private theorem tdegree_renamed {e : ℕ} (p : MvPolynomial (Fin h) (Polynomial K))
    (hp : ∀ m, (p.coeff m).natDegree ≤ e) (m : Fin (h+1) →₀ ℕ) :
    ((rename Fin.succ p).coeff m).natDegree ≤ e := by
  by_cases hz : (rename Fin.succ p).coeff m = 0
  · simp [hz]
  obtain ⟨u, rfl, _⟩ := coeff_rename_ne_zero Fin.succ p m hz
  rw [coeff_rename_mapDomain _ (Fin.succ_injective h)]
  exact hp u

/-- Every coefficient of the graph equations is at most linear in the value parameter W. -/
theorem ratioSystem_Wdegree_le (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) :
    ((ratioSystem g A B i).coeff m).natDegree ≤ 1 := by
  classical
  rcases i with i | ( _ | _ )
  · simp [ratioSystem, coeff_ratioLift]
  · rw [ratioSystem, coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split <;> simp [coeff_ratioLift]
    · split <;> simp
  · rw [ratioSystem, coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
    · simp

/-- Every t-coefficient retains the original t-degree bound, also after introducing W. -/
theorem ratioSystem_tdegree_le {e : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hA : ∀ m, (A.coeff m).natDegree ≤ e) (hB : ∀ m, (B.coeff m).natDegree ≤ e)
    (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) (j : ℕ) :
    (((ratioSystem g A B i).coeff m).coeff j).natDegree ≤ e := by
  classical
  rcases i with i | ( _ | _ )
  · rw [ratioSystem, coeff_ratioLift, Polynomial.coeff_C]
    split
    · exact tdegree_renamed _ (hg i) _
    · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · rw [coeff_ratioLift, Polynomial.coeff_C]
        split
        · exact tdegree_renamed _ hB _
        · simp
      · simp
    · split
      · rw [Polynomial.coeff_one]
        split <;> simp
      · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift,
      mul_comm Polynomial.X, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · exact tdegree_renamed _ hB _
      · simp
    · split
      · exact tdegree_renamed _ hA _
      · simp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveLaurentOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- A summand of strictly least order survives a finite sum of Laurent series. -/
theorem order_sum_of_unique_min {κ I : Type*} [Field κ]
    (s : Finset I) (f : I → LaurentSeries κ) (i : I) (hi : i ∈ s) (hn : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → (f i).order < (f j).order) :
    ∑ j ∈ s, f j ≠ 0 ∧ (∑ j ∈ s, f j).order = (f i).order := by
  classical
  have hc : (∑ j ∈ s, f j).coeff (f i).order = (f i).coeff (f i).order := by
    rw [coeff_sum]
    exact Finset.sum_eq_single i (fun j hj hji => coeff_eq_zero_of_lt_order (hmin j hj hji))
      (fun h => (h hi).elim)
  have hne := hc.trans_ne (coeff_order_eq_zero.not.mpr hn)
  have h := ne_zero_of_coeff_ne_zero hne
  refine ⟨h, le_antisymm (order_le_of_coeff_ne_zero hne) ((le_order_iff_forall h).mpr ?_)⟩
  intro k hk
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j hj => coeff_eq_zero_of_lt_order ?_
  obtain rfl | ne := eq_or_ne j i
  · exact hk
  · exact hk.trans (hmin _ hj ne)

/-- Under any field embedding into Laurent series every nonzero element of a
finite constant field has order zero. -/
theorem order_finite_scalar {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (a : E) (ha : a ≠ 0) : (φ a).order = 0 := by
  classical
  let := Fintype.ofFinite E
  have eq := FiniteField.pow_card_sub_one_eq_one a ha
  have hn : 0 < Fintype.card E - 1 := by
    have h := Fintype.one_lt_card (α := E)
    omega
  have he := congrArg (fun y : E => (φ y).order) eq
  simp only [map_pow, order_pow, nsmul_eq_mul, map_one, order_one] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

/-- The exact order of a nonzero polynomial in the positive-order deformation
parameter. -/
theorem order_eval₂_at_positive_parameter {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (hτ : 0 < τ.order)
    (p : Polynomial E) (hp : p ≠ 0) :
    p.eval₂ φ τ ≠ 0 ∧ (p.eval₂ φ τ).order = (p.natTrailingDegree : ℤ) * τ.order := by
  have ht : τ ≠ 0 := fun hz => by simp [hz] at hτ
  let f := fun j => φ (p.coeff j) * τ ^ j
  have ho (j) (hj : j ∈ p.support) : (f j).order = (j : ℤ) * τ.order := by
    have hj' := Polynomial.mem_support_iff.mp hj
    simp [f, order_mul ((map_ne_zero_iff _ φ.injective).mpr hj') (pow_ne_zero _ ht),
      order_finite_scalar φ _ hj', order_pow]
  let m := p.natTrailingDegree
  have hm : m ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp
  have hfm : f m ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ φ.injective).mpr
    (Polynomial.mem_support_iff.mp hm)) (pow_ne_zero _ ht)
  have h := order_sum_of_unique_min p.support f m hm hfm (fun j hj hjm => by
    rw [ho _ hm, ho _ hj]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp _ hj) hjm.symm)) hτ)
  rw [Polynomial.eval₂_eq_sum]
  change (∑ j ∈ p.support, f j) ≠ 0 ∧ (∑ j ∈ p.support, f j).order = _
  exact ⟨h.1, h.2.trans (ho _ hm)⟩

/-- The pole of a root of a nonzero bivariate eliminant is bounded by the
parameter ramification index times the maximum coefficient degree in `t`. -/
theorem order_bound_of_eliminant {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (hroot : Q.eval₂ (Polynomial.eval₂RingHom φ τ) w = 0) :
    -(D : ℤ) * τ.order ≤ w.order := by
  by_contra! hw
  have hneg : w.order < 0 := lt_of_lt_of_le hw
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg D)) hτ.le)
  have hne : w ≠ 0 := fun hz => by simp [hz] at hneg
  let f := fun j => (Q.coeff j).eval₂ φ τ * w ^ j
  let m := Q.natDegree
  have hm : m ∈ Q.support := Polynomial.natDegree_mem_support_of_nonzero hQ
  have he j (hj : j ∈ Q.support) := order_eval₂_at_positive_parameter φ τ hτ (Q.coeff j)
    (Polynomial.mem_support_iff.mp hj)
  have ho j (hj : j ∈ Q.support) : (f j).order =
      ((Q.coeff j).natTrailingDegree : ℤ) * τ.order + j * w.order := by
    rw [show f j = (Q.coeff j).eval₂ φ τ * w ^ j from rfl,
      order_mul (he j hj).1 (pow_ne_zero j hne), (he j hj).2, order_pow, nsmul_eq_mul]
  have hmin j (hj : j ∈ Q.support) (hjm : j ≠ m) : (f m).order < (f j).order := by
    rw [ho _ hm, ho _ hj]
    have hjm' : (j : ℤ) + 1 ≤ m := by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ hj) hjm)
    have hd : ((Q.coeff m).natTrailingDegree : ℤ) ≤ D := by
      exact_mod_cast ((Q.coeff m).natTrailingDegree_le_natDegree.trans (hD m hm))
    have h1 := mul_le_mul_of_nonneg_right hd hτ.le
    have h2 := mul_le_mul_of_nonpos_right hjm' hneg.le
    have h3 : 0 ≤ ((Q.coeff j).natTrailingDegree : ℤ) * τ.order := by positivity
    linarith
  apply (order_sum_of_unique_min Q.support f m hm
    (mul_ne_zero (he m hm).1 (pow_ne_zero _ hne)) hmin).1
  rw [Polynomial.eval₂_eq_sum] at hroot
  exact hroot

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveParameterCoefficients
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {E σ : Type*} [Field E]

private theorem param_monomial (m : Option σ →₀ ℕ) (a : E) :
    optionEquivRight E σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

private theorem transposed_coeff (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight E σ f).coeff m).coeff n = ((optionEquivLeft E σ f).coeff n).coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [param_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, Polynomial.coeff_add, hp, hq]

/-- A coefficient polynomial in the deformation parameter has degree bounded
by the total degree of the original equation. -/
theorem parameter_coeff_natDegree_le (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) :
    ((optionEquivRight E σ f).coeff m).natDegree ≤ f.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h : (optionEquivLeft E σ f).natDegree < n := by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans_lt hn
  rw [transposed_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  rfl

/-- Viewing the deformation parameter as a scalar cannot increase total
degree in the remaining variables. -/
theorem parameter_totalDegree_le (f : MvPolynomial (Option σ) E) :
    (optionEquivRight E σ f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have h := (mem_support_iff.mp hm : (optionEquivRight E σ f).coeff m ≠ 0)
  let p := (optionEquivRight E σ f).coeff m
  have hn : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h
  rw [transposed_coeff] at hn
  exact (le_totalDegree (mem_support_iff.mpr hn)).trans (totalDegree_coeff_optionEquivLeft_le E σ f _)

/-- Partial differentiation in a coordinate commutes with moving the
deformation parameter to the coefficient ring. -/
theorem parameter_pderiv (f : MvPolynomial (Option σ) E) (j : σ) :
    pderiv j (optionEquivRight E σ f) = optionEquivRight E σ (pderiv (some j) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases i with
    | none => simp [pderiv_X]
    | some i =>
      by_cases e : i = j <;> simp [pderiv_X, e]

/-- The two representations agree under every field specialization, including
at values where the chosen chart denominator vanishes. -/
theorem eval_parameter_coefficients {L : Type*} [Field L] (φ : Polynomial E →+* L)
    (x : σ → L) (f : MvPolynomial (Option σ) E) :
    eval₂ φ x (optionEquivRight E σ f) =
      eval₂ (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, eval₂_C, RingHom.comp_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul, eval₂_mul, optionEquivRight_X_none,
      optionEquivRight_X_some, eval₂_C, eval₂_X, hp, Option.elim_some, Option.elim_none]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveDegreeBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

variable {σ F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype σ]

/-- A family of nonzero univariate annihilators of field generators proves
finiteness and bounds the extension degree by the product of their degrees. -/
theorem finrank_le_prod_of_annihilators (x : σ → L) (g : σ → Polynomial F)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤) (hne : ∀ i, g i ≠ 0)
    (hroot : ∀ i, aeval (x i) (g i) = 0) :
    FiniteDimensional F L ∧ Module.finrank F L ≤ ∏ i, (g i).natDegree := by
  classical
  have integral (i : σ) : IsIntegral F (x i) :=
    (show IsAlgebraic F (x i) from ⟨g i, hne i, hroot i⟩).isIntegral
  have fin := IntermediateField.finiteDimensional_adjoin (S := Set.range x) (by
    rintro _ ⟨i, rfl⟩
    exact integral i)
  rw [hgen] at fin
  refine ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, ?_⟩
  have bound (s : Finset σ) :
      Module.finrank F (IntermediateField.adjoin F (x '' (s : Set σ))) ≤ ∏ i ∈ s, (g i).natDegree := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot, Finset.prod_empty]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
        IntermediateField.adjoin_union]
      refine IntermediateField.finrank_sup_le _ _ |>.trans (Nat.mul_le_mul ?_ ih)
      rw [IntermediateField.adjoin.finrank (integral i)]
      exact natDegree_le_of_dvd (minpoly.dvd F (x i) (hroot i)) (hne i)
  have total := bound Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, hgen, IntermediateField.finrank_top'] at total

/-- For bivariate eliminants over `E[t]`, only their degrees in the outer
coordinate variable enter the extension bound over the rational function field. -/
theorem finrank_le_of_bivariate_eliminants {E : Type*} [Field E]
    [Algebra (FractionRing (Polynomial E)) L] (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (D : ℕ) (hD : ∀ i, (R i).natDegree ≤ D) :
    FiniteDimensional (FractionRing (Polynomial E)) L ∧
      Module.finrank (FractionRing (Polynomial E)) L ≤ D ^ Fintype.card σ := by
  let f := algebraMap (Polynomial E) (FractionRing (Polynomial E))
  have hinj : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨fin, bound⟩ := finrank_le_prod_of_annihilators x (fun i => (R i).map f) hgen
    (fun i => (Polynomial.map_ne_zero_iff hinj).mpr (hne i)) hroot
  refine ⟨fin, bound.trans ?_⟩
  calc
    ∏ i, ((R i).map f).natDegree ≤ ∏ _ : σ, D := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ =>
      (Polynomial.natDegree_map_le).trans (hD i)
    _ = _ := by simp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MonicGraphRelation
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

private theorem eval_split {E S : Type*} [Field E] [CommRing S] [Algebra E S] {m : ℕ}
    (Q : Fin m → S) (T : S) (W : MvPolynomial (Fin (m + 1)) E) :
    Polynomial.eval₂ (aeval Q).toRingHom T (finSuccEquiv E m W) = aeval (Fin.cons T Q) W := by
  have he : (Polynomial.eval₂RingHom (aeval Q).toRingHom T).comp (finSuccEquiv E m).toRingHom =
      (aeval (Fin.cons T Q)).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- If `Q` are algebraically independent and `T` is integral over their image
algebra, every nonzero relation in `(T,Q)` has a monic divisor which is itself a
relation. The divisor has no larger total degree, including in positive characteristic. -/
theorem monic_relation_of_relation {E S : Type*} [Field E] [CommRing S] [IsDomain S]
    [Algebra E S] {m : ℕ} (Q : Fin m → S) (T : S)
    (hinj : Function.Injective (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S))
    (hint : IsIntegral (aeval Q : MvPolynomial (Fin m) E →ₐ[E] S).range T)
    (W : MvPolynomial (Fin (m + 1)) E) (hW : W ≠ 0) (hzero : aeval (Fin.cons T Q) W = 0) :
    ∃ U : MvPolynomial (Fin (m + 1)) E, (finSuccEquiv E m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 ∧ U ∣ W ∧ U.totalDegree ≤ W.totalDegree := by
  let B := MvPolynomial (Fin m) E
  let φ : B →ₐ[E] S := aeval Q
  let : Algebra B S := φ.toRingHom.toAlgebra
  let : Module.IsTorsionFree B S := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let e := AlgEquiv.ofInjective φ hinj
  have hInt : IsIntegral B T := (e.toRingEquiv.isIntegral_iff (by rfl) T).mpr hint
  let P := minpoly B T
  let split := finSuccEquiv E m
  have hroot : Polynomial.aeval T (split W) = 0 := (eval_split Q T W).trans hzero
  have hdiv : P ∣ split W := minpoly.isIntegrallyClosed_dvd hInt hroot
  have hmon : P.Monic := minpoly.monic hInt
  have hdvd : split.symm P ∣ W := by simpa using (map_dvd split.symm hdiv)
  refine ⟨split.symm P, ?_, ?_, hdvd, totalDegree_le_of_dvd_of_isDomain hdvd hW⟩
  · change (split (split.symm P)).Monic
    simpa using hmon
  · rw [← eval_split]
    change Polynomial.aeval T (split (split.symm P)) = 0
    rw [split.apply_symm_apply]
    exact minpoly.aeval B T

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleBidegree
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

/-- Swapping the two variables interchanges the two coefficient indices. -/
theorem swap_coeff_coeff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add, coeff_add] using congrArg₂ (· + ·) ha hb
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

/-- Coefficient degree bounds are outer degree bounds after exchanging the variables. -/
theorem swap_degree_le_iff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (d : ℕ) :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ j, (p.coeff j).natDegree ≤ d := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← swap_coeff_coeff, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [swap_coeff_coeff, h j i hi, coeff_zero]

/-- The outer degree of a determinant is bounded by the matrix order times the entry bound. -/
theorem natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial K)) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ r * d := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (σ i) i)

/-- The parameter degrees of the determinant coefficients have the same bound. -/
theorem coeff_natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial K)))
    (h : ∀ i j k, ((M i j).coeff k).natDegree ≤ d) (k : ℕ) :
    (M.det.coeff k).natDegree ≤ r * d := by
  apply (swap_degree_le_iff _ _).mp _ k
  rw [show Bivariate.swap M.det = (M.map Bivariate.swap).det from
    Bivariate.swap.toRingHom.map_det M]
  apply natDegree_det_le
  exact fun i j ↦ (swap_degree_le_iff _ _).mpr (h i j)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.GrammarLabels
section

namespace OAI
namespace Computability
namespace VPVNP

open MvPolynomial ParseGrammar

variable {V H R : Type*} {n m : ℕ}

variable [Fintype V] [Fintype H]

omit [Fintype V] [Fintype H] in
/-- Each tree uses one label per terminal leaf and one per binary internal vertex. -/
theorem universalGrammar_weight_isHomogeneous (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((universalGrammar V H n).weight d h p).IsHomogeneous (2 * d.val + 1) := by
  induction d using (measure (fun d : Fin n ↦ d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [weight_leaf]
        exact isHomogeneous_X ℤ (.inl (h, v) : GrammarLabel V H n)
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k + 1, hk⟩
        rw [weight_node]
        have hl := ih (leftDegree d b) (leftDegree_lt d b) i l
        have hr := ih (rightDegree d b) (rightDegree_lt d b) j r
        have hb := isHomogeneous_X ℤ (.inr ⟨d, h, b, i, j⟩ : GrammarLabel V H n)
        convert (hb.mul hl).mul hr using 1
        · rfl
        · have := split_degrees d b
          change 2 * d.val + 1 = _
          omega

/-- Reading any coefficient in the input variables leaves a homogeneous polynomial
in the production labels. -/
theorem universalGrammar_coeff_isHomogeneous (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (((universalGrammar V H n).eval d h).coeff e).IsHomogeneous (2 * d.val + 1) := by
  rw [eval_eq_sum, coeff_sum]
  refine IsHomogeneous.sum _ _ _ fun p _ ↦ ?_
  rw [coeff_C_mul]
  let P : MvPolynomial V ℤ := (p.leaves.map X).prod
  have hcoeff : ((p.leaves.map (X (R := MvPolynomial (GrammarLabel V H n) ℤ))).prod).coeff e =
      C (P.coeff e) := by
    rw [← coeff_map]
    simp only [P, map_list_prod, List.map_map, Function.comp_def, MvPolynomial.map_X]
  rw [hcoeff]
  simpa using (universalGrammar_weight_isHomogeneous d h p).mul
    (isHomogeneous_C (GrammarLabel V H n) (P.coeff e))

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ParseTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- Every coefficient polynomial has degree at most the number of nodes in its parses. -/
theorem coordinate_degree {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (coordinate d h e).totalDegree ≤ 2 * d.val + 1 :=
  (universalGrammar_coeff_isHomogeneous d h e).totalDegree_le

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.MacaulayReduction
section

namespace OAI
namespace Computability
namespace VPVNP

namespace CertificateReduction

open MvPolynomial RadicalCertificate

variable {t : ℕ} {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Base change commutes with the entire bounded Macaulay matrix. -/
theorem macaulayMatrix_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (F : ι → MvPolynomial (Fin t) R) (H D : ℕ) :
    macaulayMatrix (fun i => map φ (F i)) H D = (macaulayMatrix F H D).map φ := by
  ext ⟨i, a⟩ j
  change (monomial a.val 1 * map φ (F i)).coeff j.val = φ ((monomial a.val 1 * F i).coeff j.val)
  rw [← coeff_map, map_mul, map_monomial, φ.map_one]

private theorem coefficientRow_one_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (D : ℕ) : (fun j : BoundedMonomial t D =>
      φ ((coefficientRow D (1 : MvPolynomial (Fin t) R)) j)) =
      coefficientRow D (1 : MvPolynomial (Fin t) S) := by
  funext j
  change φ ((1 : MvPolynomial (Fin t) R).coeff j.val) = _
  rw [← coeff_map, map_one]
  rfl

private theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : MvPolynomial (Fin t) R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset φ f)

/-- A uniform weak certificate degree bound turns a failed Macaulay row test
over the base field into a common zero in the extension where the bound holds. -/
theorem commonZero_of_one_notMem {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : ι → MvPolynomial (Fin t) K) (H d : ℕ) (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hmem : coefficientRow (H + d) (1 : MvPolynomial (Fin t) K) ∉
      Submodule.span K (Set.range (macaulayMatrix F H (H + d)).row))
    (bound : WeakCertificateBound E ι t d H) : ∃ x : Fin t → E, ∀ i, aeval x (F i) = 0 := by
  by_contra hno
  let φ := algebraMap K E
  let G (i : ι) := map φ (F i)
  have hn : ¬ ∃ x : Fin t → E, ∀ i, eval x (G i) = 0 := by
    simpa only [G, eval_map, φ, aeval_def] using hno
  obtain ⟨A, hA, he⟩ := bound G (fun i => (totalDegree_map_le φ _).trans (hdeg i)) hn
  have hrow := coefficientRow_sum_mul_mem G A (H + d) hA
  rw [he, macaulayMatrix_map φ F, ← coefficientRow_one_map φ (H + d)] at hrow
  exact hmem (rowSpan_descent _ _ hrow)

end CertificateReduction

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveRamification
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries
open scoped LaurentSeries

/-- Orders of nonzero rational functions in the parameter are multiples of
its positive Laurent order. -/
theorem parameter_order_dvd_rational_order {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (ht : 0 < τ.order)
    (f : FractionRing (Polynomial E) →+* LaurentSeries κ)
    (hf : ∀ p : Polynomial E, f (algebraMap _ _ p) = p.eval₂ φ τ)
    (a : FractionRing (Polynomial E)) (ha : a ≠ 0) : τ.order ∣ (f a).order := by
  obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective (Polynomial E) a
  have hp : p ≠ 0 := fun hz => ha (by simpa [hz] using he.symm)
  have hq' := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hp' := order_eval₂_at_positive_parameter φ τ ht p hp
  have hq'' := order_eval₂_at_positive_parameter φ τ ht q hq'
  have hmul : f a * q.eval₂ φ τ = p.eval₂ φ τ := by
    rw [← he, map_div₀, hf, hf, div_mul_cancel₀ _ hq''.1]
  have eo := congrArg HahnSeries.order hmul
  rw [order_mul ((map_ne_zero_iff _ f.injective).mpr ha) hq''.1, hp'.2, hq''.2] at eo
  exact ⟨(p.natTrailingDegree : ℤ) - q.natTrailingDegree, by linarith⟩

/-- A uniformizer has the first `e` powers linearly independent if all
nonzero base field elements have order divisible by `e`. -/
theorem ramification_le_finrank {F L κ : Type*} [Field F] [Field L] [Algebra F L] [Field κ]
    [FiniteDimensional F L] (f : L →+* LaurentSeries κ) (e : ℕ)
    (base_order : ∀ a : F, a ≠ 0 → (e : ℤ) ∣ (f (algebraMap F L a)).order)
    (s : L) (hs : (f s).order = 1) : e ≤ Module.finrank F L := by
  classical
  have hfs : f s ≠ 0 := fun hz => by simp [hz] at hs
  have hli : LinearIndependent F (fun i : Fin e => s ^ (i : ℕ)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a he i
    by_contra hi
    let S := Finset.univ.filter (fun j => a j ≠ 0)
    let term := fun j : Fin e => f (a j • s ^ (j : ℕ))
    have ha j (hj : j ∈ S) : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have nz j (hj : j ∈ S) : term j ≠ 0 := by
      simp only [term, Algebra.smul_def, map_mul, map_pow]
      exact mul_ne_zero ((map_ne_zero_iff _ f.injective).mpr ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj)))
        (pow_ne_zero _ hfs)
    have ho j (hj : j ∈ S) : (term j).order % e = (j.val : ℤ) := by
      have hn : f (algebraMap F L (a j)) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr
        ((map_ne_zero_iff _ (algebraMap F L).injective).mpr (ha j hj))
      simp only [term, Algebra.smul_def, map_mul, map_pow, order_mul hn (pow_ne_zero _ hfs),
        order_pow, hs, mul_one]
      rw [Int.add_emod, Int.emod_eq_zero_of_dvd (base_order _ (ha _ hj)), zero_add, Int.emod_emod]
      change (j.val : ℤ) % (e : ℤ) = _
      exact Int.emod_eq_of_lt (Int.natCast_nonneg j.val) (by exact_mod_cast j.isLt)
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun j => (term j).order)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have strict k (hk : k ∈ S) (hkj : k ≠ j) : (term j).order < (term k).order := by
      apply lt_of_le_of_ne (hmin k hk)
      intro eq
      have hv : (j.val : ℤ) = k.val := (ho j hj).symm.trans
        ((congrArg (fun n : ℤ => n % e) eq).trans (ho k hk))
      exact hkj (Fin.ext (by exact_mod_cast hv.symm))
    apply (order_sum_of_unique_min S term j hj (nz _ hj) strict).1
    calc
      ∑ j ∈ S, term j = ∑ j, term j := Finset.sum_subset (Finset.filter_subset _ _) (fun k _ h => by
        have hk : a k = 0 := by simpa [S] using h
        simp [term, hk])
      _ = 0 := (map_sum f _ _).symm.trans ((congrArg f he).trans (map_zero f))
  simpa using hli.fintype_card_le_finrank

/-- The Laurent expansion of the actual DVR uniformizer has order one. -/
theorem normalized_uniformizer_order {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s) :
    (Residue.branchLaurentExpansion p s hs L (algebraMap O L s)).order = 1 := by
  rw [Residue.branchLaurentExpansion_regular, Residue.branchExpansion_uniformizer]
  exact (congrArg HahnSeries.order PowerSeries.coe_X).trans (order_single one_ne_zero)

/-- A nonzero regular function vanishing at the residue point has positive
order in the actual completed uniformizer expansion. -/
theorem positive_order_at_zero {O L : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field L] [Algebra O L] [IsFractionRing O L]
    (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (IsLocalRing.ResidueField O) p]
    [Finite (IsLocalRing.ResidueField O)] (s : O) (hs : Irreducible s)
    (a : O) (ha : a ≠ 0) (hzero : IsLocalRing.residue O a = 0) :
    0 < (Residue.branchLaurentExpansion p s hs L (algebraMap O L a)).order := by
  let w := Residue.branchExpansion p s hs a
  have hw : w ≠ 0 := (map_ne_zero_iff _ (Residue.branchExpansion_injective p s hs)).mpr ha
  have hn : HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hw
  rw [Residue.branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order
  by_contra! h
  apply (coeff_order_eq_zero.not.mpr hn)
  rw [PowerSeries.coeff_coe]
  split_ifs with hl
  · rfl
  · have h0 : (HahnSeries.ofPowerSeries ℤ (IsLocalRing.ResidueField O) w).order = 0 :=
      le_antisymm h (le_of_not_gt hl)
    simp only [h0, Int.natAbs_zero]
    exact (Residue.coeff_zero_branchExpansion p s hs a).trans hzero

/-- The Laurent order of the parameter in the actual completion is positive
and bounded by the degree of the arithmetic function field over `E(t)`. -/
theorem completed_order_le_degree {E L : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    [FiniteDimensional (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s)
    (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits) :
    let τ := Residue.branchLaurentExpansion p s hs L (algebraMap (Polynomial E) L Polynomial.X)
    0 < τ.order ∧ τ.order ≤ Module.finrank (FractionRing (Polynomial E)) L := by
  let F := FractionRing (Polynomial E)
  let t := algebraMap (Polynomial E) L Polynomial.X
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f t
  let v : V := ⟨t, V.nonunits_subset ht⟩
  have hv : v ≠ 0 := by
    intro h
    have eq : t = 0 := congrArg Subtype.val h
    change algebraMap (Polynomial E) L Polynomial.X = 0 at eq
    rw [IsScalarTower.algebraMap_apply (Polynomial E) F L] at eq
    exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial E) F
      (((algebraMap F L).injective (eq.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hτ : 0 < τ.order := positive_order_at_zero p s hs v hv
    ((IsLocalRing.residue_eq_zero_iff v).mpr (V.coe_mem_nonunits_iff.mp ht))
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  have hf (q : Polynomial E) : (f.comp (algebraMap F L)) (algebraMap _ _ q) = q.eval₂ φ τ := by
    rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (Polynomial E) F L]
    exact RingHom.congr_fun ev q
  have hbase (a : F) (ha : a ≠ 0) : (τ.order.toNat : ℤ) ∣ (f (algebraMap F L a)).order := by
    rw [Int.toNat_of_nonneg hτ.le]
    exact parameter_order_dvd_rational_order φ τ hτ _ hf a ha
  have hdeg := ramification_le_finrank f τ.order.toNat hbase (algebraMap V L s)
    (normalized_uniformizer_order p s hs)
  refine ⟨hτ, ?_⟩
  change τ.order ≤ (Module.finrank F L : ℤ)
  rw [← Int.toNat_of_nonneg hτ.le]
  exact_mod_cast hdeg

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurvePoleBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- The derivative of a positive-order Laurent series is regular. -/
theorem derivative_regular {κ : Type*} [Field κ] (τ : LaurentSeries κ) (hτ : 0 < τ.order) :
    0 ≤ (LaurentSeries.derivative κ τ).order := by
  obtain h | h := eq_or_ne (LaurentSeries.derivative κ τ) 0
  · simp [h]
  · apply (le_order_iff_forall h).mpr
    intro i hi
    rw [Residue.laurentDerivative_coeff, coeff_eq_zero_of_lt_order (by omega : i + 1 < τ.order),
      mul_zero]

/-- If the function part of a residue test has order at least `-B`, the full
differential has the same lower bound after multiplying by the basis
coefficient and by `dt/ds`. -/
theorem order_bound_of_test_differential {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (b : E) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (B : ℕ) (hw : -(B : ℤ) ≤ w.order) :
    -(B : ℤ) ≤ (φ b * w * LaurentSeries.derivative κ τ).order := by
  by_cases hb : b = 0
  · simp [hb]
  by_cases hz : w = 0
  · simp [hz]
  by_cases hd : LaurentSeries.derivative κ τ = 0
  · simp [hd]
  have hφ := (map_ne_zero_iff _ φ.injective).mpr hb
  rw [order_mul (mul_ne_zero hφ hz) hd, order_mul hφ hz, order_finite_scalar φ b hb, zero_add]
  exact hw.trans (le_add_of_nonneg_right (derivative_regular τ hτ))

/-- A bounded bivariate relation for a test ratio and the coordinate
eliminants give the pole budget `D * C ^ h` on the completed branch. -/
theorem completed_eliminant_pole_bound {E L σ : Type*} [Field E] [Finite E] [Field L]
    [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    (s : V) (hs : Irreducible s) (ht : algebraMap (Polynomial E) L Polynomial.X ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (w : L) (hw : Q.eval₂ (algebraMap (Polynomial E) L) w = 0) :
    -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (Residue.branchLaurentExpansion p s hs L w).order := by
  obtain ⟨fin, hdeg⟩ := finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC
  let f := Residue.branchLaurentExpansion p s hs L
  let τ := f (algebraMap (Polynomial E) L Polynomial.X)
  let φ := (f.comp (algebraMap (Polynomial E) L)).comp Polynomial.C
  have ev : f.comp (algebraMap (Polynomial E) L) = Polynomial.eval₂RingHom φ τ :=
    Polynomial.ringHom_ext (fun a => (Polynomial.eval₂_C φ τ).symm) (Polynomial.eval₂_X φ τ).symm
  obtain ⟨hpos, hram⟩ := completed_order_le_degree V p s hs ht
  have hz : Q.eval₂ (Polynomial.eval₂RingHom φ τ) (f w) = 0 := by
    rw [← ev, ← Polynomial.hom_eval₂, hw, map_zero]
  have hp := order_bound_of_eliminant φ τ (f w) hpos Q hQ D hD hz
  apply le_trans _ hp
  have ht' : τ.order ≤ (C ^ Fintype.card σ : ℕ) := hram.trans (by exact_mod_cast hdeg)
  push_cast
  simpa only [neg_mul, Nat.cast_pow] using neg_le_neg (mul_le_mul_of_nonneg_left ht' (Int.natCast_nonneg D))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.SignedFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The coefficient query addressed by a bit word is its signed path sum. -/
@[simp] theorem coeff_Pstar {n : ℕ} (x : Fin n → Bool) :
    (Pstar n).coeff (VPVNP.pairedExponent x) = signedCount x :=
  VPVNP.coeff_pairedPolynomial _ _

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleMinor
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial VPVNP.Crossing VPVNP.RankQuery

private theorem exists_full_minor {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : ∃ (rows : Fin M.rank → I) (cols : Fin M.rank → J),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := M.submatrix e f
  have hr : A.rank = M.rank := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis K A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis K A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  exact ⟨e ∘ Set.powersetCard.ofFinEmbEquiv.symm U, f ∘ Set.powersetCard.ofFinEmbEquiv.symm V,
    (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩⟩

private theorem rank_ge_of_minor {K I J : Type*} [Field K] [Fintype J]
    (M : Matrix I J K) {r : ℕ} (rows : Fin r → I) (cols : Fin r → J)
    (hn : (M.submatrix rows cols).det ≠ 0) : r ≤ M.rank := by
  have he := M.rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at he

private theorem exists_max_rank_away {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]
    (M : Matrix I J (Polynomial K)) (S : Set K) (hS : S.Finite) :
    ∃ a ∉ S, ∀ b, (M.map (Polynomial.eval b)).rank ≤ (M.map (Polynomial.eval a)).rank := by
  classical
  let ρ (a : K) := (M.map (Polynomial.eval a)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨a, ha⟩ ↦ ha ▸ (M.map (Polynomial.eval a)).rank_le_card_width⟩
  obtain ⟨a₀, ha₀⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (b : K) : ρ b ≤ ρ a₀ := ha₀ ▸ le_csSup hb (Set.mem_range_self b)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor (M.map (Polynomial.eval a₀))
  let D := (M.submatrix rows cols).det
  have he (a : K) : D.eval a = ((M.map (Polynomial.eval a)).submatrix rows cols).det :=
    (Polynomial.evalRingHom a).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval_zero]
  have hfin := hS.union (Polynomial.finite_setOfPred_isRoot hD)
  obtain ⟨a, ha⟩ := hfin.exists_notMem
  have has : a ∉ S := fun h ↦ ha (Or.inl h)
  have hd : D.eval a ≠ 0 := fun h ↦ ha (Or.inr h)
  refine ⟨a, has, fun b ↦ (hmax b).trans ?_⟩
  exact rank_ge_of_minor _ rows cols ((he a) ▸ hd)

/-- A finite strict rank-jump locus over the generic coefficient field is annihilated by
a nonzero determinant in the original parameter and value indeterminates. -/
theorem rank_jump_eliminant {K L I I' J : Type*} [Field K] [Field L] [Infinite L]
    [Fintype I] [Fintype I'] [Fintype J] (φ : Polynomial K →+* L)
    (M : Matrix I J (Polynomial (Polynomial K))) (N : Matrix I' J (Polynomial (Polynomial K)))
    {e : ℕ} (hw : ∀ i j, (M i j).natDegree ≤ 1)
    (ht : ∀ i j k, ((M i j).coeff k).natDegree ≤ e)
    (hfin : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite) :
    ∃ D : Polynomial (Polynomial K), D ≠ 0 ∧ D.natDegree ≤ Fintype.card J ∧
      (∀ k, (D.coeff k).natDegree ≤ Fintype.card J * e) ∧
      ∀ a : L, (M.map (Polynomial.eval₂RingHom φ a)).rank <
        (N.map (Polynomial.eval₂RingHom φ a)).rank → D.eval₂ φ a = 0 := by
  classical
  let S := {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
    (N.map (Polynomial.eval₂RingHom φ a)).rank}
  let N' := N.map (Polynomial.map φ)
  have hN (a : L) : N'.map (Polynomial.eval a) = N.map (Polynomial.eval₂RingHom φ a) := by
    ext i j
    exact Polynomial.eval_map φ a
  obtain ⟨a, ha, hmax⟩ := exists_max_rank_away N' S hfin
  simp_rw [hN] at hmax
  let A := M.map (Polynomial.eval₂RingHom φ a)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor A
  let T := M.submatrix rows cols
  let D := T.det
  have he (w : L) : D.eval₂ φ w =
      ((M.map (Polynomial.eval₂RingHom φ w)).submatrix rows cols).det :=
    (Polynomial.eval₂RingHom φ w).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval₂_zero]
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · exact (natDegree_det_le T (fun i j ↦ hw (rows i) (cols j))).trans
      (by simpa using A.rank_le_card_width)
  · exact fun k ↦ (coeff_natDegree_det_le T (fun i j ↦ ht (rows i) (cols j)) k).trans
      (Nat.mul_le_mul_right _ A.rank_le_card_width)
  · intro w hw'
    by_contra hn'
    have hle := rank_ge_of_minor (M.map (Polynomial.eval₂RingHom φ w)) rows cols ((he w) ▸ hn')
    exact ha (lt_of_le_of_lt hle (hw'.trans_le (hmax w)))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxRatio
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E σ : Type*} [Field E] [Fintype σ] [DecidableEq σ]

/-- The polynomial determinant specializes to the Jacobian evaluated on the chart. -/
theorem eval_boxJacobian {L : Type*} [Field L] (φ : E →+* L) (z : Option σ → L)
    (g : σ → MvPolynomial (Option σ) E) : eval₂Hom φ z (boxJacobian g) = (chartJacobian φ z g).det := by
  rw [boxJacobian, RingHom.map_det]
  rfl

/-- The Jacobian determinant's total degree is bounded by the sum of the equation degrees. -/
theorem boxJacobian_degree (g : σ → MvPolynomial (Option σ) E) :
    (boxJacobian g).totalDegree ≤ ∑ i, (g i).totalDegree := by
  rw [boxJacobian, Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ i, (g (π i)).totalDegree := Finset.sum_le_sum fun i _ => pderiv_degree _ _
    _ = _ := Equiv.sum_comp π (fun i => (g i).totalDegree)

omit [DecidableEq σ] in
/-- The cleared numerator has at most `H` degrees in each coordinate including time. -/
theorem boxNumerator_degree {H : ℕ} (e : Exponent σ) (he : InBox H e) :
    (boxNumerator (E := E) e).totalDegree ≤ H + Fintype.card σ * H := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
  · rw [totalDegree_X_pow]
    exact Int.toNat_le.mpr he.1.2
  · apply (totalDegree_finsetProd ..).trans
    calc
      _ ≤ ∑ _ : σ, H := Finset.sum_le_sum fun i _ =>
        (totalDegree_X_pow (some i) ((e (some i)).toNat)).le.trans (Int.toNat_le.mpr (he.2 i).2)
      _ = _ := by simp

/-- The time factor adds at most the radius to the Jacobian degree. -/
theorem boxDenominator_degree {H : ℕ} (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ)
    (he : InBox H e) : (boxDenominator g e).totalDegree ≤ H + ∑ i, (g i).totalDegree := by
  apply (totalDegree_mul ..).trans (Nat.add_le_add ?_ (boxJacobian_degree g))
  rw [totalDegree_X_pow]
  exact Int.toNat_le.mpr (neg_le.mp he.1.1)

/-- The cleared quotient has exactly the box monomial divided by the Jacobian as its value. -/
theorem eval_boxRatio {L : Type*} [Field L] (φ : E →+* L) (t : L) (x : σ → L)
    (g : σ → MvPolynomial (Option σ) E) (e : Exponent σ) :
    let v := eval₂Hom φ (fun o => o.elim t x)
    v (boxNumerator e) / v (boxDenominator g e) =
      t ^ (e none) * (∏ i, x i ^ (e (some i)).toNat) / (chartJacobian φ (fun o => o.elim t x) g).det := by
  dsimp only
  simp only [boxNumerator, boxDenominator, map_mul, map_pow, map_prod, eval₂Hom_X',
    Option.elim_none, Option.elim_some, eval_boxJacobian]
  cases e none with
  | ofNat j => simp
  | negSucc j => simp [div_eq_mul_inv]; ac_rfl

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.PerronBounds
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

/-- The multiplier degree allowance obtained by substituting in a Perron
relation fits the paper's bound `H(d,t) = (2d)^(4(t+2))`. -/
theorem perronSimplexBound_le_paper_envelope {d t : ℕ} (hd : 3 ≤ d) :
    2 * (d + 1) * (perronSimplexBound (t + 1) (d + 1) + 1) ^ 2 ≤
      (2 * d) ^ (4 * (t + 2)) := by
  let b := 2 * d
  have hradix : 2 * (d + 2) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hcoef : 2 * (d + 1) ≤ b ^ 2 := by dsimp [b]; nlinarith
  have hpos : 1 ≤ (2 * (d + 2)) ^ (t + 1) := one_le_pow₀ (by omega)
  have hbase : perronSimplexBound (t + 1) (d + 1) + 1 ≤ b ^ (2 * (t + 1) + 1) := calc
    _ ≤ 3 * (2 * (d + 2)) ^ (t + 1) := by
      change 2 * (2 * (d + 2)) ^ (t + 1) + 1 ≤ _
      omega
    _ ≤ b * (b ^ 2) ^ (t + 1) :=
      Nat.mul_le_mul (by dsimp [b]; omega) (Nat.pow_le_pow_left hradix _)
    _ = _ := by rw [← pow_mul, pow_succ]; ac_rfl
  calc
    _ ≤ b ^ 2 * (b ^ (2 * (t + 1) + 1)) ^ 2 :=
      Nat.mul_le_mul hcoef (Nat.pow_le_pow_left hbase _)
    _ = b ^ (4 * (t + 2)) := by rw [← pow_mul, ← pow_add]; congr 1; omega

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.EffectiveNullstellensatz
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RadicalCertificate

open MvPolynomial

/-- Every inconsistent degree-`D` system in `n` variables has a certificate of the
explicit degree used in the paper. The equation count and the characteristic are arbitrary. -/
theorem effective_weakCertificateBound (E I : Type*) [Field E] [IsAlgClosed E] [Fintype I]
    {n D : ℕ} (hD : 3 ≤ D) :
    WeakCertificateBound E I n D ((2 * D) ^ (4 * (n + 2))) := by
  classical
  intro F hF hno
  obtain ⟨Q, hQ, hinj, hint⟩ := LinearNormalization.exists_linear_normalization
    (graphGenerator F) (graphGenerator_adjoin F hno)
  let T : MvPolynomial (Fin (n+1)) E := X 0
  let g : Fin ((n+1)+1) → MvPolynomial (Fin (n+1)) E := Fin.cons T Q
  have hd (j : Fin ((n+1)+1)) : (g j).totalDegree ≤ D+1 :=
    Fin.cases (by simp [g, T]) (fun i => graphGenerator_span_degree F hF (hQ i)) j
  obtain ⟨W, hW, hWdeg, hWzero⟩ := perron_relation g hd
  obtain ⟨U, hmonic, hzero, _, hdeg⟩ := monic_relation_of_relation Q T hinj (hint T) W hW hWzero
  obtain ⟨A, hA, hcert⟩ := graph_monic_certificate F hF Q hQ U (hdeg.trans hWdeg) hmonic hzero
  refine ⟨A, fun i => (hA i).trans ?_, hcert⟩
  apply le_trans _ (perronSimplexBound_le_paper_envelope hD)
  let B := perronSimplexBound (n + 1) (D + 1)
  change (D + 1) * B ≤ 2 * (D + 1) * (B + 1)^2
  exact Nat.mul_le_mul (by omega) (by nlinarith only [Nat.zero_le (B*B)])

end RadicalCertificate

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchSpecializationParse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP BranchSpecialization

/-- Every entry of the universal coefficient map has parameter degree at most
twice the output degree minus one. -/
theorem table_degree_le (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    (table V k s e).totalDegree ≤ 2 * k + 1 :=
  coordinate_degree (Fin.last k) (0 : State V s) e.val

end ParseTable

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleEliminant
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.CertificateReduction

private theorem row_notMem_iff_rank {L I J : Type*} [Field L] [Fintype I] [Fintype J]
    (M : Matrix I J L) (v : J → L) :
    v ∉ Submodule.span L (Set.range M.row) ↔
      M.rank < Matrix.rank (Option.elim' v M : Matrix (Option I) J L) := by
  let N : Matrix (Option I) J L := Option.elim' v M
  have he : Set.range N.row = insert v (Set.range M.row) := by
    ext a
    constructor
    · rintro ⟨(_ | i), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  change _ ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, he]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert ..)) fun eq ↦ hv ?_
    rw [eq]
    exact Submodule.subset_span (Set.mem_insert ..)
  · intro hr hv
    rw [Submodule.span_insert_eq_span hv] at hr
    exact hr.false

/-- Existence of a generic root at `w` is exactly a rank jump of the matrix augmented by
the coefficient vector of one. -/
private theorem fiber_iff_rank_jump {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (w : L) :
    let H := (2 * d) ^ (4 * (h + 2))
    let M := macaulayMatrix G H (H + d)
    let v := coefficientRow (H + d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
    let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d))
        (Polynomial (Polynomial K)) := Option.elim' v M
    (∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) ↔
      (M.map (Polynomial.eval₂RingHom φ w)).rank < (N.map (Polynomial.eval₂RingHom φ w)).rank := by
  dsimp only
  let H := (2 * d) ^ (4 * (h + 2))
  let ρ := Polynomial.eval₂RingHom φ w
  let F := fun i ↦ map ρ (G i)
  let M := macaulayMatrix F H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) L)
  let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d)) L := Option.elim' v M
  have hm := macaulayMatrix_map ρ G H (H+d)
  have hn : Matrix.map (Option.elim' (coefficientRow (H+d)
      (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))) (macaulayMatrix G H (H+d))
      : Matrix _ _ _) ρ = N := by
    ext (i | i) j
    · change ρ ((1 : MvPolynomial (Fin h) _).coeff j.val) =
        (1 : MvPolynomial (Fin h) L).coeff j.val
      simp [MvPolynomial.coeff_one, apply_ite]
    · exact congrFun (congrFun hm.symm i) j
  rw [hn, ← hm]
  change _ ↔ M.rank < N.rank
  rw [← row_notMem_iff_rank M v]
  have hdeg (i : I) : (F i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset ρ _)).trans (hx i)
  constructor
  · rintro ⟨x, hx⟩ hmem
    have hv (i : I) : aeval x (F i) = 0 := by
      simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i
    have h := aeval_eq_zero_of_row_mem F hdeg 1 (by simp) hmem x hv
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := commonZero_of_one_notMem (E := L) F H d hdeg hmem
      (effective_weakCertificateBound L _ hd)
    exact ⟨x, fun i ↦ by simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i⟩

/-- A finite target-value image on the generic fiber has an eliminant over the original
coefficient field with singly exponential degree in both the target and the parameter.
The input equations may include the inverse of a denominator as an auxiliary variable. -/
theorem generic_fiber_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (hw : ∀ i μ, ((G i).coeff μ).natDegree ≤ 1)
    (ht : ∀ i μ j, (((G i).coeff μ).coeff j).natDegree ≤ e)
    (hfinite : {w : L | ∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth h d ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth h d * e) ∧
      ∀ (w : L) (x : Fin h → L), (∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) →
        Q.eval₂ φ w = 0 := by
  let H := (2 * d) ^ (4 * (h + 2))
  let M := macaulayMatrix G H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
  let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d))
      (Polynomial (Polynomial K)) := Option.elim' v M
  have hf : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite :=
    hfinite.subset (fun _ h ↦ (fiber_iff_rank_jump φ G hd hx _).mpr h)
  have hm (i j) : (M i j).natDegree ≤ 1 := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [hw]
  have he (i j k) : ((M i j).coeff k).natDegree ≤ e := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [ht]
  obtain ⟨Q, hn, hQ, hQe, hz⟩ := rank_jump_eliminant φ M N hm he hf
  have hcols : Fintype.card (BoundedMonomial h (H+d)) ≤ eliminantWidth h d :=
    card_boundedMonomial_le h (H+d)
  exact ⟨Q, hn, hQ.trans hcols, fun j ↦ (hQe j).trans (Nat.mul_le_mul_right _ hcols),
    fun w x h ↦ hz w ((fiber_iff_rank_jump φ G hd hx w).mp ⟨x, h⟩)⟩

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalSubstitution
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- The live contraction is the evaluation of exactly the polynomial used
for substitution, at the coefficients of the signed universal family. -/
theorem live_eq_eval {K : Type*} [CommRing K]
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (Pstar n)))
        (queryPolynomial K (pairedQuery layout pins)) := by
  rw [eval_queryPolynomial]
  simp [signedContraction, coeffVector, pairedQuery, coeff_map]

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueDiagonalRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype β] [Fintype ι]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]

/-- A matrix equality from the residue construction gives the scalar equation
on any substituted row, in terms of the entry evaluator on that row. -/
theorem pinRow_of_action (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (Ω : Index β σ H → ZMod p)
    (A : MvPolynomial σ E) (z : ZMod p) (i : Index β σ H)
    (ha : (∑ μ ∈ A.support, weights B H q hq g (.id E)
      (Residue.mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h A * Ω h = z * Ω i := by
  have he := congrFun ha i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  have hμ : parameterShift = (fun μ : σ →₀ ℕ => Residue.mixedIndex (polynomialIndex μ)) := by
    funext μ i
    cases i <;> rfl
  simpa only [pinEntry_eq_support_sum, entryWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    hμ] using he

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxPole
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Expansion of the evaluated chart Jacobian determinant agrees with evaluating
that same determinant in the completion. -/
theorem map_chartJacobian_det {E K L σ : Type*} [Field E] [Field K] [Field L]
    [Fintype σ] [DecidableEq σ] (φ : E →+* K) (ρ : K →+* L) (t : K) (x : σ → K)
    (g : σ → MvPolynomial (Option σ) E) :
    ρ (chartJacobian φ (fun i => i.elim t x) g).det =
      (chartJacobian (ρ.comp φ) (fun i => i.elim (ρ t) (ρ ∘ x)) g).det := by
  rw [ρ.map_det]
  congr 1
  ext i j
  change ρ (MvPolynomial.eval₂Hom φ _ _) = MvPolynomial.eval₂Hom _ _ _
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  funext k
  cases k <;> rfl

set_option maxHeartbeats 1000000 in
/-- The pole bound for every concrete differential `b x^α t^j dt/J`
in the finite residue-pin basis, including negative time powers. -/
theorem box_test_pole_bound {E L σ β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ] [DecidableEq σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    [Algebra (ZMod p) E] (s : V) (hs : Irreducible s) (t : Lˣ)
    (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X) (h0 : (t : L) ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C) (g : σ → MvPolynomial (Option σ) E)
    (H D : ℕ) (B : Basis β (ZMod p) E)
    (hQ : ∀ e : {a : Exponent σ // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D) ∧
      Q.eval₂ (algebraMap (Polynomial E) L)
        ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) /
          (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det) = 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun i => i.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β σ H, -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) * (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let ρ := branchLaurentExpansion p s hs L
  let τ := Units.map ρ.toMonoidHom t
  let φ := ρ.comp (algebraMap E L)
  let J := (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det
  have fin := (finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC).1
  have ht₀ := ht ▸ h0
  have hτ : 0 < (ρ (t : L)).order := by
    rw [ht]
    exact (completed_order_le_degree V p s hs ht₀).1
  dsimp only
  intro i
  obtain ⟨Q, hneQ, hD, hw⟩ := hQ i.2
  let w := (t : L) ^ (i.2.val none) * (∏ k, x k ^ (i.2.val (some k)).toNat) / J
  have hp := completed_eliminant_pole_bound V p s hs ht₀ x R hgen hne hroot C hC Q hneQ D hD w hw
  have h := order_bound_of_test_differential φ (B i.1) (ρ (t : L)) (ρ w) hτ _ hp
  rw [evaluate_test]
  change _ ≤ (φ (B i.1) * (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) *
    (LaurentSeries.derivative (IsLocalRing.ResidueField V) (ρ (t : L)) / (chartJacobian φ _ g).det)).order
  have hJ : ρ J = (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det :=
    map_chartJacobian_det (algebraMap E L) ρ (t : L) x g
  rw [← hJ]
  have he : ρ w = (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) / ρ J := by
    simp only [w, map_div₀, map_mul, map_zpow₀, map_prod, map_pow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [he] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, J] using h

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.GeneratorSliceComponents
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Decision Set

variable {E : Type*} [Field E] {I : Type}

attribute [local instance] pointTopologyComponents

/-- An isolated affine point of a zero locus gives a minimal prime above the
actual defining ideal, including when the equations generate a nonradical ideal. -/
theorem point_minimalPrime_of_isolating_polynomial [IsAlgClosed E] [Finite I]
    {J : Ideal (MvPolynomial I E)} {x : I → E} {g : MvPolynomial I E}
    (hx : x ∈ zeroLocus E J) (hg : eval x g ≠ 0)
    (isolates : ∀ y ∈ zeroLocus E J, eval y g ≠ 0 → y = x) :
    vanishingIdeal E {x} ∈ J.minimalPrimes := by
  refine ⟨⟨inferInstance, le_zeroLocus_iff_le_vanishingIdeal.mp (singleton_subset_iff.mpr hx)⟩, ?_⟩
  intro Q hQ hQx
  have : Q.IsPrime := hQ.1
  have hxQ : x ∈ zeroLocus E Q := singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr hQx)
  intro p hp
  have prod : g * p ∈ vanishingIdeal E (zeroLocus E Q) := by
    intro y hy
    rw [aeval_eq_eval, map_mul]
    by_cases h : eval y g = 0
    · rw [h, zero_mul]
    · rw [isolates y (zeroLocus_anti_mono hQ.2 hy) h, show eval x p = 0 from hp x rfl, mul_zero]
  rw [IsPrime.vanishingIdeal_zeroLocus] at prod
  exact (Ideal.IsPrime.mem_or_mem inferInstance prod).resolve_left fun h => hg (hxQ g h)

end Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchNonsingularFiber
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

private theorem finite_difference {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι F) (x : ι → F) :
    ∃ D : ι → MvPolynomial ι F, (∀ y, eval y p - eval x p =
        ∑ j, eval y (D j) * (y j - x j)) ∧ ∀ j, eval x (D j) = eval x (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨D, hD, hd⟩ := hp
    obtain ⟨B, hB, hb⟩ := hq
    refine ⟨D+B, fun y => ?_, fun j => by simp [hd, hb]⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hD, ← hB]
    abel
  | mul_X p i hp =>
    obtain ⟨D, hD, hd⟩ := hp
    refine ⟨fun j => D j * X i + if j = i then C (eval x p) else 0, fun y => ?_, fun j => ?_⟩
    · have hterm (j : ι) :
          eval y (D j * X i + if j = i then C (eval x p) else 0) * (y j - x j) =
          (eval y (D j) * (y j - x j)) * y i +
            (if j = i then eval x p * (y j - x j) else 0) := by
        by_cases hj : j = i <;> simp [hj] <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hD]
      simp
      ring
    · by_cases hj : j = i
      · subst j
        simp [hd, add_comm, mul_comm]
      · simp [hj, hd, mul_comm]

/-- The finite-difference determinant gives a principal open containing exactly the
selected nonsingular root of a square system. -/
theorem nonsingular_root_isolated {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι F) (x : ι → F) (hx : ∀ i, eval x (g i) = 0)
    (hJ : (Matrix.of fun i j => eval x (pderiv j (g i))).det ≠ 0) :
    ∃ P : MvPolynomial ι F, eval x P ≠ 0 ∧
      ∀ y : ι → F, (∀ i, eval y (g i) = 0) → eval y P ≠ 0 → y = x := by
  choose D hD hd using fun i => finite_difference (g i) x
  let M := Matrix.of D
  refine ⟨M.det, ?_, fun y hy hP => ?_⟩
  · rwa [(eval x).map_det, show (eval x).mapMatrix M =
        Matrix.of (fun i j => eval x (pderiv j (g i))) by ext i j; exact hd i j]
  rw [(eval y).map_det] at hP
  have hv : (M.map (eval y)) *ᵥ (y - x) = 0 := by
    funext i
    change (∑ j, eval y (D i j) * (y j - x j)) = 0
    rw [← hD i y, hy, hx, sub_zero]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hP hv)

/-- Over an algebraically closed field the simple zeros of a square system form a finite
set, regardless of the dimension of the locus where the Jacobian vanishes. -/
theorem finite_nonsingular_roots {F : Type*} [Field F] [IsAlgClosed F] {h : ℕ}
    (g : Fin h → MvPolynomial (Fin h) F) :
    {x : Fin h → F | (∀ i, eval x (g i) = 0) ∧
      (Matrix.of fun i j => eval x (pderiv j (g i))).det ≠ 0}.Finite := by
  classical
  let J := Ideal.span (Set.range g)
  have hzero (x : Fin h → F) : x ∈ zeroLocus F J ↔ ∀ i, eval x (g i) = 0 := by
    simp [J, zeroLocus_span, aeval_eq_eval]
  apply Set.Finite.of_injOn (f := fun x : Fin h → F => vanishingIdeal F {x})
    (t := J.minimalPrimes) ?_ ?_ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ J)
  · intro x hx
    obtain ⟨P, hp, hi⟩ := nonsingular_root_isolated g x hx.1 hx.2
    exact Generator.point_minimalPrime_of_isolating_polynomial ((hzero _).2 hx.1) hp
      (fun y hy => hi y ((hzero _).1 hy))
  · intro x _ y _ hxy
    funext j
    have hx : X j - C (x j) ∈ vanishingIdeal F {x} := by
      rw [mem_vanishingIdeal_singleton_iff]; simp
    have hy : X j - C (x j) ∈ vanishingIdeal F {y} := by
      change vanishingIdeal F {x} = vanishingIdeal F {y} at hxy
      rwa [← hxy]
    simpa [mem_vanishingIdeal_singleton_iff, sub_eq_zero, eq_comm] using hy

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchPoleRatioEliminant
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem defined_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  obtain ⟨Q, hQ, hW, ht, he⟩ := generic_fiber_eliminant φ (ratioSystem g A B) (by omega : 3 ≤ d+1)
    (ratioSystem_totalDegree_le g A B hg hA hB) (ratioSystem_Wdegree_le g A B)
    (ratioSystem_tdegree_le g A B hgt hAt hBt) (finite_ratioSystem_parameters_of_domain φ g A B hfin)
  refine ⟨Q, hQ, hW, ht, fun x hx hden => ?_⟩
  obtain ⟨y, hy⟩ := (ratioSystem_solution_iff φ _ g A B).2 ⟨x, hx, hden, rfl⟩
  exact he _ y hy

/-- A bounded eliminant when every point where the ratio is defined is a simple root.
Singular components of the cleared equations can have arbitrary dimension. -/
theorem nonsingular_fiber_ratio_eliminant {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
      (Matrix.of fun i j => eval₂ φ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  apply defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
  apply (finite_nonsingular_roots (fun i => map φ (g i))).subset
  intro x hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [← eval₂_eq_eval_map] using hx.1 i
  · simpa only [pderiv_map, ← eval₂_eq_eval_map] using hsimple x hx.1 hx.2

/-- The equation produced over the geometric fiber holds in the arithmetic function
field itself, by injectivity of its embedding in the algebraic closure. -/
theorem nonsingular_fiber_ratio_eliminant_over_field {K L : Type*} [Field K] [Field L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
      ∀ x : Fin h → AlgebraicClosure L, (∀ i, eval₂ ψ x (g i) = 0) → eval₂ ψ x B ≠ 0 →
        (Matrix.of fun i j => eval₂ ψ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  let incl := algebraMap L (AlgebraicClosure L)
  obtain ⟨Q, hQ, hW, ht, hr⟩ := nonsingular_fiber_ratio_eliminant (incl.comp φ)
    g A B hd hg hA hB hgt hAt hBt hsimple
  refine ⟨Q, hQ, hW, ht, fun x hx hb => incl.injective ?_⟩
  have he (p : MvPolynomial (Fin h) (Polynomial K)) :
      eval₂ (incl.comp φ) (incl ∘ x) p = incl (eval₂ φ x p) :=
    (eval₂_comp_left incl φ x p).symm
  have hr' := hr (incl ∘ x) (fun i => (he _).trans ((congrArg incl (hx i)).trans (map_zero _)))
    (by rw [he]; exact (map_ne_zero_iff _ incl.injective).2 hb)
  rwa [Polynomial.hom_eval₂, map_div₀, ← he, ← he, map_zero]

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchParseFamily
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP ParseTable BranchSpecialization

/-- Numbering the parameters and casting the coefficients preserves the parse-degree bound. -/
theorem numberedTable_degree (K : Type*) [Field K] (v k s : ℕ) (ν : DegreeMonomial (Fin v) (k+1)) :
    (numberedTable K v k s ν).totalDegree ≤ 2*k+1 :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset _ _)).trans (table_degree_le _ _ _ _))

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueNumberedQuery
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- Numbering both the queried degree monomial and the signed polynomial preserves
the coefficient value at every physical query. -/
theorem numbered_live_eq_eval {n : ℕ} {K : Type*} [CommRing K] (e : Fin n × Bool ≃ Fin (2*n))
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (rename e (Pstar n))))
        (queryPolynomial K (fun l r => numberedMonomial e (pairedQuery layout pins l r))) := by
  rw [live_eq_eval, eval_queryPolynomial, eval_queryPolynomial, map_rename]
  congr 1
  funext l
  apply Finset.prod_congr rfl
  intro r _
  exact (coeff_rename_mapDomain e e.injective _ _).symm

/-- The degree budget of the substituted row comes from one bounded-degree table
coordinate per live processor, independently of the number of shared wire assignments. -/
theorem numberedSubstituted_degree (E : Type*) [Field E] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (layout : Proc → Fin (k+1) → InputSlot Pin Wire)
    (pins : Pin → Bool) : (numberedSubstituted E k s e layout pins).totalDegree ≤
      Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun proc _ => numberedTable_degree E _ k s (numberedMonomial e (pairedQuery layout pins links proc)))

variable {β ι E κ : Type*} [Field E] [Field κ] [Fintype β] [Fintype ι]

/-- The exact pin row evaluated on the numbered system whose closure is used in §9. -/
theorem numbered_signed_pinRow (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E]
    [Algebra (ZMod p) κ] (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (φ : E →+* LaurentSeries κ) (v : Fin (parameterCount (2*(k+1)) k s) → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (Ω : Index β (Fin (parameterCount (2*(k+1)) k s)) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (Fin (parameterCount (2*(k+1)) k s)) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order)
    (hc : ∀ a, (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a))
    (i : Index β (Fin (parameterCount (2*(k+1)) k s)) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (numberedSubstituted E k s e layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  let Q := queryPolynomial (ZMod p) (fun l r => numberedMonomial e (pairedQuery layout pins l r))
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v (numberedTable E _ k s) c hy hc Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) (numberedTable E _ k s) Q =
      numberedSubstituted E k s e layout pins := substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from
    (numbered_live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _
    ((numberedSubstituted_degree E k s e layout pins).trans hL) _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchFieldEmbedding
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A valuation ring contains the image of every element of a finite constant field. -/
theorem finite_constants_regular {E L : Type*} [Field E] [Finite E] [Field L]
    (f : E →+* L) (V : ValuationSubring L) (a : E) : f a ∈ V := by
  let := f.toAlgebra
  exact (V.valuation_le_one_iff _).mp (FiniteField.valuation_algebraMap_le_one V.valuation a)

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxEliminants
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E L : Type*} [Field E] [Field L] {h : ℕ}

private theorem chart_ratio_eliminant (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (A U : MvPolynomial (Option (Fin h)) E)
    (d : ℕ) (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : (U * boxJacobian g).totalDegree ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hden : eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (U * boxJacobian g) ≠ 0) :
    let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x)
    ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (v A / v (U * boxJacobian g)) = 0 := by
  let T := optionEquivRight E (Fin h)
  let B := U * boxJacobian g
  let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
  have simple (y : Fin h → AlgebraicClosure L) (hy : eval₂ ψ y (T B) ≠ 0) :
      (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))).det ≠ 0 := by
    let v := eval₂Hom (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y)
    have hden' : v (U * boxJacobian g) ≠ 0 :=
      fun hz => hy ((eval_parameter_coefficients ψ y B).trans hz)
    rw [map_mul, eval_boxJacobian] at hden'
    have e : (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))) =
        chartJacobian (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y) g := by
      ext i j
      rw [Matrix.of_apply, parameter_pderiv, eval_parameter_coefficients]
      rfl
    rw [e]
    exact right_ne_zero_of_mul hden'
  obtain ⟨Q, hQ, hW, hD, ha⟩ := nonsingular_fiber_ratio_eliminant_over_field φ (fun i => T (g i))
    (T A) (T B) hd (fun i => (parameter_totalDegree_le _).trans (hg i))
    ((parameter_totalDegree_le A).trans hA) ((parameter_totalDegree_le B).trans hB)
    (fun i m => (parameter_coeff_natDegree_le _ m).trans (hg i))
    (fun m => (parameter_coeff_natDegree_le A m).trans hA)
    (fun m => (parameter_coeff_natDegree_le B m).trans hB) (fun y _ => simple y)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  have hAx := ha x (fun i => (eval_parameter_coefficients φ x (g i)).trans (hx i))
    (fun e => hden ((eval_parameter_coefficients φ x B).symm.trans e))
  rwa [eval_parameter_coefficients φ x A, eval_parameter_coefficients φ x B] at hAx

/-- The affine coordinates of a nonsingular solution satisfy bivariate
eliminants with bounded degrees in both the coordinate and the parameter. -/
theorem chart_coordinate_eliminants (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (d : ℕ) (hd : 2 ≤ d)
    (hS : (∑ j, (g j).totalDegree) + 1 ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hJ : eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (boxJacobian g) ≠ 0) :
    ∀ i : Fin h, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (x i) = 0 := by
  intro i
  let A := X (some i) * boxJacobian g
  have hg (j) : (g j).totalDegree ≤ d := (Finset.single_le_sum
    (fun l _ => Nat.zero_le (g l).totalDegree) (Finset.mem_univ j)).trans (Nat.le_succ _ |>.trans hS)
  have hA : A.totalDegree ≤ d := (totalDegree_mul ..).trans (by
    rw [totalDegree_X, Nat.add_comm]
    exact (Nat.add_le_add_right (boxJacobian_degree g) 1).trans hS)
  have hB : (1 * boxJacobian g).totalDegree ≤ d := by
    simpa using (boxJacobian_degree g).trans (Nat.le_succ _ |>.trans hS)
  obtain ⟨Q, hQ, hW, hD, hr⟩ := chart_ratio_eliminant φ g A 1 d hd hg hA hB x hx (by simpa using hJ)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  rwa [one_mul, show A = X (some i) * boxJacobian g from rfl, map_mul, eval₂Hom_X',
    Option.elim_some, mul_div_cancel_right₀ _ hJ] at hr

/-- Coordinate and ratio eliminants at one actual simple root, over the coefficient
field of the equations. Both degree bounds are independent of the chosen root. -/
theorem chart_box_eliminants (φ : Polynomial E →+* L) (t : Lˣ) (ht : φ Polynomial.X = t)
    (x : Fin h → L) (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det ≠ 0) :
    let S := ∑ i, (g i).totalDegree
    let d := boxEliminantInputDegree h H S
    let C := eliminantWidth (h+1) (d+1)
    let J := (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det
    (∀ i : Fin h, ∃ R : Polynomial (Polynomial E), R ≠ 0 ∧ R.natDegree ≤ C ∧ R.eval₂ φ (x i) = 0) ∧
    (∀ e : {a : Exponent (Fin h) // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ C*d) ∧
      Q.eval₂ φ ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) / J) = 0) := by
  let S := ∑ i, (g i).totalDegree
  let d := boxEliminantInputDegree h H S
  let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x)
  have hd : 2 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hS : S + 1 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hg (i) : (g i).totalDegree ≤ d := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (g j).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ S |>.trans hS)
  have hx' : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0 :=
    ht ▸ hx
  have hjv : v (boxJacobian g) ≠ 0 := by
    change eval₂Hom _ _ (boxJacobian g) ≠ 0
    rw [eval_boxJacobian]
    exact hJ
  dsimp only
  constructor
  · intro i
    obtain ⟨Q, hQ, hW, _, hr⟩ := chart_coordinate_eliminants φ g d hd hS x hx' (ht ▸ hjv) i
    exact ⟨Q, hQ, hW, hr⟩
  · intro e
    let U : MvPolynomial (Option (Fin h)) E := X none ^ (-(e.val none)).toNat
    have hA : (boxNumerator (E := E) e.val).totalDegree ≤ d :=
      (boxNumerator_degree _ e.property).trans (by simp only [Fintype.card_fin]; dsimp [d, boxEliminantInputDegree]; omega)
    have hB : (U * boxJacobian g).totalDegree ≤ d := (boxDenominator_degree _ _ e.property).trans (by
      dsimp [d, boxEliminantInputDegree, S]; omega)
    obtain ⟨Q, hQ, _, hD, hr⟩ := chart_ratio_eliminant φ g (boxNumerator e.val) U d hd hg hA hB x hx'
      (by rw [ht, map_mul]; apply mul_ne_zero _ hjv; simp [U])
    refine ⟨Q, hQ, fun k _ => hD k, ?_⟩
    rw [ht] at hr
    exact (eval_boxRatio (φ.comp Polynomial.C) (t : L) x g e.val) ▸ hr

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveBoxOrder
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- At a nonsingular root of the given chart system, all box tests times `dt/J`
have order bounded below by the explicit budget. The estimate applies in the
DVR completion used for the residue and permits poles of the individual coordinates. -/
theorem nonsingular_box_test_order {E L β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [IsScalarTower E (Polynomial E) L]
    [Algebra (FractionRing (Polynomial E)) L] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime] [CharP V p]
    [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)] [Algebra (ZMod p) E]
    (s : V) (hs : Irreducible s) (t : Lˣ) (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X)
    (h0 : (t : L) ∈ V.nonunits) {h : ℕ} (x : Fin h → L)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ) (B : Basis β (ZMod p) E)
    (hx : ∀ i, MvPolynomial.eval₂Hom (algebraMap E L) (fun j => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E L) (fun j => j.elim (t : L) x) g).det ≠ 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β (Fin h) H, -((chartBoxPoleBudget h H (∑ j, (g j).totalDegree) : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) *
        (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let φ₀ := algebraMap (Polynomial E) L
  let d := boxEliminantInputDegree h H (∑ j, (g j).totalDegree)
  let C := eliminantWidth (h+1) (d+1)
  have hφ : φ₀.comp Polynomial.C = algebraMap E L := (IsScalarTower.algebraMap_eq E (Polynomial E) L).symm
  obtain ⟨hRs, hQ⟩ := chart_box_eliminants φ₀ t ht.symm x g H (hφ ▸ hx) (hφ ▸ hJ)
  choose R hne hC hr using hRs
  have root (i) : Polynomial.aeval (x i)
      ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq (Polynomial E) (FractionRing (Polynomial E)) L]
    exact hr i
  have hp := box_test_pole_bound V p s hs t ht h0 x R hgen hne root C hC g H (C*d) B (hφ ▸ hQ)
  simpa only [Fintype.card_fin, chartBoxPoleBudget, d, C] using hp

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResiduePinsQuantitative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Residue.JetRing Branch Module Matrix IsLocalRing
open scoped Matrix BigOperators Classical

variable {E K β : Type*} [Field E] [Fintype E] [Field K] [Fintype β]
  [Algebra E K] [Algebra (Polynomial E) K] [IsScalarTower E (Polynomial E) K]
  [Algebra (FractionRing (Polynomial E)) K] [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)] [CharP E p] [Algebra (ZMod p) E]

attribute [local instance] chartResidueAlgebra

/-- Lemma 10.1's explicit index dimension and bounded, uniformly chosen extraction
power on the branch from Proposition 9.2. The vector is nonzero and every regular
polynomial of degree at most L acts by its prime-field residue. -/
theorem quantitative_residue_pins (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    {h : ℕ} (x : Fin h → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin h → MvPolynomial (Option (Fin h)) E)
    (hg : ∀ i, MvPolynomial.eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) :
    let ρ := branchLaurentExpansion p π hπ K
    let φ := ρ.comp (algebraMap E K)
    let v := ρ ∘ x
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) v) g).det
    let η₀ := LaurentSeries.derivative (ResidueField V) (τ : LaurentSeries _) / J
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let Ω := pin B H (testFunctional p φ v τ η₀)
    Fintype.card (Index β (Fin h) H) = Module.finrank (ZMod p) E * (H+1)^h * (2*H+1) ∧
    ∃ u > 0, chartBoxPoleBudget h H S < p ^ u ∧
      p ^ u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ A : MvPolynomial (Fin h) E, A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ v A).order →
        (MvPolynomial.eval₂ φ v A).coeff 0 = algebraMap (ZMod p) (ResidueField V) z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  intro ρ φ v τ J η₀ S H Ω
  constructor
  · simpa only [Fintype.card_fin] using (pin_dimension (σ := Fin h) B H)
  have hgen' : IntermediateField.adjoin E (insert (t : K) (Set.range x)) = ⊤ := by
    rw [ht]; exact parameter_adjoin_eq_top x hgen
  let r : V := ⟨(t : K), V.nonunits_subset h0⟩
  have hr : r ≠ 0 := fun hz => t.ne_zero (congrArg Subtype.val hz)
  have ht' : 0 < (ρ (t : K)).order :=
    positive_order_at_zero p π hπ r hr ((residue_eq_zero_iff r).mpr (V.coe_mem_nonunits_iff.mp h0))
  have hg' (i : Fin h) : MvPolynomial.eval₂Hom φ (fun j => j.elim (τ : LaurentSeries _) v) (g i) = 0 := by
    have eq := congrArg ρ (hg i)
    rw [MvPolynomial.map_eval₂Hom, map_zero] at eq
    have hy : (fun j : Option (Fin h) => j.elim (τ : LaurentSeries _) v) =
        (fun j => ρ (j.elim (t : K) x)) := by funext j; cases j <;> rfl
    rw [hy]
    exact eq
  have hJ' : J ≠ 0 := by
    have eq : ρ (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det = J :=
      map_chartJacobian_det (algebraMap E K) ρ (t : K) x g
    rw [← eq]
    exact (map_ne_zero_iff _ ρ.injective).mpr hJ
  exact branch_residue_pins p π hπ x t hgen' B L (chartBoxPoleBudget h H S) g ht' hg' hJ'
    (nonsingular_box_test_order V p π hπ t ht h0 x hgen g H B hg hJ)

end ResiduePins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.BranchCurveEvaluation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Residue.JetRing

variable {K L σ : Type*} [Field K] [Field L]

/-- The generic row is the coefficient embedding of the equation with its
distinguished variable transferred to the univariate coefficient ring. -/
theorem genericRow_parameter (p : MvPolynomial (Option σ) K) :
    genericRow p = map (algebraMap (Polynomial K) (DeformationField K)) (optionEquivRight K σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [genericRow, eval₂Hom_C, RingHom.comp_apply, optionEquivRight_C, map_C]
    exact congrArg C (IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K) c)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases j <;> simp only [genericRow, eval₂Hom_X', optionEquivRight_X_none,
      optionEquivRight_X_some, Option.elim_some, Option.elim_none, map_X, map_C]

/-- Evaluating a generic row in any extension of the rational parameter field
agrees with ordinary evaluation of the full affine equation. -/
theorem genericRow_eval [Algebra (DeformationField K) L] (x : σ → L) (p : MvPolynomial (Option σ) K) :
    let φ := (algebraMap (DeformationField K) L).comp (algebraMap (Polynomial K) (DeformationField K))
    aeval x (genericRow p) = eval₂Hom (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) p := by
  intro φ
  rw [genericRow_parameter, aeval_def, eval₂_map]
  exact eval_parameter_coefficients φ x p

/-- The chart parameter and original affine parameters satisfy the equations
with invertible Jacobian in the function field of the constructed branch. -/
theorem branch_affine_equations {h : ℕ} {I : Type*} {Y : I → MvPolynomial (Fin h) K}
    {c : I → K} {g : Fin h → MvPolynomial (Option (Fin h)) K}
    (B : GeometricBranch Y c (fun i => genericRow (g i))) :
    let φ := (algebraMap (DeformationField K) B.L).comp (algebraMap (Polynomial K) (DeformationField K))
    let v := eval₂Hom (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x)
    (∀ i, v (g i) = 0) ∧ v (boxJacobian g) ≠ 0 := by
  intro φ v
  have ev (p : MvPolynomial (Option (Fin h)) K) : aeval B.x (genericRow p) = v p :=
    genericRow_eval B.x p
  refine ⟨fun i => (ev _).symm.trans (B.root i), ?_⟩
  change eval₂Hom _ _ (boxJacobian g) ≠ 0
  rw [eval_boxJacobian]
  have mat : chartJacobian (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x) g =
      Matrix.of fun i j => aeval B.x (pderiv j (genericRow (g i))) := by
    ext i j
    change v (pderiv (some j) (g i)) = aeval B.x (pderiv j (genericRow (g i)))
    rw [← ev, genericRow_parameter, genericRow_parameter, pderiv_map, parameter_pderiv]
  rw [mat]
  exact B.jacobian

end Branch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueSignedBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResidueBox ResiduePins Residue.JetRing Branch Module MvPolynomial IsLocalRing
open scoped Classical BigOperators

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

attribute [local instance] residueScalars

/-- Quantitative residue action on the signed physical contraction, using the actual
finite-field chart equations and the original regularity/nonunit conditions at the place. -/
theorem signed_branch_rows (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    ∃ u > 0, p^u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧
      ∃ Ω : Index β (Fin h) H → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : Index β (Fin h) H),
        ∑ j, pinEntry (entryWeight p B H (p^u) (pow_pos (Fact.out : p.Prime).pos u) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  intro h S H
  let ρ := branchLaurentExpansion p π hπ K
  let φ := ρ.comp (algebraMap E K)
  let v := ρ ∘ x
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  have hout (a) : 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order ∧
      (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 = algebraMap (ZMod p) (ResidueField V) (c a) := by
    have ha := completed_prime_output V p π hπ (c a) (hy a) (hc a)
    have hm := map_eval₂Hom (algebraMap E K) x ρ (numberedTable E _ k s a)
    change 0 ≤ (ρ (eval₂Hom (algebraMap E K) x _)).order ∧
      (ρ (eval₂Hom (algebraMap E K) x _)).coeff 0 = _ at ha
    rw [hm] at ha
    exact ha
  obtain ⟨_, u, hu, _, hbound, hfix, hΩ, ha⟩ := quantitative_residue_pins V p π hπ t ht h0 x hgen g hg hJ B L
  refine ⟨u, hu, hbound, hfix, _, hΩ, ?_⟩
  intro layout pins i
  exact numbered_signed_pinRow p k s e φ v B H L (p^u) (pow_pos (Fact.out : p.Prime).pos u)
    g _ ha layout pins hL (fun a => (hout a).1) (fun a => (hout a).2) i

end Diagonal

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.ResidueGeometricBranch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResidueBox ResiduePins Residue.JetRing Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a nonzero pin acting on every signed row. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_rows (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ Ω : I → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : I),
        ∑ j, pinEntry (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  let F := DeformationField E
  let K := branch.L
  let V := branch.place
  let ψ := (algebraMap F K).comp (algebraMap (Polynomial E) F)
  let : Algebra (Polynomial E) K := ψ.toAlgebra
  let : IsScalarTower (Polynomial E) F K := .of_algebraMap_eq fun _ => rfl
  have he : ψ.comp Polynomial.C = algebraMap E K := by
    apply RingHom.ext
    intro a
    change algebraMap F K (algebraMap (Polynomial E) F (algebraMap E (Polynomial E) a)) = _
    rw [← IsScalarTower.algebraMap_apply E (Polynomial E) F, ← IsScalarTower.algebraMap_apply E F K]
  let : IsScalarTower E (Polynomial E) K := .of_algebraMap_eq fun a => (RingHom.congr_fun he a).symm
  let : CharP K p := charP_of_injective_ringHom (algebraMap E K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : IsDiscreteValuationRing V := branch.discrete
  let coeff : E →+* V := (algebraMap E K).codRestrict V.toSubring
    (finite_constants_regular (algebraMap E K) V)
  let : CharP V p := charP_of_injective_ringHom coeff.injective p
  let : CharP (ResidueField V) p := charP_of_injective_ringHom ((residue V).comp coeff).injective p
  let : Finite (ResidueField V) := inferInstanceAs (Finite (ResidueField branch.place))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hψ : Function.Injective ψ := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  let t : Kˣ := Units.mk0 (ψ Polynomial.X) ((map_ne_zero_iff ψ hψ).mpr Polynomial.X_ne_zero)
  obtain ⟨hg,hJ⟩ := branch_affine_equations branch
  change ∀ i, eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (g i) = 0 at hg
  change eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (boxJacobian g) ≠ 0 at hJ
  rw [he] at hg hJ
  rw [eval_boxJacobian] at hJ
  apply signed_branch_rows V p π hπ t rfl branch.parameter_zero k s e
    branch.x branch.generates g hg hJ B L hL
  · exact fun i => (branch.outputs i).1
  · intro i
    have hc := (branch.outputs i).2
    change eval₂ (algebraMap E K) branch.x (numberedTable E _ k s i) -
      algebraMap E K ((Int.castRingHom E) ((rename e (Pstar (k+1))).coeff i.val)) ∈ V.nonunits at hc
    have hh (z : ℤ) : algebraMap E K (Int.castRingHom E z) =
        algebraMap (ZMod p) K (Int.castRingHom (ZMod p) z) := RingHom.congr_fun
      (Subsingleton.elim ((algebraMap E K).comp (Int.castRingHom E))
        ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)))) z
    simpa only [coeffVector, coeff_map, hh] using hc

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a distinguished nonzero pin. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_excludes_unit_evaluator (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    geometric_branch_rows (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI

end

theorem solution.{endpointU0, endpointU1, endpointU2, endpointU3, endpointU4, endpointU5} : type_of% @OAI.Computability.BorderVNP.Diagonal.geometric_branch_excludes_unit_evaluator.{endpointU0, endpointU1, endpointU2, endpointU3, endpointU4, endpointU5} := @OAI.Computability.BorderVNP.Diagonal.geometric_branch_excludes_unit_evaluator.{endpointU0, endpointU1, endpointU2, endpointU3, endpointU4, endpointU5}
