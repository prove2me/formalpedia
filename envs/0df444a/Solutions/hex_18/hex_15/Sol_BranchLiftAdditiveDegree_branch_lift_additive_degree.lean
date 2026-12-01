-- Prove2me | solution 1 for BranchLiftAdditiveDegree.branch_lift_additive_degree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T20:52:15.401245+00:00
-- url     : https://prove2.me/submissions/ad008ec2-5a33-4017-b6e1-1b097b5fdcd7

import Definitions.hex_2e.hex_7e.Def_BranchLiftAdditiveDegree
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace BranchLiftAdditiveDegree
noncomputable section

/-- Partition-of-unity selector for an assignment to exactly the fixed variables. -/
def fixedSelector {n : ℕ} (fixed : Finset (Fin n)) (a : fixed → Bool) : Poly n :=
  ∏ i : fixed, if a i then MvPolynomial.X i.val else 1 + MvPolynomial.X i.val

theorem fixedSelector_sum_one {n : ℕ} (fixed : Finset (Fin n)) :
    (∑ a : fixed → Bool, fixedSelector fixed a) = 1 := by
  classical
  unfold fixedSelector
  let f : fixed → Bool → Poly n :=
    fun i b => if b then MvPolynomial.X i.val else 1 + MvPolynomial.X i.val
  change (∑ a : fixed → Bool, ∏ i : fixed, f i (a i)) = 1
  rw [← Fintype.prod_sum f]
  apply Finset.prod_eq_one
  intro i _
  rw [Fintype.sum_bool]
  dsimp only [f]
  have h : (MvPolynomial.X i.val : Poly n) + MvPolynomial.X i.val = 0 :=
    ZModModule.add_self _
  calc
    MvPolynomial.X i.val + (1 + MvPolynomial.X i.val) =
        1 + (MvPolynomial.X i.val + MvPolynomial.X i.val) := by ac_rfl
    _ = 1 := by rw [h]; simp

theorem fixedSelector_degree_bound {n : ℕ} (fixed : Finset (Fin n))
    (a : fixed → Bool) : (fixedSelector fixed a).totalDegree ≤ fixed.card := by
  classical
  unfold fixedSelector
  calc
    _ ≤ ∑ i : fixed,
        (if a i then MvPolynomial.X i.val else 1 + MvPolynomial.X i.val : Poly n).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : fixed, 1 := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs
      · simp
      · exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    _ = fixed.card := by simp

#print axioms fixedSelector_sum_one
#print axioms fixedSelector_degree_bound
end
end BranchLiftAdditiveDegree
namespace BranchLiftAdditiveDegree
noncomputable section

lemma lifted_at_placeholder {n m : ℕ} (e : Fin n →₀ ℕ) (p : Fin m ⊕ Fin n) :
    (e.mapDomain (Sum.inl : Fin n → CertVar n m)) (Sum.inr p) = 0 := by
  apply Finsupp.mapDomain_notin_range
  intro h
  obtain ⟨i, hi⟩ := h
  cases hi

lemma coefficient_at_clause_slot {n m : ℕ} (q : Fin m → Poly n) (r : Fin n → Poly n)
    (j : Fin m) (e : Fin n →₀ ℕ) :
    MvPolynomial.coeff
      (e.mapDomain (Sum.inl : Fin n → CertVar n m) +
        Finsupp.single (Sum.inr (Sum.inl j)) 1)
      (linearCertificate q r) = MvPolynomial.coeff e (q j) := by
  classical
  let E : CertVar n m →₀ ℕ := e.mapDomain Sum.inl + Finsupp.single (Sum.inr (Sum.inl j)) 1
  change MvPolynomial.coeff E (linearCertificate q r) = _
  have hE (p : Fin m ⊕ Fin n) (hp : p ≠ Sum.inl j) : E (Sum.inr p) = 0 := by
    simp [E, Finsupp.add_apply, lifted_at_placeholder, Finsupp.single_apply, hp]
  unfold linearCertificate
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have hq : (∑ j' : Fin m,
      MvPolynomial.coeff E (MvPolynomial.rename (fun i => Sum.inl i) (q j') *
        MvPolynomial.X (Sum.inr (Sum.inl j')))) = MvPolynomial.coeff e (q j) := by
    rw [Finset.sum_eq_single j]
    · dsimp [E]
      rw [MvPolynomial.coeff_mul_X]
      exact MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective (q j) e
    · intro j' hj' hne
      rw [MvPolynomial.coeff_mul_X']
      have hz : E (Sum.inr (Sum.inl j')) = 0 := hE _ (by simpa using hne)
      simp [Finsupp.mem_support_iff, hz]
    · simp
  have hr : (∑ i : Fin n,
      MvPolynomial.coeff E (MvPolynomial.rename (fun j => Sum.inl j) (r i) *
        MvPolynomial.X (Sum.inr (Sum.inr i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPolynomial.coeff_mul_X']
    have hz : E (Sum.inr (Sum.inr i)) = 0 := hE _ (by simp)
    simp [Finsupp.mem_support_iff, hz]
  rw [hq, hr, add_zero]

lemma lifted_exponent_total {n m : ℕ} (e : Fin n →₀ ℕ) (p : Fin m ⊕ Fin n) :
    ((e.mapDomain (Sum.inl : Fin n → CertVar n m)) +
      Finsupp.single (Sum.inr p) 1).sum (fun _ k => k) =
        e.sum (fun _ k => k) + 1 := by
  classical
  rw [Finsupp.sum_add_index]
  · rw [Finsupp.sum_mapDomain_index]
    · simp
    · simp
    · simp
  · simp
  · simp

theorem clause_monomial_degree_le {n m : ℕ} (q : Fin m → Poly n)
    (r : Fin n → Poly n) (j : Fin m) (e : Fin n →₀ ℕ) (he : e ∈ (q j).support) :
    e.sum (fun _ k => k) + 1 ≤ (linearCertificate q r).totalDegree := by
  let E := e.mapDomain (Sum.inl : Fin n → CertVar n m) +
    Finsupp.single (Sum.inr (Sum.inl j)) 1
  have hc := coefficient_at_clause_slot q r j e
  have he' : E ∈ (linearCertificate q r).support := by
    apply MvPolynomial.mem_support_iff.mpr
    change MvPolynomial.coeff E _ ≠ 0
    rw [hc]
    exact MvPolynomial.mem_support_iff.mp he
  have hb := MvPolynomial.le_totalDegree he'
  change E.sum (fun _ k => k) ≤ _ at hb
  rw [lifted_exponent_total] at hb
  exact hb

theorem clause_coefficient_degree_le {n m : ℕ} (q : Fin m → Poly n)
    (r : Fin n → Poly n) (j : Fin m) (hnonzero : q j ≠ 0) :
    (q j).totalDegree + 1 ≤ (linearCertificate q r).totalDegree := by
  classical
  have hsupport : (q j).support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    apply hnonzero
    exact MvPolynomial.support_eq_empty.mp h
  obtain ⟨e₀, he₀⟩ := hsupport
  have hpos : 1 ≤ (linearCertificate q r).totalDegree := by
    have h := clause_monomial_degree_le q r j e₀ he₀
    omega
  have hdegree : (q j).totalDegree ≤ (linearCertificate q r).totalDegree - 1 := by
    change (q j).support.sup (fun e => e.sum (fun _ k => k)) ≤
      (linearCertificate q r).totalDegree - 1
    apply Finset.sup_le
    intro e he
    have h := clause_monomial_degree_le q r j e he
    omega
  omega

lemma coefficient_at_boolean_slot {n m : ℕ} (q : Fin m → Poly n) (r : Fin n → Poly n)
    (i : Fin n) (e : Fin n →₀ ℕ) :
    MvPolynomial.coeff
      (e.mapDomain (Sum.inl : Fin n → CertVar n m) +
        Finsupp.single (Sum.inr (Sum.inr i)) 1)
      (linearCertificate q r) = MvPolynomial.coeff e (r i) := by
  classical
  let E : CertVar n m →₀ ℕ := e.mapDomain Sum.inl + Finsupp.single (Sum.inr (Sum.inr i)) 1
  change MvPolynomial.coeff E (linearCertificate q r) = _
  have hE (p : Fin m ⊕ Fin n) (hp : p ≠ Sum.inr i) : E (Sum.inr p) = 0 := by
    simp [E, Finsupp.add_apply, lifted_at_placeholder, hp]
  unfold linearCertificate
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  have hq : (∑ j : Fin m,
      MvPolynomial.coeff E (MvPolynomial.rename (fun k => Sum.inl k) (q j) *
        MvPolynomial.X (Sum.inr (Sum.inl j)))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [MvPolynomial.coeff_mul_X']
    have hz : E (Sum.inr (Sum.inl j)) = 0 := hE _ (by simp)
    simp [Finsupp.mem_support_iff, hz]
  have hr : (∑ i' : Fin n,
      MvPolynomial.coeff E (MvPolynomial.rename (fun k => Sum.inl k) (r i') *
        MvPolynomial.X (Sum.inr (Sum.inr i')))) = MvPolynomial.coeff e (r i) := by
    rw [Finset.sum_eq_single i]
    · dsimp [E]
      rw [MvPolynomial.coeff_mul_X]
      exact MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective (r i) e
    · intro i' hi' hne
      rw [MvPolynomial.coeff_mul_X']
      have hz : E (Sum.inr (Sum.inr i')) = 0 := hE _ (by simpa using hne)
      simp [Finsupp.mem_support_iff, hz]
    · simp
  rw [hq, hr, zero_add]

theorem boolean_monomial_degree_le {n m : ℕ} (q : Fin m → Poly n)
    (r : Fin n → Poly n) (i : Fin n) (e : Fin n →₀ ℕ) (he : e ∈ (r i).support) :
    e.sum (fun _ k => k) + 1 ≤ (linearCertificate q r).totalDegree := by
  let E := e.mapDomain (Sum.inl : Fin n → CertVar n m) +
    Finsupp.single (Sum.inr (Sum.inr i)) 1
  have hc := coefficient_at_boolean_slot q r i e
  have he' : E ∈ (linearCertificate q r).support := by
    apply MvPolynomial.mem_support_iff.mpr
    change MvPolynomial.coeff E _ ≠ 0
    rw [hc]
    exact MvPolynomial.mem_support_iff.mp he
  have hb := MvPolynomial.le_totalDegree he'
  change E.sum (fun _ k => k) ≤ _ at hb
  rw [lifted_exponent_total] at hb
  exact hb

theorem boolean_coefficient_degree_le {n m : ℕ} (q : Fin m → Poly n)
    (r : Fin n → Poly n) (i : Fin n) (hnonzero : r i ≠ 0) :
    (r i).totalDegree + 1 ≤ (linearCertificate q r).totalDegree := by
  classical
  have hsupport : (r i).support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    apply hnonzero
    exact MvPolynomial.support_eq_empty.mp h
  obtain ⟨e₀, he₀⟩ := hsupport
  have hpos : 1 ≤ (linearCertificate q r).totalDegree := by
    have h := boolean_monomial_degree_le q r i e₀ he₀
    omega
  have hdegree : (r i).totalDegree ≤ (linearCertificate q r).totalDegree - 1 := by
    change (r i).support.sup (fun e => e.sum (fun _ k => k)) ≤
      (linearCertificate q r).totalDegree - 1
    apply Finset.sup_le
    intro e he
    have h := boolean_monomial_degree_le q r i e he
    omega
  omega

theorem linearCertificate_degree_le {n m : ℕ} (q : Fin m → Poly n)
    (r : Fin n → Poly n) (D : ℕ)
    (hq : ∀ j, q j = 0 ∨ (q j).totalDegree + 1 ≤ D)
    (hr : ∀ i, r i = 0 ∨ (r i).totalDegree + 1 ≤ D) :
    (linearCertificate q r).totalDegree ≤ D := by
  classical
  unfold linearCertificate
  apply le_trans (MvPolynomial.totalDegree_add _ _)
  apply max_le
  · apply le_trans (MvPolynomial.totalDegree_finsetSum _ _)
    apply Finset.sup_le
    intro j _
    rcases hq j with hz | hd
    · simp [hz]
    · have hm := MvPolynomial.totalDegree_mul
        (MvPolynomial.rename (fun i : Fin n => Sum.inl i) (q j))
        (MvPolynomial.X (Sum.inr (Sum.inl j)) : CertPoly n m)
      have hren := MvPolynomial.totalDegree_rename_le (Sum.inl : Fin n → CertVar n m) (q j)
      change ((MvPolynomial.rename (fun i : Fin n => Sum.inl i) (q j)) :
        CertPoly n m).totalDegree ≤ (q j).totalDegree at hren
      have hx : (MvPolynomial.X (Sum.inr (Sum.inl j)) : CertPoly n m).totalDegree = 1 :=
        MvPolynomial.totalDegree_X _
      omega
  · apply le_trans (MvPolynomial.totalDegree_finsetSum _ _)
    apply Finset.sup_le
    intro i _
    rcases hr i with hz | hd
    · simp [hz]
    · have hm := MvPolynomial.totalDegree_mul
        (MvPolynomial.rename (fun j : Fin n => Sum.inl j) (r i))
        (MvPolynomial.X (Sum.inr (Sum.inr i)) : CertPoly n m)
      have hren := MvPolynomial.totalDegree_rename_le (Sum.inl : Fin n → CertVar n m) (r i)
      change ((MvPolynomial.rename (fun j : Fin n => Sum.inl j) (r i)) :
        CertPoly n m).totalDegree ≤ (r i).totalDegree at hren
      have hx : (MvPolynomial.X (Sum.inr (Sum.inr i)) : CertPoly n m).totalDegree = 1 :=
        MvPolynomial.totalDegree_X _
      omega

theorem sum_products_coefficient_degree_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → Poly n) (k d : ℕ)
    (hf : ∀ a ∈ s, (f a).totalDegree ≤ k)
    (hg : ∀ a ∈ s, g a = 0 ∨ (g a).totalDegree + 1 ≤ d) :
    (∑ a ∈ s, f a * g a) = 0 ∨
      (∑ a ∈ s, f a * g a).totalDegree + 1 ≤ k + d := by
  classical
  by_cases hd : d = 0
  · left
    apply Finset.sum_eq_zero
    intro a ha
    rcases hg a ha with hz | hb
    · rw [hz, mul_zero]
    · omega
  · right
    have hpos : 1 ≤ d := by omega
    have hdeg : (∑ a ∈ s, f a * g a).totalDegree ≤ k + d - 1 := by
      apply le_trans (MvPolynomial.totalDegree_finsetSum _ _)
      apply Finset.sup_le
      intro a ha
      rcases hg a ha with hz | hb
      · simp [hz]
      · have hm := MvPolynomial.totalDegree_mul (f a) (g a)
        have hf' := hf a ha
        omega
    omega

#print axioms sum_products_coefficient_degree_le
#print axioms linearCertificate_degree_le
#print axioms boolean_coefficient_degree_le
#print axioms clause_coefficient_degree_le
#print axioms coefficient_at_clause_slot
end
end BranchLiftAdditiveDegree
namespace BranchLiftAdditiveDegree
noncomputable section

/-- Setting every placeholder to zero annihilates a linear certificate. -/
theorem linearCertificate_zero {n m : ℕ} (q : Fin m → Poly n) (r : Fin n → Poly n) :
    setPlaceholdersZero (linearCertificate q r) = 0 := by
  classical
  unfold setPlaceholdersZero linearCertificate
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X]
  simp

/-- Exact formal substitution expands a linear certificate into its clause and Boolean terms. -/
theorem linearCertificate_substitute {n m : ℕ} (clauses : Fin m → Poly n)
    (q : Fin m → Poly n) (r : Fin n → Poly n) :
    substituteAxioms clauses (linearCertificate q r) =
      (∑ j, q j * clauses j) + (∑ i, r i * booleanAxiom i) := by
  classical
  unfold substituteAxioms linearCertificate
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_rename]
  simp only [Function.comp_def]
  simp [MvPolynomial.eval₂_eta]

#print axioms linearCertificate_zero
#print axioms linearCertificate_substitute
end
end BranchLiftAdditiveDegree

namespace BranchLiftAdditiveDegree
noncomputable section

private def branchSelectorFactor {n : ℕ} (a : Fin n → Bool) (i : Fin n) : Poly n :=
  if a i then MvPolynomial.X i else 1 + MvPolynomial.X i
private def branchSelector {n : ℕ} (fixed : Finset (Fin n)) (a : Fin n → Bool) : Poly n :=
  ∏ i ∈ fixed, branchSelectorFactor a i
private def extendFixedAssignment {n : ℕ} (fixed : Finset (Fin n))
    (a : fixed → Bool) : Fin n → Bool :=
  fun i => if h : i ∈ fixed then a ⟨i, h⟩ else false

private theorem branchSelector_eq_fixedSelector {n : ℕ} (fixed : Finset (Fin n))
    (a : Fin n → Bool) :
    branchSelector fixed a = fixedSelector fixed (fun i => a i.val) := by
  classical
  unfold branchSelector fixedSelector
  rw [← Finset.prod_coe_sort]
  simp [branchSelectorFactor]

private theorem falseLiteral_eq_branchSelectorFactor_of_falsified {n : ℕ}
    (lit : Literal n) (a : Fin n → Bool) (h : a lit.1 ≠ lit.2) :
    falseLiteral lit = branchSelectorFactor a lit.1 := by
  cases ha : a lit.1 <;> cases hl : lit.2 <;>
    simp [falseLiteral, branchSelectorFactor, ha, hl] at h ⊢

private theorem prod_falseLiteral_eq_branchSelectorFactor_of_falsified {n : ℕ}
    (clause : Clause n) (a : Fin n → Bool)
    (h : ∀ lit ∈ clause, a lit.1 ≠ lit.2) :
    (∏ lit ∈ clause, falseLiteral lit) =
      ∏ lit ∈ clause, branchSelectorFactor a lit.1 := by
  apply Finset.prod_congr rfl
  intro lit hlit
  exact falseLiteral_eq_branchSelectorFactor_of_falsified lit a (h lit hlit)

private def branchActive {n : ℕ} (fixed : Finset (Fin n)) (a : Fin n → Bool)
    (clause : Clause n) : Prop :=
  ∀ lit ∈ clause, lit.1 ∈ fixed → a lit.1 ≠ lit.2

private theorem restrict_falseLiteral_eq_zero_of_true_literal {n : ℕ}
    (fixed : Finset (Fin n)) (a : Fin n → Bool) (lit : Literal n)
    (hfix : lit.1 ∈ fixed) (htrue : a lit.1 = lit.2) :
    restrictPoly fixed a (falseLiteral lit) = 0 := by
  cases ha : a lit.1 <;> cases hl : lit.2 <;>
    simp_all [restrictPoly, falseLiteral, boolValue, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_one, MvPolynomial.eval₂_X] <;> exact ZModModule.add_self 1

private theorem restrict_violation_eq_zero_of_inactive {n : ℕ}
    (fixed : Finset (Fin n)) (a : Fin n → Bool) (clause : Clause n)
    (hna : ¬ branchActive fixed a clause) :
    restrictPoly fixed a (violation clause) = 0 := by
  classical
  have hex : ∃ lit, lit ∈ clause ∧ lit.1 ∈ fixed ∧ a lit.1 = lit.2 := by
    by_contra h
    apply hna
    intro lit hlit hfix hne
    exact (h ⟨lit, hlit, hfix, hne⟩).elim
  obtain ⟨lit, hlit, hfix, htrue⟩ := hex
  unfold restrictPoly violation
  simp only [MvPolynomial.eval₂_prod]
  apply Finset.prod_eq_zero hlit
  simpa [restrictPoly] using
    restrict_falseLiteral_eq_zero_of_true_literal fixed a lit hfix htrue

private theorem restrict_falseLiteral_eq {n : ℕ} (fixed : Finset (Fin n))
    (a : Fin n → Bool) (lit : Literal n)
    (hactive : lit.1 ∈ fixed → a lit.1 ≠ lit.2) :
    restrictPoly fixed a (falseLiteral lit) =
      if lit.1 ∈ fixed then 1 else falseLiteral lit := by
  by_cases hfix : lit.1 ∈ fixed
  · have hfalse := hactive hfix
    cases ha : a lit.1 <;> cases hl : lit.2 <;>
      simp_all [restrictPoly, falseLiteral, boolValue, MvPolynomial.eval₂_add,
        MvPolynomial.eval₂_one, MvPolynomial.eval₂_X]
  · cases hl : lit.2
    · have h : lit.2 ≠ true := by simp [hl]
      simp only [falseLiteral, if_neg h]
      unfold restrictPoly
      rw [MvPolynomial.eval₂_X]
      simp [hfix]
    · simp only [falseLiteral, if_pos hl]
      unfold restrictPoly
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_one, MvPolynomial.eval₂_X]
      simp [hfix]

private theorem restrict_violation_eq_unfixedProduct {n : ℕ}
    (fixed : Finset (Fin n)) (a : Fin n → Bool) (clause : Clause n)
    (ha : branchActive fixed a clause) :
    restrictPoly fixed a (violation clause) =
      ∏ lit ∈ clause.filter (fun lit => lit.1 ∉ fixed), falseLiteral lit := by
  classical
  unfold restrictPoly violation
  simp only [MvPolynomial.eval₂_prod]
  calc
    (∏ lit ∈ clause,
        MvPolynomial.eval₂ MvPolynomial.C
          (fun i => if i ∈ fixed then MvPolynomial.C (boolValue (a i)) else MvPolynomial.X i)
          (falseLiteral lit)) =
      ∏ lit ∈ clause, (if lit.1 ∈ fixed then 1 else falseLiteral lit) := by
        apply Finset.prod_congr rfl
        intro lit hlit
        exact restrict_falseLiteral_eq fixed a lit (fun hfix => ha lit hlit hfix)
    _ = ∏ lit ∈ clause.filter (fun lit => lit.1 ∉ fixed), falseLiteral lit := by
      simp [Finset.prod_filter]


private def fixedClauseVars {n : ℕ} (fixed : Finset (Fin n)) (clause : Clause n) :
    Finset (Fin n) :=
  (clause.filter fun lit => lit.1 ∈ fixed).image Prod.fst

private theorem fixed_factor_product_eq_selector_product {n : ℕ}
    (fixed : Finset (Fin n)) (a : Fin n → Bool) (clause : Clause n)
    (ha : branchActive fixed a clause) :
    (∏ lit ∈ clause.filter (fun lit => lit.1 ∈ fixed), falseLiteral lit) =
      branchSelector (fixedClauseVars fixed clause) a := by
  classical
  have hinj : Set.InjOn Prod.fst
      (↑(clause.filter fun lit => lit.1 ∈ fixed) : Set (Literal n)) := by
    intro lit hlit lit' hlit' hfirst
    have hlitFin : lit ∈ clause.filter (fun lit => lit.1 ∈ fixed) := by simpa using hlit
    have hlit'Fin : lit' ∈ clause.filter (fun lit => lit.1 ∈ fixed) := by simpa using hlit'
    have hp := ha lit (Finset.mem_filter.mp hlitFin).1 (Finset.mem_filter.mp hlitFin).2
    have hn := ha lit' (Finset.mem_filter.mp hlit'Fin).1 (Finset.mem_filter.mp hlit'Fin).2
    apply Prod.ext hfirst
    cases h₁ : lit.2 <;> cases h₂ : lit'.2 <;> simp_all
  rw [prod_falseLiteral_eq_branchSelectorFactor_of_falsified (a := a)]
  · unfold fixedClauseVars branchSelector
    change (∏ lit ∈ clause.filter (fun lit => lit.1 ∈ fixed),
      branchSelectorFactor a lit.1) =
        ∏ i ∈ ((clause.filter (fun lit => lit.1 ∈ fixed)).image Prod.fst),
          branchSelectorFactor a i
    rw [Finset.prod_image hinj]
  · intro lit hlit
    exact ha lit (Finset.mem_filter.mp hlit).1 (Finset.mem_filter.mp hlit).2

private theorem branchSelector_split {n : ℕ} (fixed T : Finset (Fin n))
    (a : Fin n → Bool) (hT : T ⊆ fixed) :
    branchSelector fixed a = branchSelector T a * branchSelector (fixed \ T) a := by
  classical
  have hdisj : Disjoint T (fixed \ T) := disjoint_sdiff_self_right
  have hunion : T ∪ (fixed \ T) = fixed := Finset.union_sdiff_of_subset hT
  unfold branchSelector
  rw [← Finset.prod_union hdisj, hunion]

private theorem fixedClauseVars_subset {n : ℕ} (fixed : Finset (Fin n))
    (clause : Clause n) : fixedClauseVars fixed clause ⊆ fixed := by
  intro i hi
  unfold fixedClauseVars at hi
  rcases Finset.mem_image.mp hi with ⟨lit, hlit, rfl⟩
  exact (Finset.mem_filter.mp hlit).2

private theorem clause_selector_exact {n : ℕ} (fixed : Finset (Fin n))
    (a : Fin n → Bool) (clause : Clause n)
    (ha : branchActive fixed a clause) :
    branchSelector (fixed \ (fixedClauseVars fixed clause)) a * violation clause =
      branchSelector fixed a * restrictPoly fixed a (violation clause) := by
  classical
  have hsplit := branchSelector_split fixed (fixedClauseVars fixed clause) a
    (fixedClauseVars_subset fixed clause)
  have hfixed := fixed_factor_product_eq_selector_product fixed a clause ha
  have hrest := restrict_violation_eq_unfixedProduct fixed a clause ha
  have hprod := Finset.prod_filter_mul_prod_filter_not clause
    (fun lit => lit.1 ∈ fixed) falseLiteral
  calc
    branchSelector (fixed \ (fixedClauseVars fixed clause)) a * violation clause =
      branchSelector (fixed \ (fixedClauseVars fixed clause)) a *
        ((∏ lit ∈ clause.filter (fun lit => lit.1 ∈ fixed), falseLiteral lit) *
          (∏ lit ∈ clause.filter (fun lit => ¬ lit.1 ∈ fixed), falseLiteral lit)) := by
            rw [violation, ← hprod]
    _ = branchSelector fixed a * restrictPoly fixed a (violation clause) := by
      rw [hfixed, hrest]
      calc
        _ = (branchSelector (fixedClauseVars fixed clause) a *
              branchSelector (fixed \ (fixedClauseVars fixed clause)) a) *
              (∏ lit ∈ clause.filter (fun lit => ¬ lit.1 ∈ fixed), falseLiteral lit) := by ring
        _ = _ := by rw [hsplit]

end
private theorem branchSelector_fixedAssignment_eq {n : ℕ} (fixed : Finset (Fin n))
    (a : fixed → Bool) :
    branchSelector fixed (extendFixedAssignment fixed a) = fixedSelector fixed a := by
  classical
  unfold branchSelector fixedSelector
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro i hi
  unfold branchSelectorFactor extendFixedAssignment
  rw [dif_pos i.property]

theorem branch_lift_complete : FullStatement := by
  classical
  intro n m formula fixed d hBranches
  let cb : (fixed → Bool) → CertPoly n m := fun a =>
    Classical.choose (hBranches (extendFixedAssignment fixed a))
  have hcb (a : fixed → Bool) :
      IsBranchCertificate formula fixed (extendFixedAssignment fixed a) d (cb a) :=
    Classical.choose_spec (hBranches (extendFixedAssignment fixed a))
  have hqrEx (a : fixed → Bool) :
      ∃ q : Fin m → Poly n, ∃ r : Fin n → Poly n,
        cb a = linearCertificate q r ∧
          (∀ j, UnfixedOnly fixed (q j)) ∧
          (∀ i, UnfixedOnly fixed (r i)) ∧
          (∀ i ∈ fixed, r i = 0) :=
    (hcb a).1
  let qb : (fixed → Bool) → Fin m → Poly n := fun a =>
    Classical.choose (hqrEx a)
  have hrEx (a : fixed → Bool) :
      ∃ r : Fin n → Poly n,
        cb a = linearCertificate (qb a) r ∧
          (∀ j, UnfixedOnly fixed ((qb a) j)) ∧
          (∀ i, UnfixedOnly fixed (r i)) ∧
          (∀ i ∈ fixed, r i = 0) :=
    Classical.choose_spec (hqrEx a)
  let rb : (fixed → Bool) → Fin n → Poly n := fun a =>
    Classical.choose (hrEx a)
  have hrepr (a : fixed → Bool) :
      cb a = linearCertificate (qb a) (rb a) ∧
        (∀ j, UnfixedOnly fixed ((qb a) j)) ∧
        (∀ i, UnfixedOnly fixed ((rb a) i)) ∧
        (∀ i ∈ fixed, (rb a) i = 0) :=
    Classical.choose_spec (hrEx a)
  let qFactor (j : Fin m) (a : fixed → Bool) : Poly n :=
    branchSelector (fixed \ (fixedClauseVars fixed (formula j)))
      (extendFixedAssignment fixed a)
  let qTerm (j : Fin m) (a : fixed → Bool) : Poly n :=
    if branchActive fixed (extendFixedAssignment fixed a) (formula j) then
      qb a j else 0
  let qLift : Fin m → Poly n := fun j =>
    ∑ a : (fixed → Bool), qFactor j a * qTerm j a
  let rLift : Fin n → Poly n := fun i =>
    ∑ a : (fixed → Bool),
      branchSelector fixed (extendFixedAssignment fixed a) * rb a i
  have hqCoeff (a : fixed → Bool) (j : Fin m) :
      qb a j = 0 ∨ (qb a j).totalDegree + 1 ≤ d := by
    by_cases hz : qb a j = 0
    · exact Or.inl hz
    · right
      have hdeg := clause_coefficient_degree_le (qb a) (rb a) j hz
      rw [← (hrepr a).1] at hdeg
      exact hdeg.trans (by exact_mod_cast (hcb a).2.2.2)
  have hrCoeff (a : fixed → Bool) (i : Fin n) :
      rb a i = 0 ∨ (rb a i).totalDegree + 1 ≤ d := by
    by_cases hz : rb a i = 0
    · exact Or.inl hz
    · right
      have hdeg := boolean_coefficient_degree_le (qb a) (rb a) i hz
      rw [← (hrepr a).1] at hdeg
      exact hdeg.trans (by exact_mod_cast (hcb a).2.2.2)
  have hqDegree (j : Fin m) :
      qLift j = 0 ∨ (qLift j).totalDegree + 1 ≤ fixed.card + d := by
    have hf : ∀ a ∈ (Finset.univ : Finset (fixed → Bool)),
        (qFactor j a).totalDegree ≤ fixed.card := by
      intro a ha
      have hsel := fixedSelector_degree_bound (fixed \ (fixedClauseVars fixed (formula j)))
        (fun i => extendFixedAssignment fixed a i.val)
      rw [← branchSelector_eq_fixedSelector] at hsel
      exact hsel.trans (Finset.card_le_card Finset.sdiff_subset)
    have hg : ∀ a ∈ (Finset.univ : Finset (fixed → Bool)),
        qTerm j a = 0 ∨ (qTerm j a).totalDegree + 1 ≤ d := by
      intro a ha
      by_cases hact : branchActive fixed (extendFixedAssignment fixed a) (formula j)
      · simpa [qTerm, hact] using hqCoeff a j
      · simp [qTerm, hact]
    simpa [qLift] using
      (sum_products_coefficient_degree_le (s := Finset.univ) (f := qFactor j)
        (g := qTerm j) fixed.card d hf hg)
  have hrDegree (i : Fin n) :
      rLift i = 0 ∨ (rLift i).totalDegree + 1 ≤ fixed.card + d := by
    have hf : ∀ a ∈ (Finset.univ : Finset (fixed → Bool)),
        (branchSelector fixed (extendFixedAssignment fixed a)).totalDegree ≤ fixed.card := by
      intro a ha
      rw [branchSelector_fixedAssignment_eq]
      exact fixedSelector_degree_bound fixed a
    have hg : ∀ a ∈ (Finset.univ : Finset (fixed → Bool)),
        rb a i = 0 ∨ (rb a i).totalDegree + 1 ≤ d := by
      intro a ha
      exact hrCoeff a i
    simpa [rLift] using
      (sum_products_coefficient_degree_le (s := Finset.univ)
        (f := fun a => branchSelector fixed (extendFixedAssignment fixed a))
        (g := fun a => rb a i) fixed.card d hf hg)
  have hClauseTerm (j : Fin m) :
      qLift j * violation (formula j) =
        ∑ a : (fixed → Bool),
          branchSelector fixed (extendFixedAssignment fixed a) *
            (qb a j * restrictPoly fixed (extendFixedAssignment fixed a)
              (violation (formula j))) := by
    unfold qLift
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hact : branchActive fixed (extendFixedAssignment fixed a) (formula j)
    · simp [qTerm, hact]
      have hident := clause_selector_exact fixed (extendFixedAssignment fixed a)
        (formula j) hact
      calc
        (branchSelector (fixed \ (fixedClauseVars fixed (formula j)))
            (extendFixedAssignment fixed a) * qb a j) * violation (formula j) =
          qb a j *
            (branchSelector (fixed \ (fixedClauseVars fixed (formula j)))
              (extendFixedAssignment fixed a) * violation (formula j)) := by ring
        _ = qb a j *
            (branchSelector fixed (extendFixedAssignment fixed a) *
              restrictPoly fixed (extendFixedAssignment fixed a) (violation (formula j))) := by
                rw [hident]
        _ = branchSelector fixed (extendFixedAssignment fixed a) *
            (qb a j * restrictPoly fixed (extendFixedAssignment fixed a)
              (violation (formula j))) := by ring
    · have hz := restrict_violation_eq_zero_of_inactive fixed
        (extendFixedAssignment fixed a) (formula j) hact
      simp [qTerm, hact, hz]
  have hBoolTerm (i : Fin n) :
      rLift i * booleanAxiom i =
        ∑ a : (fixed → Bool),
          branchSelector fixed (extendFixedAssignment fixed a) *
            (rb a i * booleanAxiom i) := by
    unfold rLift
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  let branchValue (a : fixed → Bool) : Poly n :=
    (∑ j : Fin m, qb a j *
      restrictPoly fixed (extendFixedAssignment fixed a) (violation (formula j))) +
    (∑ i : Fin n, rb a i * booleanAxiom i)
  have hsum :
      (∑ j : Fin m, qLift j * violation (formula j)) +
        (∑ i : Fin n, rLift i * booleanAxiom i) =
      ∑ a : (fixed → Bool),
        branchSelector fixed (extendFixedAssignment fixed a) * branchValue a := by
    simp_rw [hClauseTerm, hBoolTerm]
    calc
      _ = (∑ a : (fixed → Bool), ∑ j : Fin m,
            branchSelector fixed (extendFixedAssignment fixed a) *
              (qb a j * restrictPoly fixed (extendFixedAssignment fixed a)
                (violation (formula j)))) +
          (∑ a : (fixed → Bool), ∑ i : Fin n,
            branchSelector fixed (extendFixedAssignment fixed a) *
              (rb a i * booleanAxiom i)) := by
            congr 1
            · rw [Finset.sum_comm]
            · rw [Finset.sum_comm]
      _ = ∑ a : (fixed → Bool),
          ((∑ j : Fin m, branchSelector fixed (extendFixedAssignment fixed a) *
              (qb a j * restrictPoly fixed (extendFixedAssignment fixed a)
                (violation (formula j)))) +
            (∑ i : Fin n, branchSelector fixed (extendFixedAssignment fixed a) *
              (rb a i * booleanAxiom i))) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ a : (fixed → Bool),
          branchSelector fixed (extendFixedAssignment fixed a) *
            ((∑ j : Fin m, qb a j *
                restrictPoly fixed (extendFixedAssignment fixed a) (violation (formula j))) +
              (∑ i : Fin n, rb a i * booleanAxiom i)) := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
  have hbranchValue (a : fixed → Bool) : branchValue a = 1 := by
    have hsub := (hcb a).2.2.1
    rw [(hrepr a).1, linearCertificate_substitute] at hsub
    exact hsub
  have hsumOne :
      (∑ a : (fixed → Bool),
        branchSelector fixed (extendFixedAssignment fixed a) * branchValue a) = 1 := by
    calc
      _ = ∑ a : (fixed → Bool),
          branchSelector fixed (extendFixedAssignment fixed a) * 1 := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [hbranchValue]
      _ = 1 := by
        simpa [branchSelector_fixedAssignment_eq] using fixedSelector_sum_one fixed
  let cLift : CertPoly n m := linearCertificate qLift rLift
  refine ⟨cLift, ⟨qLift, rLift, rfl⟩, ?_, ?_, ?_⟩
  · simpa [cLift] using linearCertificate_zero qLift rLift
  · rw [linearCertificate_substitute]
    exact hsum.trans hsumOne
  · exact linearCertificate_degree_le qLift rLift (fixed.card + d) hqDegree hrDegree

#print axioms branch_lift_complete
end BranchLiftAdditiveDegree

theorem solution : BranchLiftAdditiveDegree.FullStatement :=
  BranchLiftAdditiveDegree.branch_lift_complete
