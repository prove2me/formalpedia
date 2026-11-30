-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.exists_linear_normalization
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:23:58.321139+00:00
-- url     : https://prove2.me/submissions/060d7b02-c542-46a0-9507-a180297ece05

import Definitions.hex_7b.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodD
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]

lemma isint {R : Type*} [CommRing R] [Algebra k R] [Infinite k] {r : ℕ}
    (ℓ : Fin (r + 1) → R) (F : MvPolynomial (Fin (r + 1)) k) (hF : F ≠ 0) (h : aeval ℓ F = 0) :
    ∃ lam : Fin r → k, IntOver k (fun i => ℓ i.succ - lam i • ℓ 0) (ℓ 0) := by
  classical
  set d := F.totalDegree with hd
  have key : ∀ i : Fin (r+1), ∀ lam : Fin r → k, (substFun lam i).natDegree ≤ 1 := by
    intro i lam
    unfold substFun
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [Polynomial.natDegree_X_le]
    · simp only [Fin.cons_succ]
      exact Polynomial.natDegree_linear_le
  have c1 : ∀ i : Fin (r+1), ∀ lam : Fin r → k, (substFun lam i).coeff 1 = C (Fin.cons (α := fun _ => k) 1 lam i) := by
    intro i lam
    unfold substFun
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Polynomial.coeff_C]
  have cpow : ∀ (p : Polynomial (MvPolynomial (Fin r) k)) (e : ℕ), p.natDegree ≤ 1 → (p^e).coeff e = (p.coeff 1)^e := by
    intro p e hp
    have := Polynomial.coeff_pow_of_natDegree_le (m := e) (n := 1) hp
    rwa [mul_one] at this
  have degpow : ∀ (p : Polynomial (MvPolynomial (Fin r) k)) (e : ℕ), p.natDegree ≤ 1 → (p^e).natDegree ≤ e := by
    intro p e hp
    refine Polynomial.natDegree_pow_le.trans ?_
    exact (Nat.mul_le_mul_left _ hp).trans (mul_one e).le
  have cprod : ∀ (lam : Fin r → k) (e : Fin (r+1) → ℕ) (s : Finset (Fin (r+1))),
      (∏ i ∈ s, substFun lam i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, substFun lam i ^ e i).coeff (∑ i ∈ s, e i) = C (∏ i ∈ s, (Fin.cons (α := fun _ => k) 1 lam i) ^ e i) := by
    intro lam e s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have h1 := degpow _ (e a) (key a lam)
      refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add h1 ih.1), ?_⟩
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h1 ih.1, cpow _ _ (key a lam), c1, ih.2, map_mul, map_pow]
  have expand : ∀ lam : Fin r → k, (subst lam F).coeff d =
      C (∑ m ∈ F.support, if (∑ i, m i) = d then F.coeff m * ∏ i, (Fin.cons (α := fun _ => k) 1 lam i) ^ m i else 0) := by
    intro lam
    unfold subst
    conv_lhs => rw [F.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
    have hle : ∑ i, m i ≤ d := by
      have := le_totalDegree hm
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    split
    · rename_i he
      rw [← he, (cprod lam m Finset.univ).2, map_mul]
      rfl
    · rename_i he
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (cprod lam m Finset.univ).1 (lt_of_le_of_ne hle he)), mul_zero, map_zero]
  -- dehomogenised top part
  set G : MvPolynomial (Fin r) k := ∑ m ∈ F.support, if (∑ i, m i) = d then monomial (Finsupp.tail m) (F.coeff m) else 0 with hG
  have hGne : G ≠ 0 := by
    have hsne : F.support.Nonempty := support_nonempty.mpr hF
    obtain ⟨m0, hm0, hmax⟩ := Finset.exists_mem_eq_sup F.support hsne (fun s => s.sum fun _ e => e)
    have hm0d : ∑ i, m0 i = d := by
      rw [hd, totalDegree, hmax, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    intro h0
    have h1 := congrArg (coeff (Finsupp.tail m0)) h0
    rw [coeff_zero, hG, coeff_sum, Finset.sum_eq_single m0] at h1
    · rw [if_pos hm0d, coeff_monomial, if_pos rfl] at h1
      exact (mem_support_iff.mp hm0) h1
    · intro m _ hne
      split
      · rename_i he
        rw [coeff_monomial, if_neg]
        intro ht
        apply hne
        have hs : ∀ i : Fin r, m i.succ = m0 i.succ := fun i => by
          have := DFunLike.congr_fun ht i
          simpa [Finsupp.tail_apply] using this
        ext j
        refine Fin.cases ?_ hs j
        rw [Fin.sum_univ_succ] at he hm0d
        simp only [hs] at he
        omega
      · simp
    · exact fun h => absurd hm0 h
  obtain ⟨lam, hlam⟩ : ∃ lam : Fin r → k, eval lam G ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hGne (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  set a := eval lam G with ha
  have hc : (subst lam F).coeff d = C a := by
    rw [expand, ha, hG, map_sum (eval lam)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    split
    · rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
      simp [Finsupp.tail_apply]
    · simp
  have hdeg : (subst lam F).natDegree ≤ d := by
    unfold subst
    conv_lhs => rw [F.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k), Polynomial.algebraMap_apply]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((cprod lam m Finset.univ).1.trans ?_)
    have := le_totalDegree hm
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  refine ⟨lam, C a⁻¹ |> fun u => Polynomial.C u * subst lam F, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ((Polynomial.natDegree_C_mul_le _ _).trans hdeg) ?_
    rw [Polynomial.coeff_C_mul, hc, ← map_mul, inv_mul_cancel₀ hlam, map_one]
  · set ℓ' : Fin r → R := fun i => ℓ i.succ - lam i • ℓ 0 with hl
    rw [Polynomial.eval₂_mul]
    have : Polynomial.eval₂ ((aeval ℓ' : MvPolynomial (Fin r) k →ₐ[k] R) : MvPolynomial (Fin r) k →+* R) (ℓ 0) (subst lam F) = 0 := by
      let φ : Polynomial (MvPolynomial (Fin r) k) →ₐ[k] R :=
        { Polynomial.eval₂RingHom ((aeval ℓ' : MvPolynomial (Fin r) k →ₐ[k] R) : MvPolynomial (Fin r) k →+* R) (ℓ 0) with
          commutes' := fun c => by
            simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) (Polynomial (MvPolynomial (Fin r) k)), Polynomial.algebraMap_apply] }
      have hcomp : φ.comp (subst lam) = aeval ℓ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        change Polynomial.eval₂ _ (ℓ 0) (subst lam (X i)) = aeval ℓ (X i)
        unfold subst
        rw [aeval_X, aeval_X]
        unfold substFun
        refine Fin.cases ?_ (fun i => ?_) i
        · simp
        · simp [hl, Algebra.smul_def]
      have := DFunLike.congr_fun hcomp F
      rw [h] at this
      exact this
    rw [this, mul_zero]

theorem _root_.solution [Infinite k] {R : Type*} [CommRing R] [Algebra k R]
    {τ : Type*} [Fintype τ] (v : τ → R) (m : ℕ)
    (hdep : ∀ (r : ℕ) (L : Fin r → τ → k), m < r → ¬ AlgebraicIndependent k (forms v L)) :
    ∃ r ≤ m, ∃ L : Fin r → τ → k, ∀ t, IntOver k (forms v L) (v t)  := by
  classical
  cases subsingleton_or_nontrivial R with
  | inl _ => exact ⟨0, Nat.zero_le _, fun i => Fin.elim0 i, fun t => ⟨1, Polynomial.monic_one, Subsingleton.elim _ _⟩⟩
  | inr _ => ?_
  have main : ∀ (n : ℕ) (L : Fin n → τ → k), (∀ t, IntOver k (forms v L) (v t)) → ∃ r ≤ m, ∃ L : Fin r → τ → k, ∀ t, IntOver k (forms v L) (v t) := by
    intro n
    induction n with
    | zero => intro L hL; exact ⟨0, Nat.zero_le _, L, hL⟩
    | succ n ih =>
      intro L hL
      by_cases hn : n + 1 ≤ m
      · exact ⟨n+1, hn, L, hL⟩
      have hdp := hdep (n+1) L (by omega)
      rw [algebraicIndependent_iff] at hdp
      push Not at hdp
      obtain ⟨F, hF, hF0⟩ := hdp
      obtain ⟨lam, hlam⟩ := isint (forms v L) F hF0 hF
      set L' : Fin n → τ → k := fun i t => L i.succ t - lam i * L 0 t with hL'
      have hf : forms v L' = fun i => forms v L i.succ - lam i • forms v L 0 := by
        funext i
        simp only [forms, hL', sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
      refine ih L' fun t => ?_
      rw [← hf] at hlam
      -- integrality is transitive through the subalgebra generated by the new forms
      set A := (aeval (forms v L') : MvPolynomial (Fin n) k →ₐ[k] R).range with hA
      have toA : ∀ x : R, IntOver k (forms v L') x → IsIntegral A x := by
        intro x hx
        obtain ⟨p, hp, hpx⟩ := hx
        refine ⟨p.map ((aeval (forms v L') : MvPolynomial (Fin n) k →ₐ[k] R).rangeRestrict : MvPolynomial (Fin n) k →+* A), hp.map _, ?_⟩
        rw [Polynomial.eval₂_map]; exact hpx
      have h0 : IsIntegral A (forms v L 0) := toA _ hlam
      have hall : ∀ i : Fin (n+1), IsIntegral A (forms v L i) := by
        intro i
        refine Fin.cases h0 (fun i => ?_) i
        have e : forms v L i.succ = forms v L' i + lam i • forms v L 0 := by
          rw [hf]; simp
        rw [e]
        refine IsIntegral.add ?_ ?_
        · have : forms v L' i ∈ A := ⟨X i, aeval_X _ _⟩
          exact isIntegral_algebraMap (R := A) (x := ⟨_, this⟩)
        · rw [Algebra.smul_def]
          refine IsIntegral.mul ?_ h0
          exact isIntegral_algebraMap (R := A) (x := ⟨_, A.algebraMap_mem (lam i)⟩)
      set B := integralClosure A R with hB
      have hint : IsIntegral A (v t) := by
        obtain ⟨p, hp, hpx⟩ := hL t
        have hmem : ∀ q : MvPolynomial (Fin (n+1)) k, aeval (forms v L) q ∈ B := by
          intro q
          induction q using MvPolynomial.induction_on with
          | C c =>
            rw [aeval_C]
            exact isIntegral_algebraMap (R := A) (x := ⟨_, A.algebraMap_mem c⟩)
          | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
          | mul_X p j hp => rw [map_mul, aeval_X]; exact B.mul_mem hp (hall j)
        let ψ : MvPolynomial (Fin (n+1)) k →+* B :=
          ((aeval (forms v L) : MvPolynomial (Fin (n+1)) k →ₐ[k] R) : MvPolynomial (Fin (n+1)) k →+* R).codRestrict B.toSubring hmem
        have : IsIntegral B (v t) := by
          refine ⟨p.map ψ, hp.map _, ?_⟩
          rw [Polynomial.eval₂_map]; exact hpx
        exact isIntegral_trans (R := A) (A := B) _ this
      obtain ⟨p, hp, hpx⟩ := hint
      have hs : Function.Surjective ((aeval (forms v L') : MvPolynomial (Fin n) k →ₐ[k] R).rangeRestrict : MvPolynomial (Fin n) k →+* A) :=
        AlgHom.rangeRestrict_surjective _
      obtain ⟨q, hq1, _, hq3⟩ := Polynomial.lifts_and_degree_eq_and_monic ((Polynomial.mem_lifts p).mpr (Polynomial.map_surjective _ hs p) : p ∈ Polynomial.lifts ((aeval (forms v L') : MvPolynomial (Fin n) k →ₐ[k] R).rangeRestrict : MvPolynomial (Fin n) k →+* A)) hp
      refine ⟨q, hq3, ?_⟩
      have := congrArg (Polynomial.eval₂ (algebraMap A R) (v t)) hq1
      rw [Polynomial.eval₂_map, hpx] at this
      exact this
  -- start from the coordinate forms
  set e := Fintype.equivFin τ with he
  set L0 : Fin (Fintype.card τ) → τ → k := fun i t => if e.symm i = t then 1 else 0 with hL0
  refine main _ L0 fun t => ?_
  have hf : forms v L0 (e t) = v t := by
    simp [forms, hL0, ite_smul, he]
  refine ⟨Polynomial.X - Polynomial.C (X (e t)), Polynomial.monic_X_sub_C _, ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
  simp [hf]
