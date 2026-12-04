-- Prove2me | solution 1 for APSCounting893.Main.Supplement.certificate_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:01:47.094214+00:00
-- url     : https://prove2.me/submissions/1d1fab4f-f176-4d56-9853-fcfb4c3534c1

import Definitions.hex_cc.hex_01.Def_APSCounting893_Main_Supplement_Certificates

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Cert

open MvPolynomial

variable {K : Type} [Field K] {n m : ℕ}

theorem coeff_lift (F : PolynomialMap K n m) (c : generatedAlgebra F) :
    ∃ a : Polynomials K m, aeval F a = (c : Polynomials K n) := by
  have h : (c : Polynomials K n) ∈ (aeval (R := K) F).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact c.2
  exact h

theorem certificateSubstitute_rename (F : PolynomialMap K n m) (f : Polynomials K n)
    (a : Polynomials K m) :
    certificateSubstitute F f (rename Sum.inl a) = extendPolynomial (aeval F a) := by
  have h : (certificateSubstitute F f).comp (rename (R := K) Sum.inl).toRingHom
      = ((rename (R := K) Fin.castSucc).toRingHom).comp (aeval (R := K) F).toRingHom := by
    apply ringHom_ext
    · intro r; simp [certificateSubstitute]
    · intro i; simp [certificateSubstitute, extendPolynomial]
  have := congrArg (fun g => g a) h
  simpa [extendPolynomial] using this

theorem certificateSlice_rename (a : Polynomials K m) :
    certificateSlice (rename Sum.inl a) = a := by
  have h : (certificateSlice (K := K) (m := m)).comp (rename (R := K) Sum.inl).toRingHom
      = RingHom.id _ := by
    apply ringHom_ext
    · intro r; simp [certificateSlice]
    · intro i; simp [certificateSlice]
  have := congrArg (fun g => g a) h
  simpa using this

/-- the certificate built from lifts `a i` of the coefficients of a monic relation -/
noncomputable def certOf (d : ℕ) (a : ℕ → Polynomials K m) : Certificate K m :=
  ∑ i ∈ Finset.range (d + 1),
    rename Sum.inl (a i) * X (Sum.inr 0) ^ (d - i) * (1 - X (Sum.inr 1)) ^ i

theorem certOf_slice (d : ℕ) (a : ℕ → Polynomials K m) (hd : a d = 1) :
    certificateSlice (certOf d a) = 1 := by
  have hU : ∀ j : Fin 2, certificateSlice (K := K) (m := m) (X (Sum.inr j)) = 0 := by
    intro j; simp [certificateSlice]
  rw [certOf, map_sum, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [map_mul, certificateSlice_rename, hd, hU]
  · intro i hi
    have : d - i ≠ 0 := by simp at hi; omega
    simp [map_mul, map_pow, hU, zero_pow this]

theorem certOf_substitute (F : PolynomialMap K n m) (f : Polynomials K n)
    (d : ℕ) (a : ℕ → Polynomials K m)
    (h : ∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i = 0) :
    certificateSubstitute F f (certOf d a) = 0 := by
  have hU : certificateSubstitute F f (X (Sum.inr 0)) = freshVariable n := by
    simp [certificateSubstitute]
  have hV : certificateSubstitute F f (1 - X (Sum.inr 1))
      = freshVariable n * extendPolynomial f := by
    simp [certificateSubstitute]
  have key : certificateSubstitute F f (certOf d a)
      = freshVariable n ^ d * extendPolynomial (∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i) := by
    have hsum : extendPolynomial (∑ i ∈ Finset.range (d + 1), aeval F (a i) * f ^ i)
        = ∑ i ∈ Finset.range (d + 1), extendPolynomial (aeval F (a i)) * extendPolynomial f ^ i := by
      simp only [extendPolynomial, map_sum, map_mul, map_pow]
    rw [certOf, map_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ d := by simp at hi; omega
    rw [map_mul, map_mul, map_pow, map_pow, certificateSubstitute_rename, hU, hV, mul_pow]
    have : freshVariable (K := K) n ^ d = freshVariable n ^ (d - i) * freshVariable n ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi']
    rw [this]; ring
  rw [key, h]; simp [extendPolynomial]

theorem cert_of_integral (F : PolynomialMap K n m) (f : Polynomials K n)
    (h : IntegralOverGenerators F f) : ∃ Q : Certificate K m, GlobalCertificate F f Q := by
  obtain ⟨p, hp, hpf⟩ := h
  have hl : ∀ i : ℕ, ∃ a : Polynomials K m, aeval F a = (p.coeff i : Polynomials K n) ∧
      (i = p.natDegree → a = 1) := by
    intro i
    by_cases hi : i = p.natDegree
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [hi, Polynomial.coeff_natDegree, hp.leadingCoeff]; simp
    · obtain ⟨a, ha⟩ := coeff_lift F (p.coeff i)
      exact ⟨a, ha, fun h => absurd h hi⟩
  choose a ha ha1 using hl
  refine ⟨certOf p.natDegree a, certOf_substitute F f _ a ?_, certOf_slice _ a (ha1 _ rfl)⟩
  rw [Polynomial.eval₂_eq_sum_range] at hpf
  rw [← hpf]
  exact Finset.sum_congr rfl (fun i _ => by rw [ha i]; rfl)

end APSCounting893.Main.Supplement.Dev.Cert

namespace APSCounting893.Main.Supplement

end APSCounting893.Main.Supplement
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Degree

open MvPolynomial

variable {K : Type} [Field K]

/- ### Linear Noether normalization -/

theorem exists_eval_ne_zero {σ : Type} [Finite σ] [Infinite K] (p : MvPolynomial σ K) (hp : p ≠ 0) :
    ∃ x : σ → K, eval x p ≠ 0 := by
  by_contra h
  push Not at h
  exact hp (MvPolynomial.funext (fun x => by rw [h x, map_zero]))

theorem coeff_prod_sum {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self _ _))
        (le_trans (Polynomial.natDegree_prod_le _ _)
          (Finset.sum_le_sum (fun i hi => h i (Finset.mem_insert_of_mem hi)))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- A nontrivial relation among `F` makes the last element integral over linear combinations. -/
theorem integral_last [Infinite K] {B : Type} [CommRing B] [Algebra K B] {m : ℕ}
    (F : Fin (m+1) → B) (h : ¬ AlgebraicIndependent K F) :
    ∃ c : Fin m → K, IsIntegral
      (Algebra.adjoin K (Set.range (fun j : Fin m => F j.castSucc - c j • F (Fin.last m)))) (F (Fin.last m)) := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p, hp0, hpne⟩ := h
  set d := p.totalDegree with hd
  set top := homogeneousComponent d p with htop
  have htop0 : top ≠ 0 := by
    intro h0
    have hs : p.support.Nonempty := support_nonempty.2 hpne
    obtain ⟨s, hs1, hs2⟩ := Finset.exists_mem_eq_sup p.support hs (fun s => s.sum fun _ e => e)
    have : coeff s top = coeff s p := by
      rw [htop, coeff_homogeneousComponent, if_pos]
      rw [hd, totalDegree, hs2, Finsupp.degree_apply]; rfl
    rw [h0, coeff_zero] at this
    exact mem_support_iff.1 hs1 this.symm
  have hhom : top.IsHomogeneous d := homogeneousComponent_isHomogeneous _ _
  -- a point with last coordinate one where the top part does not vanish
  have hpt : ∃ c : Fin m → K, eval (Fin.snoc c (1:K) : Fin (m+1) → K) top ≠ 0 := by
    have hx : top * X (Fin.last m) ≠ 0 := mul_ne_zero htop0 (X_ne_zero _)
    obtain ⟨x, hx'⟩ := exists_eval_ne_zero _ hx
    rw [map_mul, eval_X] at hx'
    have hlast : x (Fin.last m) ≠ 0 := right_ne_zero_of_mul hx'
    refine ⟨fun j => x j.castSucc / x (Fin.last m), fun h0 => left_ne_zero_of_mul hx' ?_⟩
    have hscale : (fun i => x (Fin.last m) * (Fin.snoc (fun j => x j.castSucc / x (Fin.last m)) (1:K) : Fin (m+1) → K) i) = x := by
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j => simp [mul_div_cancel₀ _ hlast]
    have key : ∀ (t : K) (y : Fin (m+1) → K), eval (fun i => t * y i) top = t ^ d * eval y top := by
      intro t y
      rw [eval_eq, eval_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hdeg : ∑ i ∈ s.support, s i = d := by
        have := hhom (mem_support_iff.1 hs)
        rw [Finsupp.weight_apply] at this
        simpa [Finsupp.sum] using this
      simp only [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
      ring
    rw [← hscale, key, h0, mul_zero]
  obtain ⟨c, hc⟩ := hpt
  refine ⟨c, ?_⟩
  set G := fun j : Fin m => F j.castSucc - c j • F (Fin.last m) with hG
  set R := Algebra.adjoin K (Set.range G) with hR
  have hGR : ∀ j, G j ∈ R := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let w : Fin (m+1) → Polynomial R := Fin.snoc
    (fun j => Polynomial.C ⟨G j, hGR j⟩ + Polynomial.C (algebraMap K R (c j)) * Polynomial.X) Polynomial.X
  let P : Polynomial R := aeval w p
  have hP : Polynomial.aeval (F (Fin.last m)) P = 0 := by
    have : ((Polynomial.aeval (R := R) (F (Fin.last m))).restrictScalars K).comp (aeval w) = aeval F := by
      apply algHom_ext
      intro i
      induction i using Fin.lastCases with
      | last => simp [w]
      | cast j =>
        simp only [AlgHom.comp_apply, aeval_X, AlgHom.restrictScalars_apply, w, Fin.snoc_castSucc,
          map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [← IsScalarTower.algebraMap_apply K R B]
        change G j + algebraMap K B (c j) * F (Fin.last m) = F j.castSucc
        simp [hG, Algebra.smul_def]
    have := congrArg (fun g => g p) this
    simpa [P] using this.trans hp0
  -- leading coefficient of P
  have hw : ∀ i, (w i).natDegree ≤ 1 := by
    intro i
    induction i using Fin.lastCases with
    | last => simp only [w, Fin.snoc_last]; exact Polynomial.natDegree_X_le
    | cast j =>
      simp only [w, Fin.snoc_castSucc]
      refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_X_le
  have hw1 : ∀ i, (w i).coeff 1 = algebraMap K R ((Fin.snoc c (1:K) : Fin (m+1) → K) i) := by
    intro i
    induction i using Fin.lastCases with
    | last => simp [w]
    | cast j => simp [w, Polynomial.coeff_C]
  have hprod : ∀ s : Fin (m+1) →₀ ℕ,
      (∏ i ∈ s.support, w i ^ s i).natDegree ≤ ∑ i ∈ s.support, s i ∧
      (∏ i ∈ s.support, w i ^ s i).coeff (∑ i ∈ s.support, s i)
        = algebraMap K R (∏ i ∈ s.support, (Fin.snoc c (1:K) : Fin (m+1) → K) i ^ s i) := by
    intro s
    have hpow : ∀ i, (w i ^ s i).natDegree ≤ s i := fun i =>
      le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (s i) (hw i))
    refine ⟨le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum (fun i _ => hpow i)), ?_⟩
    rw [coeff_prod_sum _ _ _ (fun i _ => hpow i), map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have := Polynomial.coeff_pow_of_natDegree_le (m := s i) (hw i)
    rw [mul_one] at this
    rw [this, hw1, map_pow]
  have hPsum : P = ∑ s ∈ p.support, Polynomial.C (algebraMap K R (coeff s p)) * ∏ i ∈ s.support, w i ^ s i := by
    show aeval w p = _
    rw [aeval_def, eval₂_eq]
    rfl
  have hsdeg : ∀ s ∈ p.support, ∑ i ∈ s.support, s i ≤ d := by
    intro s hs
    exact le_totalDegree hs
  have hPdeg : P.natDegree ≤ d := by
    rw [hPsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (hprod s).1 (hsdeg s hs))
  have hPd : P.coeff d = algebraMap K R (eval (Fin.snoc c (1:K) : Fin (m+1) → K) top) := by
    have htopsum : eval (Fin.snoc c (1:K) : Fin (m+1) → K) top
        = ∑ s ∈ p.support, if ∑ i ∈ s.support, s i = d then
            coeff s p * ∏ i ∈ s.support, (Fin.snoc c (1:K) : Fin (m+1) → K) i ^ s i else 0 := by
      rw [htop, homogeneousComponent_apply, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finsupp.degree_apply]
      split_ifs with h1
      · rw [eval_monomial]; rfl
      · rfl
    rw [hPsum, Polynomial.finsetSum_coeff, htopsum, map_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [Polynomial.coeff_C_mul]
    split_ifs with h1
    · rw [← h1, (hprod s).2, map_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero, map_zero]
      exact lt_of_le_of_lt (hprod s).1 (lt_of_le_of_ne (hsdeg s hs) h1)
  set a := eval (Fin.snoc c (1:K) : Fin (m+1) → K) top with ha
  refine ⟨Polynomial.C (algebraMap K R a⁻¹) * P, ?_, ?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) hPdeg
    · rw [Polynomial.coeff_C_mul, hPd, ← map_mul, inv_mul_cancel₀ hc, map_one]
  · change Polynomial.aeval (F (Fin.last m)) (Polynomial.C (algebraMap K R a⁻¹) * P) = 0
    rw [map_mul, hP, mul_zero]

theorem noether [Infinite K] {B : Type} [CommRing B] [Nontrivial B] [Algebra K B] : ∀ (m : ℕ) (F : Fin m → B),
    ∃ (r : ℕ) (c : Fin r → Fin m → K), r ≤ m ∧
      AlgebraicIndependent K (fun k => ∑ j, c k j • F j) ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range (fun k => ∑ j, c k j • F j))) (F j) := by
  classical
  have self : ∀ (m : ℕ) (F : Fin m → B), AlgebraicIndependent K F →
      ∃ (r : ℕ) (c : Fin r → Fin m → K), r ≤ m ∧
      AlgebraicIndependent K (fun k => ∑ j, c k j • F j) ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range (fun k => ∑ j, c k j • F j))) (F j) := by
    intro m F h
    have e : (fun k : Fin m => ∑ j, (if k = j then (1:K) else 0) • F j) = F := by
      funext k; simp [ite_smul]
    refine ⟨m, fun k j => if k = j then 1 else 0, le_rfl, ?_, ?_⟩
    · rw [e]; exact h
    · intro j; rw [e]
      exact isIntegral_algebraMap (R := Algebra.adjoin K (Set.range F)) (A := B)
        (x := ⟨F j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  intro m
  induction m with
  | zero =>
    intro F
    by_cases h : AlgebraicIndependent K F
    · exact self 0 F h
    · exact absurd (algebraicIndependent_empty_type_iff.2 (algebraMap K B).injective) h
  | succ m ih =>
    intro F
    by_cases h : AlgebraicIndependent K F
    · exact self _ F h
    obtain ⟨c, hc⟩ := integral_last F h
    set G := fun j : Fin m => F j.castSucc - c j • F (Fin.last m) with hG
    obtain ⟨r, e, hr, hind, hint⟩ := ih G
    let e' : Fin r → Fin (m+1) → K := fun k => Fin.snoc (e k) (-∑ j, e k j * c j)
    have heq : (fun k => ∑ j, e' k j • F j) = (fun k => ∑ j, e k j • G j) := by
      funext k
      rw [Fin.sum_univ_castSucc]
      simp only [e', Fin.snoc_castSucc, Fin.snoc_last, hG, smul_sub, Finset.sum_sub_distrib,
        neg_smul, Finset.sum_smul, smul_smul]
      rw [sub_eq_add_neg]
    refine ⟨r, e', Nat.le_succ_of_le hr, ?_, ?_⟩
    · rw [heq]; exact hind
    · intro j
      rw [heq]
      set S := Algebra.adjoin K (Set.range (fun k => ∑ j, e k j • G j)) with hS
      have hGint : ∀ x ∈ Algebra.adjoin K (Set.range G), IsIntegral S x := by
        intro x hx
        induction hx using Algebra.adjoin_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hint i
        | algebraMap a =>
          rw [IsScalarTower.algebraMap_apply K S B]; exact isIntegral_algebraMap
        | add x y _ _ hx hy => exact hx.add hy
        | mul x y _ _ hx hy => exact hx.mul hy
      have hlast : IsIntegral S (F (Fin.last m)) := by
        let T := Algebra.adjoin K (Set.range G)
        let U : Subalgebra S B := integralClosure S B
        have hTU : ∀ t : T, (t : B) ∈ U := fun t => hGint _ t.2
        let φ : T →+* U := (T.val.toRingHom).codRestrict U.toSubring hTU
        obtain ⟨q, hq, hqe⟩ := hc
        have hFU : IsIntegral U (F (Fin.last m)) := by
          refine ⟨q.map φ, hq.map φ, ?_⟩
          rw [Polynomial.eval₂_map]
          exact hqe
        haveI : Algebra.IsIntegral S U := integralClosure.AlgebraIsIntegral
        exact isIntegral_trans (R := S) (A := U) _ hFU
      induction j using Fin.lastCases with
      | last => exact hlast
      | cast j =>
        have : F j.castSucc = G j + c j • F (Fin.last m) := by simp [hG]
        rw [this]
        refine (hGint _ (Algebra.subset_adjoin ⟨j, rfl⟩)).add ?_
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply K S B]
        exact isIntegral_algebraMap.mul hlast

/- ### counting monomials -/

noncomputable def monos (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) : Finset (σ →₀ ℕ) :=
  (Finset.univ : Finset (Sym (Option σ) N)).image
    (fun s => Multiset.toFinsupp (s.1.filterMap id))

theorem mem_monos {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (a : σ →₀ ℕ) :
    a ∈ monos σ N ↔ Multiset.card (Finsupp.toMultiset a) ≤ N := by
  classical
  unfold monos
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, -, rfl⟩
    rw [Multiset.toFinsupp_toMultiset]
    refine le_trans ?_ (le_of_eq s.2)
    induction (s.1) using Multiset.induction with
    | empty => simp
    | cons x t ih =>
      cases x with
      | none => simp; omega
      | some x => simp; omega
  · intro h
    refine ⟨⟨(Finsupp.toMultiset a).map some
        + Multiset.replicate (N - Multiset.card (Finsupp.toMultiset a)) none, ?_⟩,
      Finset.mem_univ _, ?_⟩
    · rw [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]; omega
    · change Multiset.toFinsupp (Multiset.filterMap id (_ + _)) = a
      have h1 : ∀ t : Multiset σ, Multiset.filterMap id (t.map some) = t := by
        intro t; rw [Multiset.filterMap_map]
        exact Multiset.filterMap_some t
      have h2 : ∀ k, Multiset.filterMap id (Multiset.replicate k (none : Option σ)) = 0 := by
        intro k; induction k with
        | zero => simp
        | succ k ih => rw [Multiset.replicate_succ, Multiset.filterMap_cons_none _ _ (by rfl), ih]
      rw [Multiset.filterMap_add, h1, h2, add_zero, Finsupp.toMultiset_toFinsupp]

theorem card_monos (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) :
    (monos σ N).card = (Fintype.card σ + N).choose N := by
  classical
  unfold monos
  rw [Finset.card_image_of_injective, Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_option]
  · congr 1; omega
  · intro s t h
    have h' := Multiset.toFinsupp.injective h
    apply Subtype.ext
    have recon : ∀ u : Multiset (Option σ),
        u = (u.filterMap id).map some + Multiset.replicate (Multiset.card u - Multiset.card (u.filterMap id)) none
          ∧ Multiset.card (u.filterMap id) ≤ Multiset.card u := by
      intro u
      induction u using Multiset.induction with
      | empty => simp
      | cons x u ih =>
        obtain ⟨ih1, ih2⟩ := ih
        cases x with
        | none =>
          rw [Multiset.filterMap_cons_none _ _ (by rfl)]
          refine ⟨?_, by rw [Multiset.card_cons]; omega⟩
          rw [Multiset.card_cons, Nat.succ_sub ih2, Multiset.replicate_succ, Multiset.add_cons, ← ih1]
        | some x =>
          rw [Multiset.filterMap_cons_some _ _ _ (b := x) (by rfl)]
          refine ⟨?_, by rw [Multiset.card_cons, Multiset.card_cons]; omega⟩
          rw [Multiset.card_cons, Multiset.card_cons, Nat.succ_sub_succ, Multiset.map_cons,
            Multiset.cons_add, ← ih1]
    change s.1.filterMap id = t.1.filterMap id at h'
    rw [(recon s.1).1, (recon t.1).1, h', s.2, t.2]

theorem totalDegree_le_of_monos {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (p : MvPolynomial σ K)
    (h : p.support ⊆ monos σ N) : p.totalDegree ≤ N := by
  refine Finset.sup_le (fun a ha => ?_)
  have := (mem_monos a).1 (h ha)
  rwa [Finsupp.card_toMultiset] at this

theorem support_subset_monos {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ} (p : MvPolynomial σ K)
    (h : p.totalDegree ≤ N) : p.support ⊆ monos σ N := by
  intro a ha
  rw [mem_monos, Finsupp.card_toMultiset]
  exact le_trans (le_totalDegree ha) h

/-- more monomials in the source than in the target -/
theorem count_lt (r D : ℕ) (hD : 0 < D) :
    (r + 1 + ((r+2) * D ^ (r+1)) * D).choose (((r+2) * D ^ (r+1)) * D)
      < (r + 2 + (r+2) * D ^ (r+1)).choose ((r+2) * D ^ (r+1)) := by
  set N := (r+2) * D ^ (r+1) with hN
  rw [Nat.choose_symm_add.symm, Nat.choose_symm_add.symm]
  -- now: choose (r+1 + N*D) (r+1) < choose (r+2 + N) (r+2)
  have hA : (r+1 + N*D).choose (r+1) * (r+1).factorial = ∏ j ∈ Finset.range (r+1), (N*D + 1 + j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.ascFactorial_eq_prod_range]
    have := Nat.add_descFactorial_eq_ascFactorial (N*D) (r+1)
    rw [add_comm (r+1)]; exact this
  have hB : (r+2 + N).choose (r+2) * (r+2).factorial = ∏ j ∈ Finset.range (r+2), (N + 1 + j) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.ascFactorial_eq_prod_range]
    have := Nat.add_descFactorial_eq_ascFactorial N (r+2)
    rw [add_comm (r+2)]; exact this
  have key : (∏ j ∈ Finset.range (r+1), (N*D + 1 + j)) * (r+2)
      < ∏ j ∈ Finset.range (r+2), (N + 1 + j) := by
    have h1 : (∏ j ∈ Finset.range (r+1), (N*D + 1 + j)) ≤ D^(r+1) * ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1)) := by
      have : D^(r+1) * ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))
          = ∏ j ∈ Finset.range (r+1), D * (N + 1 + (j+1)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [this]
      refine Finset.prod_le_prod' (fun j _ => ?_)
      have : 1 + j ≤ D * (1 + (j+1)) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hD)
      nlinarith
    rw [Finset.prod_range_succ' (fun j => N + 1 + j) (r+1)]
    have hpos : 0 < ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1)) :=
      Finset.prod_pos (fun j _ => by omega)
    calc (∏ j ∈ Finset.range (r+1), (N*D + 1 + j)) * (r+2)
        ≤ (D^(r+1) * ∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))) * (r+2) := Nat.mul_le_mul_right _ h1
      _ = (∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))) * N := by rw [hN]; ring
      _ < (∏ j ∈ Finset.range (r+1), (N + 1 + (j+1))) * (N + 1 + 0) :=
          Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← hA, ← hB] at key
  have hf : (r+2).factorial = (r+2) * (r+1).factorial := Nat.factorial_succ (r+1)
  rw [hf] at key
  have : (r+1 + N*D).choose (r+1) * ((r+2) * (r+1).factorial)
      < (r+2 + N).choose (r+2) * ((r+2) * (r+1).factorial) := by
    refine lt_of_eq_of_lt ?_ key
    ring
  exact lt_of_mul_lt_mul_right this (Nat.zero_le _)

/-- a nonzero annihilator of small degree, by counting -/
theorem exists_annihilator {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (φ : σ → MvPolynomial τ K) (D N : ℕ) (hφ : ∀ i, (φ i).totalDegree ≤ D)
    (hcount : (Fintype.card τ + N * D).choose (N * D) < (Fintype.card σ + N).choose N) :
    ∃ P : MvPolynomial σ K, P ≠ 0 ∧ P.totalDegree ≤ N ∧ aeval φ P = 0 := by
  classical
  let S := restrictSupport K (monos σ N : Set (σ →₀ ℕ))
  let T := restrictSupport K (monos τ (N*D) : Set (τ →₀ ℕ))
  have hmap : ∀ P ∈ S, aeval φ P ∈ T := by
    intro P hP
    have hdeg : P.totalDegree ≤ N := totalDegree_le_of_monos P (Finset.coe_subset.1 hP)
    have : (aeval φ P).totalDegree ≤ N * D := by
      rw [aeval_def, eval₂_eq]
      refine le_trans (totalDegree_finsetSum_le (d := N*D) (fun s hs => ?_)) le_rfl
      refine le_trans (totalDegree_mul _ _) ?_
      rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
      refine le_trans (totalDegree_finset_prod _ _) ?_
      have hs' : ∑ i ∈ s.support, s i ≤ N := le_trans (le_totalDegree hs) hdeg
      calc ∑ i ∈ s.support, (φ i ^ s i).totalDegree ≤ ∑ i ∈ s.support, s i * D :=
            Finset.sum_le_sum (fun i _ => le_trans (totalDegree_pow _ _) (Nat.mul_le_mul_left _ (hφ i)))
        _ = (∑ i ∈ s.support, s i) * D := by rw [Finset.sum_mul]
        _ ≤ N * D := Nat.mul_le_mul_right _ hs'
    exact Finset.coe_subset.2 (support_subset_monos _ this)
  let L : S →ₗ[K] T := ((aeval φ).toLinearMap.domRestrict S).codRestrict T (fun P => hmap _ P.2)
  have bS : Module.Basis (monos σ N : Set (σ →₀ ℕ)) K S := basisRestrictSupport K _
  have bT : Module.Basis (monos τ (N*D) : Set (τ →₀ ℕ)) K T := basisRestrictSupport K _
  haveI : Module.Finite K S := Module.Finite.of_basis bS
  haveI : Module.Finite K T := Module.Finite.of_basis bT
  have hS : Module.finrank K S = (Fintype.card σ + N).choose N := by
    rw [Module.finrank_eq_card_basis bS, ← card_monos σ N]
    simp
  have hT : Module.finrank K T = (Fintype.card τ + N*D).choose (N*D) := by
    rw [Module.finrank_eq_card_basis bT, ← card_monos τ (N*D)]
    simp
  have : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [hS, hT]; exact hcount)
  obtain ⟨⟨P, hP⟩, hker, hne⟩ := (Submodule.ne_bot_iff _).1 this
  refine ⟨P, fun h => hne (Subtype.ext h), totalDegree_le_of_monos P (Finset.coe_subset.1 hP), ?_⟩
  exact congrArg Subtype.val (LinearMap.mem_ker.1 hker)

/- ### an annihilator of small degree for the original system -/

/-- exchange the two layers of variables -/
noncomputable def swapVars (R σ τ : Type) [CommRing R] :
    MvPolynomial σ (MvPolynomial τ R) ≃ₐ[R] MvPolynomial τ (MvPolynomial σ R) :=
  ((sumAlgEquiv R σ τ).symm.trans (renameEquiv R (Equiv.sumComm σ τ))).trans (sumAlgEquiv R τ σ)

theorem swapVars_CC (R σ τ : Type) [CommRing R] (c : R) : swapVars R σ τ (C (C c)) = C (C c) :=
  (swapVars R σ τ).commutes c

theorem swapVars_CX (R σ τ : Type) [CommRing R] (i : τ) : swapVars R σ τ (C (X i)) = X i := by
  unfold swapVars
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, sumAlgEquiv_symm_C_X, renameEquiv_apply, rename_X]
  exact sumAlgEquiv_X_inl _ _ _ _

theorem swapVars_X (R σ τ : Type) [CommRing R] (i : σ) : swapVars R σ τ (X i) = C (X i) := by
  unfold swapVars
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, sumAlgEquiv_symm_X, renameEquiv_apply, rename_X]
  exact sumAlgEquiv_X_inr _ _ _ _

theorem coeff_swapVars (R σ τ : Type) [CommRing R] (q : MvPolynomial σ (MvPolynomial τ R))
    (s : σ →₀ ℕ) (t : τ →₀ ℕ) : coeff s (coeff t (swapVars R σ τ q)) = coeff t (coeff s q) := by
  classical
  induction q using MvPolynomial.induction_on' with
  | monomial a b =>
    induction b using MvPolynomial.induction_on' with
    | monomial c d =>
      have h : swapVars R σ τ (monomial a (monomial c d)) = monomial c (monomial a d) := by
        have e1 : ∀ (σ' τ' : Type) (a : σ' →₀ ℕ) (c : τ' →₀ ℕ),
            (monomial a (monomial c d) : MvPolynomial σ' (MvPolynomial τ' R))
              = C (C d) * C (∏ i ∈ c.support, X i ^ c i) * ∏ i ∈ a.support, X i ^ a i := by
          intro σ' τ' a c
          rw [monomial_eq, monomial_eq, map_mul]; rfl
        rw [e1 σ τ a c, e1 τ σ c a, map_mul, map_mul, swapVars_CC]
        simp only [map_prod, map_pow, swapVars_CX, swapVars_X]
        ring
      rw [h]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]
    | add p q hp hq =>
      simp only [map_add, coeff_add] at hp hq ⊢
      rw [hp, hq]
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_small_relation {n r Δ : ℕ} (g : Fin r → MvPolynomial (Fin n) K)
    (hg : AlgebraicIndependent K g) (f : MvPolynomial (Fin n) K) (hΔ : 0 < Δ)
    (hgd : ∀ k, (g k).totalDegree ≤ Δ) (hfd : f.totalDegree + 1 ≤ Δ)
    (hf : IsIntegral (Algebra.adjoin K (Set.range g)) f) :
    ∃ P : MvPolynomial (Fin r ⊕ Fin 2) K, P ≠ 0 ∧ P.totalDegree ≤ (r+2) * Δ^(r+1) ∧
      aeval (Sum.elim (fun k => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (g k))
        (fun j : Fin 2 => if j = 0 then X (Sum.inr ())
          else 1 - X (Sum.inr ()) * rename Sum.inl f)) P = 0 := by
  classical
  let L := FractionRing (MvPolynomial (Fin n) K)
  let ι : MvPolynomial (Fin n) K →ₐ[K] L := IsScalarTower.toAlgHom K _ L
  have hι : Function.Injective ι := IsFractionRing.injective (MvPolynomial (Fin n) K) L
  let G : Fin r → L := fun k => ι (g k)
  let x : Fin n → L := fun i => ι (X i)
  have hGind : AlgebraicIndependent K G := hg.map' hι
  have hxind : AlgebraicIndependent K x := (algebraicIndependent_X (Fin n) K).map' hι
  have hfr : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L := by
    refine ⟨fun z => ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) K) z
    have hmem : ∀ p : MvPolynomial (Fin n) K, ι p ∈ Algebra.adjoin K (Set.range x) := by
      intro p
      rw [Algebra.adjoin_range_eq_range_aeval K x]
      refine ⟨p, ?_⟩
      have : aeval (R := K) x = ι := algHom_ext (fun i => by simp [x])
      exact congrArg (fun h => h p) this
    have h1 : IsAlgebraic (Algebra.adjoin K (Set.range x)) (ι a) :=
      isAlgebraic_algebraMap (⟨ι a, hmem a⟩ : Algebra.adjoin K (Set.range x))
    have h2 : IsAlgebraic (Algebra.adjoin K (Set.range x)) (ι b)⁻¹ :=
      (isAlgebraic_algebraMap (⟨ι b, hmem b⟩ : Algebra.adjoin K (Set.range x))).inv
    rw [div_eq_mul_inv]
    exact h1.mul h2
  have htrdeg : Algebra.trdeg K L = n := by
    have hB : IsTranscendenceBasis K x := by
      rw [hxind.isTranscendenceBasis_iff_isAlgebraic]; exact hfr
    have := hB.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin] at this
    exact this.symm
  have hrn : r ≤ n := by
    have := hGind.cardinalMk_le_trdeg
    rw [htrdeg, Cardinal.mk_fin] at this
    exact_mod_cast this
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range G ∪ Set.range x)) L := by
    have hle : Algebra.adjoin K (Set.range x) ≤ Algebra.adjoin K (Set.range G ∪ Set.range x) :=
      Algebra.adjoin_mono Set.subset_union_right
    refine ⟨fun z => ?_⟩
    letI := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : IsScalarTower (Algebra.adjoin K (Set.range x))
        (Algebra.adjoin K (Set.range G ∪ Set.range x)) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact (hfr.isAlgebraic z).extendScalars (Subalgebra.inclusion_injective hle)
  have hGon : AlgebraicIndepOn K id (Set.range G) := hGind.coe_range
  obtain ⟨Bs, hGB, hBt, hB⟩ := exists_isTranscendenceBasis_between (R := K) (A := L)
    (Set.range G) (Set.range G ∪ Set.range x) Set.subset_union_left hGon
  have hBcard : Cardinal.mk Bs = n := by
    have := hB.cardinalMk_eq_trdeg; rwa [htrdeg] at this
  have hBfin : Bs.Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hBcard]; exact Cardinal.natCast_lt_aleph0
  let S : Finset (Fin n) := Finset.univ.filter (fun i => x i ∈ Bs ∧ x i ∉ Set.range G)
  have hxinj : Function.Injective x := hxind.injective
  have hdiff : Bs \ Set.range G = x '' (S : Set (Fin n)) := by
    ext z
    constructor
    · rintro ⟨hzB, hzG⟩
      rcases hBt hzB with h | ⟨i, rfl⟩
      · exact absurd h hzG
      · exact ⟨i, by simp only [S, Finset.coe_filter, Finset.mem_univ, true_and]; exact ⟨hzB, hzG⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      simp only [S, Finset.coe_filter, Finset.mem_univ, true_and] at hi
      exact hi
  have hScard : S.card = n - r := by
    have h1 : (Bs \ Set.range G).ncard = S.card := by
      rw [hdiff, Set.ncard_image_of_injective _ hxinj, Set.ncard_coe_finset]
    have h2 : Bs.ncard = n := by
      rw [← Nat.card_coe_set_eq, Nat.card, hBcard, Cardinal.toNat_natCast]
    have h3 : (Set.range G).ncard = r := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hGind.injective, Set.ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← h1, Set.ncard_sdiff hGB (Set.finite_range G), h2, h3]
  have hTcard : (Sᶜ).card = r := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]; omega
  -- independence of g and the x_S
  have hind : AlgebraicIndependent K (Sum.elim g (fun i : {i // i ∈ S} => (X i.1 : MvPolynomial (Fin n) K))) := by
    apply AlgebraicIndependent.of_comp ι
    have hmem : ∀ s : Fin r ⊕ {i // i ∈ S},
        (ι ∘ Sum.elim g (fun i : {i // i ∈ S} => (X i.1 : MvPolynomial (Fin n) K))) s ∈ Bs := by
      rintro (k | i)
      · exact hGB ⟨k, rfl⟩
      · have := i.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this.1
    have hinj : Function.Injective (fun s => (⟨_, hmem s⟩ : Bs)) := by
      rintro (k | i) (k' | i') h
      · exact congrArg Sum.inl (hGind.injective (Subtype.ext_iff.1 h))
      · have := i'.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd ⟨k, Subtype.ext_iff.1 h⟩ this.2
      · have := i.2; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact absurd ⟨k', (Subtype.ext_iff.1 h).symm⟩ this.2
      · exact congrArg Sum.inr (Subtype.ext (hxinj (Subtype.ext_iff.1 h)))
    have := hB.1.comp _ hinj
    exact this
  -- add the new variable u
  let E := MvPolynomial (Fin n ⊕ Unit) K
  let ren : MvPolynomial (Fin n) K →ₐ[K] E := rename Sum.inl
  let u : E := X (Sum.inr ())
  let v : E := 1 - u * ren f
  let xS : {i // i ∈ S} → E := fun i => X (Sum.inl i.1)
  let gu : Fin r ⊕ Unit → E := Sum.elim (fun k => ren (g k)) (fun _ => u)
  have hind2 : AlgebraicIndependent K (Sum.elim gu xS) := by
    let w : (Fin r ⊕ {i // i ∈ S}) ⊕ Unit → E :=
      Sum.elim (fun s => ren (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s)) (fun _ => u)
    have hw : AlgebraicIndependent K w := by
      let e1 : MvPolynomial (Fin n ⊕ Unit) K ≃ₐ[K] MvPolynomial Unit (MvPolynomial (Fin n) K) :=
        (renameEquiv K (Equiv.sumComm (Fin n) Unit)).trans (sumAlgEquiv K Unit (Fin n))
      apply AlgebraicIndependent.of_comp e1.toAlgHom
      have : (e1.toAlgHom ∘ w) = Sum.elim
          (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K))
            (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s))
          (fun _ : Unit => X ()) := by
        funext s
        rcases s with s | s
        · have : e1.toAlgHom.comp ren = IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
              (MvPolynomial Unit (MvPolynomial (Fin n) K)) := by
            apply algHom_ext
            intro i
            simp [e1, ren, sumAlgEquiv_X_inr, MvPolynomial.algebraMap_eq]
          exact congrArg (fun h => h (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s)) this
        · simp [w, u, e1, sumAlgEquiv_X_inl]
      rw [this]
      have hX : AlgebraicIndependent (MvPolynomial (Fin n) K)
          (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K))) :=
        algebraicIndependent_X Unit (MvPolynomial (Fin n) K)
      have h3 := hind.sumElim_comp hX
      have h4 := h3.comp _ (Equiv.sumComm _ _).injective
      have e : (Sum.elim (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K)))
            (algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) ∘
              Sum.elim g (fun i : {i // i ∈ S} => (X i.1 : MvPolynomial (Fin n) K))))
          ∘ (Equiv.sumComm (Fin r ⊕ {i // i ∈ S}) Unit)
          = Sum.elim (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K))
              (Sum.elim g (fun i : {i // i ∈ S} => X i.1) s)) (fun _ : Unit => X ()) := by
        funext s; rcases s with s | s <;> rfl
      rwa [e] at h4
    have : Sum.elim gu xS = w ∘ (Sum.elim (Sum.elim (fun k => Sum.inl (Sum.inl k)) (fun _ => Sum.inr ()))
        (fun i => Sum.inl (Sum.inr i))) := by
      funext s
      rcases s with (k | _) | i
      · rfl
      · rfl
      · exact (rename_X _ _).symm
    rw [this]
    refine hw.comp _ ?_
    rintro ((a | a) | a) ((b | b) | b) h <;> simp_all
  have hxSind : AlgebraicIndependent (Algebra.adjoin K (Set.range gu)) xS := by
    have h3 : AlgebraicIndependent K (Sum.elim xS gu) := by
      have := hind2.comp _ (Equiv.sumComm {i // i ∈ S} (Fin r ⊕ Unit)).injective
      have e : Sum.elim gu xS ∘ (Equiv.sumComm {i // i ∈ S} (Fin r ⊕ Unit)) = Sum.elim xS gu := by
        funext s; rcases s with s | s <;> rfl
      rwa [e] at this
    exact (AlgebraicIndependent.sumElim_iff.1 h3).2
  -- v is algebraic over K[g,u]
  set B0 := Algebra.adjoin K (Set.range gu) with hB0
  have hvint : IsIntegral B0 v := by
    have hu : u ∈ B0 := Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩
    have hfint : IsIntegral B0 (ren f) := by
      have hmem : ∀ a ∈ Algebra.adjoin K (Set.range g), ren a ∈ B0 := by
        intro a ha
        induction ha using Algebra.adjoin_induction with
        | mem y hy => obtain ⟨k, rfl⟩ := hy; exact Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩
        | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
        | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
        | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
      let φ : Algebra.adjoin K (Set.range g) →+* B0 :=
        (ren.toRingHom.comp (Algebra.adjoin K (Set.range g)).val.toRingHom).codRestrict B0.toSubring
          (fun a => hmem _ a.2)
      obtain ⟨p, hp, hpe⟩ := hf
      refine ⟨p.map φ, hp.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have : (algebraMap B0 E).comp φ = ren.toRingHom.comp
          (algebraMap (Algebra.adjoin K (Set.range g)) (MvPolynomial (Fin n) K)) := rfl
      rw [this]
      have h2 := Polynomial.hom_eval₂ p
        (algebraMap (Algebra.adjoin K (Set.range g)) (MvPolynomial (Fin n) K)) ren.toRingHom f
      rw [hpe, map_zero] at h2
      exact h2.symm
    have huint : IsIntegral B0 u := isIntegral_algebraMap (x := (⟨u, hu⟩ : B0))
    exact isIntegral_one.sub (huint.mul hfint)
  set B1 := Algebra.adjoin B0 ({v} : Set E) with hB1
  haveI hB1int : Algebra.IsIntegral B0 B1 :=
    Algebra.IsIntegral.adjoin (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hvint)
  have hxS1 : AlgebraicIndependent B1 xS := hxSind.extendScalars B1
  -- counting over the field K(x_S)
  let A := MvPolynomial {i // i ∈ S} K
  let F := FractionRing A
  let T := {i // i ∉ S}
  let split : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial T A :=
    (renameEquiv K ((Equiv.sumCompl (fun i => i ∈ S)).symm.trans (Equiv.sumComm _ _))).trans
      (sumAlgEquiv K T {i // i ∈ S})
  have hsplitS : ∀ i : {i // i ∈ S}, split (X i.1) = C (X i) := by
    intro i
    have : (Equiv.sumCompl (fun i => i ∈ S)).symm i.1 = Sum.inl i := Equiv.sumCompl_symm_apply_of_pos i.2
    simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.trans_apply, this, Equiv.sumComm_apply, Sum.swap_inl]
    apply sumAlgEquiv_X_inr
  have hsplitT : ∀ i : T, split (X i.1) = X i := by
    intro i
    have : (Equiv.sumCompl (fun i => i ∈ S)).symm i.1 = Sum.inr i := Equiv.sumCompl_symm_apply_of_neg i.2
    simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.trans_apply, this, Equiv.sumComm_apply, Sum.swap_inr]
    apply sumAlgEquiv_X_inl
  have hsplitdeg : ∀ p : MvPolynomial (Fin n) K, (split p).totalDegree ≤ p.totalDegree := by
    intro p
    have hX : ∀ i, (split (X i)).totalDegree ≤ 1 := by
      intro i
      by_cases hi : i ∈ S
      · rw [hsplitS ⟨i, hi⟩, totalDegree_C]; exact Nat.zero_le _
      · rw [hsplitT ⟨i, hi⟩, totalDegree_X]
    have hsum : split p = ∑ s ∈ p.support, C (C (coeff s p)) * ∏ i ∈ s.support, split (X i) ^ s i := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
      simp only [map_pow]
      congr 1
      exact split.commutes (coeff s p)
    rw [hsum]
    refine totalDegree_finsetSum_le (fun s hs => ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    refine le_trans (totalDegree_finset_prod _ _) ?_
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_totalDegree hs)
    refine le_trans (totalDegree_pow _ _) ?_
    exact le_trans (Nat.mul_le_mul_left _ (hX i)) (le_of_eq (mul_one _))
  let τ := T ⊕ Unit
  let toF : MvPolynomial T A →+* MvPolynomial τ F :=
    (rename (R := F) (Sum.inl : T → τ)).toRingHom.comp (MvPolynomial.map (algebraMap A F))
  have htoFdeg : ∀ p : MvPolynomial (Fin n) K, (toF (split p)).totalDegree ≤ p.totalDegree := by
    intro p
    refine le_trans (totalDegree_rename_le _ _) (le_trans ?_ (hsplitdeg p))
    exact Finset.sup_mono (support_map_subset _ _)
  let φF : Fin r ⊕ Fin 2 → MvPolynomial τ F :=
    Sum.elim (fun k => toF (split (g k)))
      (fun j : Fin 2 => if j = 0 then X (Sum.inr ()) else 1 - X (Sum.inr ()) * toF (split f))
  have hφF : ∀ i, (φF i).totalDegree ≤ Δ := by
    rintro (k | j)
    · exact le_trans (htoFdeg _) (hgd k)
    · fin_cases j
      · simp [φF, totalDegree_X]; omega
      · simp only [φF, Fin.mk_one, Sum.elim_inr, one_ne_zero, if_false]
        refine le_trans (totalDegree_sub _ _) (max_le (by simp) ?_)
        refine le_trans (totalDegree_mul _ _) ?_
        rw [totalDegree_X, add_comm]
        exact le_trans (Nat.add_le_add_right (htoFdeg _) 1) hfd
  have hcardτ : Fintype.card τ = r + 1 := by
    have : Fintype.card T = r := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, ← Finset.card_compl]
      exact hTcard
    simp [τ, this]
  have hcardσ : Fintype.card (Fin r ⊕ Fin 2) = r + 2 := by simp
  obtain ⟨P, hP0, hPd, hPe⟩ := exists_annihilator φF Δ ((r+2) * Δ^(r+1)) hφF
    (by rw [hcardτ, hcardσ]; exact count_lt r Δ hΔ)
  -- clear denominators
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (P.support.image (fun s => coeff s P))
  have hrange : C (algebraMap A F (d : A)) * P ∈ Set.range (MvPolynomial.map (σ := Fin r ⊕ Fin 2) (algebraMap A F)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨s, hs, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_C_mul]
    have hsP : s ∈ P.support := by
      rw [mem_support_iff] at hs ⊢
      rw [coeff_C_mul] at hs
      exact right_ne_zero_of_mul hs
    obtain ⟨a, ha⟩ := hd _ (Finset.mem_image_of_mem _ hsP)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  obtain ⟨P', hP'⟩ := hrange
  have hinjAF : Function.Injective (algebraMap A F) := IsFractionRing.injective A F
  have hd0 : algebraMap A F (d : A) ≠ 0 :=
    (map_ne_zero_iff _ hinjAF).2 (nonZeroDivisors.coe_ne_zero d)
  have hP'0 : P' ≠ 0 := by
    intro h
    rw [h, map_zero] at hP'
    exact (mul_ne_zero ((map_ne_zero_iff _ (C_injective _ _)).2 hd0) hP0) hP'.symm
  have hP'supp : P'.support ⊆ P.support := by
    intro s hs
    rw [mem_support_iff] at hs ⊢
    intro h
    apply hs
    apply hinjAF
    have := congrArg (coeff s) hP'
    rwa [coeff_map, coeff_C_mul, h, mul_zero, ← map_zero (algebraMap A F)] at this
  have hP'd : P'.totalDegree ≤ (r+2) * Δ^(r+1) := le_trans (Finset.sup_mono hP'supp) hPd
  -- the relation over A, transported back
  let φA : Fin r ⊕ Fin 2 → MvPolynomial τ A :=
    Sum.elim (fun k => rename Sum.inl (split (g k)))
      (fun j : Fin 2 => if j = 0 then X (Sum.inr ()) else 1 - X (Sum.inr ()) * rename Sum.inl (split f))
  have hmapφ : ∀ i, MvPolynomial.map (algebraMap A F) (φA i) = φF i := by
    rintro (k | j)
    · simp [φA, φF, toF, map_rename]
    · fin_cases j
      · simp [φA, φF]
      · simp [φA, φF, toF, map_rename]
  have hPA : aeval φA P' = 0 := by
    apply MvPolynomial.map_injective (algebraMap A F) hinjAF
    rw [map_zero]
    have hh : (MvPolynomial.map (σ := τ) (algebraMap A F)).comp (aeval (R := A) φA).toRingHom
        = (aeval (R := F) φF).toRingHom.comp (MvPolynomial.map (σ := Fin r ⊕ Fin 2) (algebraMap A F)) := by
      apply ringHom_ext
      · intro a; simp [MvPolynomial.algebraMap_eq]
      · intro i; simp [hmapφ]
    have := congrArg (fun h => h P') hh
    refine this.trans ?_
    show aeval φF (MvPolynomial.map (algebraMap A F) P') = 0
    rw [hP', map_mul, hPe, mul_zero]
  -- back to K[x,u]
  let back : MvPolynomial τ A →+* E :=
    eval₂Hom (aeval (R := K) xS).toRingHom (Sum.elim (fun i => X (Sum.inl i.1)) (fun _ => u))
  have hback : ∀ p : MvPolynomial (Fin n) K, back (rename Sum.inl (split p)) = ren p := by
    intro p
    have : (back.comp (rename (R := A) (Sum.inl : T → τ)).toRingHom).comp split.toRingEquiv.toRingHom
        = ren.toRingHom := by
      apply ringHom_ext
      · intro c
        have : split (C c) = C (C c) := split.commutes c
        change back (rename Sum.inl (split (C c))) = ren (C c)
        rw [this]
        simp only [back, ren, eval₂Hom_C, rename_C, rename_C]
        change aeval xS (C c) = rename Sum.inl (C c)
        rw [aeval_C, rename_C]; rfl
      · intro i
        change back (rename Sum.inl (split (X i))) = ren (X i)
        by_cases hi : i ∈ S
        · rw [hsplitS ⟨i, hi⟩]; simp only [back, ren, rename_C, eval₂Hom_C]
          exact (aeval_X _ _).trans (rename_X _ _).symm
        · rw [hsplitT ⟨i, hi⟩]; simp only [back, ren, rename_X, eval₂Hom_X', Sum.elim_inl]
          exact (rename_X _ _).symm
    exact congrArg (fun h => h p) this
  let ψ : Fin r ⊕ Fin 2 → E :=
    Sum.elim (fun k => ren (g k)) (fun j : Fin 2 => if j = 0 then u else v)
  have hbackφ : ∀ i, back (φA i) = ψ i := by
    rintro (k | j)
    · exact hback _
    · fin_cases j
      · simp [φA, ψ, back]
      · change back (1 - X (Sum.inr ()) * rename Sum.inl (split f)) = v
        rw [map_sub, map_one, map_mul, hback]
        simp [back, v]
  have hrel : eval₂ (aeval (R := K) xS).toRingHom ψ P' = 0 := by
    have hh : back.comp (aeval (R := A) φA).toRingHom = eval₂Hom (aeval (R := K) xS).toRingHom ψ := by
      apply ringHom_ext
      · intro a; simp [back, MvPolynomial.algebraMap_eq]
      · intro i; simp [hbackφ]
    have := congrArg (fun h => h P') hh
    change back (aeval φA P') = eval₂ _ _ P' at this
    rw [hPA, map_zero] at this
    exact this.symm
  -- split P' by powers of the x_S
  let swap := swapVars K (Fin r ⊕ Fin 2) {i // i ∈ S}
  have hψmem : ∀ q : MvPolynomial (Fin r ⊕ Fin 2) K, aeval ψ q ∈ B1.restrictScalars K := by
    intro q
    have hB0B1 : ∀ y ∈ B0, y ∈ B1 := fun y hy => B1.algebraMap_mem ⟨y, hy⟩
    induction q using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C]
      exact hB0B1 _ (Subalgebra.algebraMap_mem B0 c)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, aeval_X]
      refine mul_mem hp ?_
      rcases i with k | j
      · exact hB0B1 _ (Algebra.subset_adjoin ⟨Sum.inl k, rfl⟩)
      · fin_cases j
        · exact hB0B1 _ (Algebra.subset_adjoin ⟨Sum.inr (), rfl⟩)
        · exact Algebra.subset_adjoin (Set.mem_singleton v)
  let ψ1 : MvPolynomial (Fin r ⊕ Fin 2) K →+* B1 :=
    (aeval (R := K) ψ).toRingHom.codRestrict (B1.restrictScalars K).toSubring hψmem
  have hsw : eval₂Hom (aeval (R := K) xS).toRingHom ψ
      = (eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom) := by
    have key : ∀ q : MvPolynomial (Fin r ⊕ Fin 2) A, eval₂Hom (aeval (R := K) xS).toRingHom ψ q
        = ((eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom)) q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        induction a using MvPolynomial.induction_on with
        | C c =>
          have : swap (C (C c)) = C (C c) := swapVars_CC _ _ _ c
          change _ = eval₂Hom (algebraMap B1 E) xS (MvPolynomial.map ψ1 (swap (C (C c))))
          rw [this, map_C, eval₂Hom_C, eval₂Hom_C]
          change aeval xS (C c) = aeval ψ (C c)
          rw [aeval_C, aeval_C]
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | mul_X p i hp =>
          have hX : swap (C (X i)) = X i := swapVars_CX _ _ _ i
          have h1 : eval₂Hom (aeval (R := K) xS).toRingHom ψ (C (X i))
              = ((eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom)) (C (X i)) := by
            change _ = eval₂Hom (algebraMap B1 E) xS (MvPolynomial.map ψ1 (swap (C (X i))))
            rw [hX, map_X, eval₂Hom_X', eval₂Hom_C]
            change aeval xS (X i) = _
            rw [aeval_X]
          rw [map_mul C, map_mul, map_mul, hp, h1]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        have hX : swap (X i) = C (X i) := swapVars_X _ _ _ i
        have h1 : eval₂Hom (aeval (R := K) xS).toRingHom ψ (X i)
            = ((eval₂Hom (algebraMap B1 E) xS).comp ((MvPolynomial.map ψ1).comp swap.toRingEquiv.toRingHom)) (X i) := by
          change _ = eval₂Hom (algebraMap B1 E) xS (MvPolynomial.map ψ1 (swap (X i)))
          rw [hX, map_C, eval₂Hom_C, eval₂Hom_X']
          change ψ i = aeval ψ (X i)
          rw [aeval_X]
        rw [map_mul, map_mul, hp, h1]
    exact RingHom.ext key
  have hzero : MvPolynomial.map ψ1 (swap P') = 0 := by
    have h1 : aeval (R := B1) xS (MvPolynomial.map ψ1 (swap P')) = 0 := by
      have := congrArg (fun h => h P') hsw
      exact this.symm.trans hrel
    exact (algebraicIndependent_iff.1 hxS1) _ h1
  have hswap0 : swap P' ≠ 0 := (map_ne_zero_iff swap swap.injective).2 hP'0
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 hswap0
  refine ⟨coeff β (swap P'), hβ, ?_, ?_⟩
  · -- degree
    have hcoeff : ∀ s, coeff s (coeff β (swap P')) = coeff β (coeff s P') := by
      intro s
      exact coeff_swapVars K _ _ P' s β
    refine Finset.sup_le (fun s hs => ?_)
    have : coeff s P' ≠ 0 := by
      intro h
      rw [mem_support_iff, hcoeff, h, coeff_zero] at hs
      exact hs rfl
    exact le_trans (le_totalDegree (mem_support_iff.2 this)) hP'd
  · have := congrArg (coeff β) hzero
    rw [coeff_map, coeff_zero] at this
    exact congrArg Subtype.val this

end APSCounting893.Main.Supplement.Dev.Degree
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Bound

open MvPolynomial APSCounting893.Main.Supplement.Dev

variable {K : Type} [Field K]

/- ### descent of certificates along a field extension -/

section descent
variable {k : Type} [Field k] [Algebra k K]

noncomputable def coeffMap {σ : Type} (φ : K →ₗ[k] k) (p : MvPolynomial σ K) : MvPolynomial σ k :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ (map_zero φ) (AddMonoidAlgebra.coeff p))

theorem coeff_coeffMap {σ : Type} (φ : K →ₗ[k] k) (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    coeff s (coeffMap φ p) = φ (coeff s p) := rfl

theorem coeffMap_mul_map {σ : Type} (φ : K →ₗ[k] k) (p : MvPolynomial σ K) (q : MvPolynomial σ k) :
    coeffMap φ (p * map (algebraMap k K) q) = coeffMap φ p * q := by
  classical
  ext s
  rw [coeff_coeffMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [coeff_map, coeff_coeffMap, mul_comm (coeff x.1 p), ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

theorem coeffMap_add {σ : Type} (φ : K →ₗ[k] k) (p q : MvPolynomial σ K) :
    coeffMap φ (p + q) = coeffMap φ p + coeffMap φ q := by
  ext s; simp [coeff_coeffMap]

theorem coeffMap_zero {σ : Type} (φ : K →ₗ[k] k) : coeffMap φ (0 : MvPolynomial σ K) = 0 := by
  ext s; simp [coeff_coeffMap]

theorem coeffMap_C {σ : Type} (φ : K →ₗ[k] k) (a : K) :
    coeffMap φ (C a : MvPolynomial σ K) = C (φ a) := by
  classical
  ext s; rw [coeff_coeffMap, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeffMap_aevalLike {σ τ : Type} (φ : K →ₗ[k] k)
    (ψk : MvPolynomial σ k →+* MvPolynomial τ k) (ψK : MvPolynomial σ K →+* MvPolynomial τ K)
    (hC : ∀ a : K, ψK (C a) = C a) (hCk : ∀ a : k, ψk (C a) = C a)
    (hX : ∀ i, ψK (X i) = map (algebraMap k K) (ψk (X i))) (Q : MvPolynomial σ K) :
    coeffMap φ (ψK Q) = ψk (coeffMap φ Q) := by
  have hmap : ∀ q : MvPolynomial σ k, ψK (map (algebraMap k K) q) = map (algebraMap k K) (ψk q) := by
    intro q
    have : ψK.comp (map (algebraMap k K)) = (map (algebraMap k K)).comp ψk := by
      apply ringHom_ext
      · intro r; simp [hC, hCk]
      · intro i; simp [hX]
    exact congrArg (fun h => h q) this
  induction Q using MvPolynomial.induction_on' with
  | monomial s a =>
    have h1 : (monomial s a : MvPolynomial σ K) = C a * map (algebraMap k K) (monomial s 1) := by
      rw [map_monomial, map_one, C_mul_monomial, mul_one]
    rw [h1, map_mul, hC, hmap, coeffMap_mul_map, coeffMap_mul_map, map_mul, coeffMap_C, coeffMap_C, hCk]
  | add p q hp hq => rw [map_add, coeffMap_add, coeffMap_add, map_add, hp, hq]

theorem descend {n m : ℕ} (F : PolynomialMap k n m) (f : Polynomials k n)
    (Q : Certificate K m)
    (hQ : GlobalCertificate (fun i => map (algebraMap k K) (F i)) (map (algebraMap k K) f) Q) :
    ∃ Qk : Certificate k m, GlobalCertificate F f Qk ∧ Qk.totalDegree ≤ Q.totalDegree := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  have hφ1 : φ 1 = 1 := by
    have := congrArg (fun g => g 1) hφ
    simpa using this
  refine ⟨coeffMap φ Q, ⟨?_, ?_⟩, ?_⟩
  · have h := coeffMap_aevalLike φ (certificateSubstitute F f)
      (certificateSubstitute (fun i => map (algebraMap k K) (F i)) (map (algebraMap k K) f))
      (fun a => by simp [certificateSubstitute]) (fun a => by simp [certificateSubstitute])
      (fun i => by
        rcases i with i | j
        · simp [certificateSubstitute, extendPolynomial, map_rename]
        · fin_cases j <;> simp [certificateSubstitute, extendPolynomial, freshVariable, map_rename]) Q
    rw [← h, hQ.1, coeffMap_zero]
  · have h := coeffMap_aevalLike φ (certificateSlice (K := k) (m := m))
      (certificateSlice (K := K) (m := m))
      (fun a => by simp [certificateSlice]) (fun a => by simp [certificateSlice])
      (fun i => by rcases i with i | j <;> simp [certificateSlice]) Q
    rw [← h, hQ.2, ← C_1, coeffMap_C, hφ1, C_1]
  · refine Finset.sup_mono (fun s hs => ?_)
    rw [mem_support_iff, coeff_coeffMap] at hs
    rw [mem_support_iff]
    intro h
    exact hs (by rw [h, map_zero])

end descent

/- ### the Gauss step -/

theorem dvd_of_irreducible_of_ker {A E : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    [CommRing E] [IsDomain E] (κ : Polynomial A →+* E)
    (hinj : ∀ a : A, κ (Polynomial.C a) = 0 → a = 0)
    (p π : Polynomial A) (hp : Irreducible p) (hpk : κ p = 0) (hπk : κ π = 0) (hπ : π ≠ 0) :
    p ∣ π := by
  classical
  letI : NormalizedGCDMonoid A := Classical.choice inferInstance
  have hpdeg : p.natDegree ≠ 0 := by
    intro h
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h
    rw [hC] at hpk
    have := hinj _ hpk
    rw [this, map_zero] at hC
    exact hp.ne_zero hC
  have hprim : p.IsPrimitive := hp.isPrimitive hpdeg
  let FL := FractionRing A
  let ι := algebraMap A FL
  have hirr : Irreducible (p.map ι) := (hprim.irreducible_iff_irreducible_map_fraction_map).1 hp
  have hprimπ := π.isPrimitive_primPart
  have hπeq := π.eq_C_content_mul_primPart
  have hc0 : π.content ≠ 0 := fun h => hπ (Polynomial.content_eq_zero_iff.1 h)
  have hppk : κ π.primPart = 0 := by
    rw [hπeq, map_mul] at hπk
    rcases mul_eq_zero.1 hπk with h | h
    · exact absurd (hinj _ h) hc0
    · exact h
  have hdvd : p.map ι ∣ π.primPart.map ι := by
    by_contra hnd
    have hco : IsCoprime (p.map ι) (π.primPart.map ι) := (hirr.coprime_iff_not_dvd).2 hnd
    obtain ⟨a, b, hab⟩ := hco
    obtain ⟨da, hda, ha⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) a
    obtain ⟨db, hdb, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) b
    set a' := IsLocalization.integerNormalization (nonZeroDivisors A) a with ha'
    set b' := IsLocalization.integerNormalization (nonZeroDivisors A) b with hb'
    have key : Polynomial.C db * a' * p + Polynomial.C da * b' * π.primPart
        = Polynomial.C (da * db) := by
      apply Polynomial.map_injective ι (IsFractionRing.injective A FL)
      have ha2 : a'.map ι = Polynomial.C (ι da) * a := by
        rw [ha]; ext i; simp [Polynomial.coeff_C_mul, Algebra.smul_def, ι]
      have hb2 : b'.map ι = Polynomial.C (ι db) * b := by
        rw [hb]; ext i; simp [Polynomial.coeff_C_mul, Algebra.smul_def, ι]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha2, hb2, map_mul]
      linear_combination (Polynomial.C (ι da) * Polynomial.C (ι db)) * hab
    have := congrArg κ key
    simp only [map_add, map_mul, hpk, hppk, mul_zero, add_zero] at this
    have h0 := hinj (da * db) (by rw [map_mul Polynomial.C, map_mul]; exact this.symm)
    exact mul_ne_zero (nonZeroDivisors.ne_zero hda) (nonZeroDivisors.ne_zero hdb) h0
  have h1 : p ∣ π.primPart :=
    hprim.dvd_of_fraction_map_dvd_fraction_map hdvd
  rw [hπeq]
  exact Dvd.dvd.mul_left h1 _

/- ### the certificate of bounded degree -/

def eU (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) :=
  (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv

theorem eU_inr (n : ℕ) : eU n (Sum.inr ()) = Fin.last n := by
  ext; simp [eU]

def splitV (r : ℕ) : Fin r ⊕ Fin 2 ≃ Option (Fin r ⊕ Unit) where
  toFun := Sum.elim (fun i => some (Sum.inl i)) (fun j => if j = 0 then some (Sum.inr ()) else none)
  invFun o := o.elim (Sum.inr 1) (Sum.elim Sum.inl (fun _ => Sum.inr 0))
  left_inv := by
    rintro (i | j)
    · rfl
    · fin_cases j <;> rfl
  right_inv := by
    rintro (_ | (i | _)) <;> rfl

theorem indep_add_var {n : ℕ} {ι : Type} (y : ι → MvPolynomial (Fin n) K) (hy : AlgebraicIndependent K y) :
    AlgebraicIndependent K (Sum.elim (fun s => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (y s))
      (fun _ : Unit => X (Sum.inr ()))) := by
  let e1 : MvPolynomial (Fin n ⊕ Unit) K ≃ₐ[K] MvPolynomial Unit (MvPolynomial (Fin n) K) :=
    (renameEquiv K (Equiv.sumComm (Fin n) Unit)).trans (sumAlgEquiv K Unit (Fin n))
  apply AlgebraicIndependent.of_comp e1.toAlgHom
  have e : (e1.toAlgHom ∘ Sum.elim (fun s => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (y s))
        (fun _ : Unit => X (Sum.inr ())))
      = Sum.elim (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) (y s))
          (fun _ : Unit => X ()) := by
    funext s
    rcases s with s | s
    · have : e1.toAlgHom.comp (rename (R := K) Sum.inl) = IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
          (MvPolynomial Unit (MvPolynomial (Fin n) K)) := by
        apply algHom_ext
        intro i
        simp [e1, sumAlgEquiv_X_inr, MvPolynomial.algebraMap_eq]
      exact congrArg (fun h => h (y s)) this
    · simp [e1, sumAlgEquiv_X_inl]
  rw [e]
  have hX : AlgebraicIndependent (MvPolynomial (Fin n) K)
      (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K))) :=
    algebraicIndependent_X Unit (MvPolynomial (Fin n) K)
  have h4 := (hy.sumElim_comp hX).comp _ (Equiv.sumComm _ _).injective
  have e' : (Sum.elim (fun _ : Unit => (X () : MvPolynomial Unit (MvPolynomial (Fin n) K)))
        (algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) ∘ y))
      ∘ (Equiv.sumComm ι Unit)
      = Sum.elim (fun s => algebraMap (MvPolynomial (Fin n) K) (MvPolynomial Unit (MvPolynomial (Fin n) K)) (y s))
          (fun _ : Unit => X ()) := by
    funext s; rcases s with s | s <;> rfl
  rwa [e'] at h4

set_option maxHeartbeats 1000000 in
theorem small_cert {n m r Δ : ℕ} (g : PolynomialMap K n r) (hg : AlgebraicIndependent K g)
    (f : Polynomials K n) (hΔ : 0 < Δ) (hgd : ∀ k, (g k).totalDegree ≤ Δ)
    (hfd : f.totalDegree + 1 ≤ Δ) (hf : IntegralOverGenerators g f) :
    ∃ Q : Certificate K r, GlobalCertificate g f Q ∧ Q.totalDegree ≤ (r+2) * Δ^(r+1) := by
  classical
  obtain ⟨P, hP0, hPd, hPe⟩ := Degree.exists_small_relation g hg f hΔ hgd hfd hf
  obtain ⟨C0, hC0, hC0s⟩ := Dev.Cert.cert_of_integral g f hf
  set κ := certificateSubstitute g f with hκ
  have hPκ : κ P = 0 := by
    have : κ = ((rename (R := K) (eU n)).toRingHom).comp
        (aeval (R := K) (Sum.elim (fun k => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (g k))
          (fun j : Fin 2 => if j = 0 then X (Sum.inr ())
            else 1 - X (Sum.inr ()) * rename Sum.inl f))).toRingHom := by
      have hren : ∀ p : Polynomials K n, rename (eU n) (rename Sum.inl p) = extendPolynomial p := by
        intro p
        rw [rename_rename]; rfl
      apply ringHom_ext
      · intro a; simp [hκ, certificateSubstitute, MvPolynomial.algebraMap_eq]
      · intro i
        rcases i with k | j
        · simp [hκ, certificateSubstitute, hren]
        · fin_cases j
          · simp [hκ, certificateSubstitute, freshVariable, eU_inr]
          · simp [hκ, certificateSubstitute, freshVariable, eU_inr, hren]
    rw [this, RingHom.comp_apply]
    change rename (eU n) (aeval _ P) = 0
    rw [hPe, map_zero]
  have hC00 : C0 ≠ 0 := by
    intro h; rw [h, map_zero] at hC0s; exact zero_ne_one hC0s
  obtain ⟨q, hqirr, hqdvd, hqκ⟩ : ∃ q : Certificate K r, Irreducible q ∧ q ∣ C0 ∧ κ q = 0 := by
    have hprod := UniqueFactorizationMonoid.factors_prod hC00
    have h0 : κ (UniqueFactorizationMonoid.factors C0).prod = 0 := by
      obtain ⟨u, hu⟩ := hprod.symm
      rw [← hu, map_mul, hC0, zero_mul]
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨q, hq, hq0⟩ := h0
    exact ⟨q, UniqueFactorizationMonoid.irreducible_of_factor q hq,
      UniqueFactorizationMonoid.dvd_of_mem_factors hq, hq0⟩
  -- q divides the small relation P
  have hqP : q ∣ P := by
    let A := MvPolynomial (Fin r ⊕ Unit) K
    let e2 : Certificate K r ≃ₐ[K] Polynomial A :=
      (renameEquiv K (splitV r)).trans (optionEquivLeft K (Fin r ⊕ Unit))
    have hinj : ∀ a : A, (κ.comp e2.symm.toRingEquiv.toRingHom) (Polynomial.C a) = 0 → a = 0 := by
      intro a ha
      let fam : Fin r ⊕ Unit → Polynomials K (n+1) :=
        fun s => rename (eU n) (Sum.elim (fun s => rename (Sum.inl : Fin n → Fin n ⊕ Unit) (g s))
          (fun _ : Unit => X (Sum.inr ())) s)
      have hfam : AlgebraicIndependent K fam :=
        (indep_add_var g hg).map' (f := rename (R := K) (eU n)) (rename_injective _ (eU n).injective)
      have h1 : ∀ i : Fin r ⊕ Unit, e2.symm (Polynomial.C (X i)) = X ((splitV r).symm (some i)) := by
        intro i
        apply e2.injective
        rw [AlgEquiv.apply_symm_apply]
        change _ = optionEquivLeft K (Fin r ⊕ Unit) (renameEquiv K (splitV r) (X ((splitV r).symm (some i))))
        rw [renameEquiv_apply, rename_X, Equiv.apply_symm_apply, optionEquivLeft_X_some]
      have h2 : ∀ c : K, e2.symm (Polynomial.C (C c)) = C c := fun c => e2.symm.commutes c
      have hΦ : (κ.comp e2.symm.toRingEquiv.toRingHom).comp Polynomial.C = (aeval (R := K) fam).toRingHom := by
        apply ringHom_ext
        · intro c
          have e3 : (aeval (R := K) fam).toRingHom (C c) = C c := aeval_C _ _
          rw [e3]
          show κ (e2.symm (Polynomial.C (C c))) = C c
          rw [h2]
          simp [hκ, certificateSubstitute]
        · intro i
          have e3 : (aeval (R := K) fam).toRingHom (X i) = fam i := aeval_X _ _
          rw [e3]
          show κ (e2.symm (Polynomial.C (X i))) = fam i
          rw [h1]
          rcases i with k | u
          · have : fam (Sum.inl k) = extendPolynomial (g k) := by
              simp only [fam, Sum.elim_inl, rename_rename]; rfl
            rw [this]
            show κ (X (Sum.inl k)) = extendPolynomial (g k)
            simp [hκ, certificateSubstitute]
          · have : fam (Sum.inr u) = freshVariable n := by
              simp only [fam, Sum.elim_inr, rename_X, eU_inr]; rfl
            rw [this]
            show κ (X (Sum.inr 0)) = freshVariable n
            simp [hκ, certificateSubstitute]
      have : (aeval (R := K) fam).toRingHom a = 0 := by rw [← hΦ]; exact ha
      exact (algebraicIndependent_iff.1 hfam) a this
    have hk : ∀ x : Certificate K r, κ x = 0 → (κ.comp e2.symm.toRingEquiv.toRingHom) (e2 x) = 0 := by
      intro x hx
      change κ (e2.symm (e2 x)) = 0
      rw [AlgEquiv.symm_apply_apply, hx]
    have h := dvd_of_irreducible_of_ker (κ.comp e2.symm.toRingEquiv.toRingHom) hinj (e2 q) (e2 P)
      ((MulEquiv.irreducible_iff e2.toRingEquiv.toMulEquiv).2 hqirr) (hk q hqκ) (hk P hPκ)
      ((map_ne_zero_iff e2 e2.injective).2 hP0)
    have := map_dvd e2.symm.toRingEquiv.toRingHom h
    change e2.symm (e2 q) ∣ e2.symm (e2 P) at this
    simpa using this
  have hqd : q.totalDegree ≤ (r+2) * Δ^(r+1) := by
    obtain ⟨s, hs⟩ := hqP
    have hs0 : s ≠ 0 := by
      intro h; rw [h, mul_zero] at hs; exact hP0 hs
    have := totalDegree_mul_of_isDomain hqirr.ne_zero hs0
    rw [← hs] at this
    omega
  have hunit : IsUnit (certificateSlice q) := by
    have := map_dvd (certificateSlice (K := K) (m := r)) hqdvd
    rw [hC0s] at this
    exact isUnit_of_dvd_one this
  obtain ⟨c, hc, hcq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hunit
  have hc0 : c ≠ 0 := hc.ne_zero
  refine ⟨C c⁻¹ * q, ⟨?_, ?_⟩, ?_⟩
  · rw [← hκ, map_mul, hqκ, mul_zero]
  · have : certificateSlice (C c⁻¹ : Certificate K r) = C c⁻¹ := by simp [certificateSlice]
    rw [map_mul, this, hcq, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  · refine le_trans (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact hqd

theorem isIntegral_over_trans {B : Type} [CommRing B] [Algebra K B] (S R : Subalgebra K B)
    (hR : ∀ x ∈ R, IsIntegral S x) (f : B) (hf : IsIntegral R f) : IsIntegral S f := by
  let U : Subalgebra S B := integralClosure S B
  let φ : R →+* U := R.val.toRingHom.codRestrict U.toSubring (fun t => hR _ t.2)
  obtain ⟨p, hp, hpe⟩ := hf
  have hfU : IsIntegral U f := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpe
  haveI : Algebra.IsIntegral S U := integralClosure.AlgebraIsIntegral
  exact isIntegral_trans (R := S) (A := U) _ hfU

theorem totalDegree_aeval_le_of_le_one {σ τ : Type} (w : σ → MvPolynomial τ K)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (p : MvPolynomial σ K) :
    (aeval w p).totalDegree ≤ p.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le (fun s hs => ?_)
  refine le_trans (totalDegree_mul _ _) ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans (totalDegree_finsetProd _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_totalDegree hs)
  exact le_trans (totalDegree_pow _ _) (le_trans (Nat.mul_le_mul_left _ (hw i)) (le_of_eq (mul_one _)))

theorem bounded_cert_infinite [Infinite K] {n m : ℕ} (F : PolynomialMap K n m) (f : Polynomials K n)
    (hint : IntegralOverGenerators F f) :
    ∃ r : ℕ, r ≤ m ∧ r ≤ generatorRank F ∧ ∃ Q : Certificate K m, GlobalCertificate F f Q ∧
      Q.totalDegree ≤ (r+2) * certificateDelta F f ^ (r+1) := by
  classical
  obtain ⟨r, c, hrm, hind, hFint⟩ := Degree.noether (K := K) (B := Polynomials K n) m F
  set g : PolynomialMap K n r := fun k => ∑ j, c k j • F j with hg
  set S := Algebra.adjoin K (Set.range g) with hS
  have hRint : ∀ x ∈ generatedAlgebra F, IsIntegral S x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hFint i
    | algebraMap a =>
      rw [IsScalarTower.algebraMap_apply K S (Polynomials K n)]; exact isIntegral_algebraMap
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hfint : IntegralOverGenerators g f := isIntegral_over_trans S (generatedAlgebra F) hRint f hint
  have hΔ : 0 < certificateDelta F f := by unfold certificateDelta; omega
  have hgd : ∀ k, (g k).totalDegree ≤ certificateDelta F f := by
    intro k
    refine totalDegree_finsetSum_le (fun j _ => le_trans (totalDegree_smul_le _ _) ?_)
    unfold certificateDelta
    exact le_trans (Finset.le_sup (f := fun i => (F i).totalDegree) (Finset.mem_univ j)) (le_max_left _ _)
  have hfd : f.totalDegree + 1 ≤ certificateDelta F f := le_max_right _ _
  obtain ⟨Q0, ⟨h1, h2⟩, h3⟩ := small_cert (m := m) g hind f hΔ hgd hfd hfint
  have hrank : r ≤ generatorRank F := by
    let A := generatedAlgebra F
    have hgA : ∀ k, g k ∈ A := by
      intro k
      show g k ∈ Algebra.adjoin K (Set.range F)
      exact Subalgebra.sum_mem _ (fun j _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _)
    let gA : Fin r → generatedAlgebra F := fun k => (⟨g k, hgA k⟩ : generatedAlgebra F)
    have hgAind : AlgebraicIndependent K gA := AlgebraicIndependent.of_comp A.val hind
    let FA := FractionRing A
    have hgF : AlgebraicIndependent K (fun k => algebraMap A FA (gA k)) :=
      hgAind.map' (f := IsScalarTower.toAlgHom K A FA) (IsFractionRing.injective A FA)
    have hle := hgF.cardinalMk_le_trdeg
    have hfin : Algebra.trdeg K FA < Cardinal.aleph0 := by
      let L := FractionRing (Polynomials K n)
      let j : A →ₐ[K] L := (IsScalarTower.toAlgHom K (Polynomials K n) L).comp A.val
      have hj : Function.Injective j :=
        (IsFractionRing.injective (Polynomials K n) L).comp Subtype.val_injective
      let J : FA →ₐ[K] L := IsFractionRing.liftAlgHom (g := j) hj
      have h4 := trdeg_le_of_injective J J.toRingHom.injective
      have h5 : Algebra.trdeg K L = n := by
        have hX : AlgebraicIndependent K (fun i : Fin n => algebraMap (Polynomials K n) L (X i)) :=
          (algebraicIndependent_X (Fin n) K).map'
            (f := IsScalarTower.toAlgHom K (Polynomials K n) L) (IsFractionRing.injective _ L)
        have hB : IsTranscendenceBasis K (fun i : Fin n => algebraMap (Polynomials K n) L (X i)) := by
          rw [hX.isTranscendenceBasis_iff_isAlgebraic]
          refine ⟨fun z => ?_⟩
          obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Polynomials K n) z
          set R0 := Algebra.adjoin K (Set.range (fun i : Fin n => algebraMap (Polynomials K n) L (X i)))
          have hmem : ∀ p : Polynomials K n, algebraMap (Polynomials K n) L p ∈ R0 := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C a => exact Subalgebra.algebraMap_mem R0 a
            | add p q hp hq => rw [map_add]; exact add_mem hp hq
            | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
          have h1 : IsAlgebraic R0 (algebraMap (Polynomials K n) L a) :=
            isAlgebraic_algebraMap (⟨_, hmem a⟩ : R0)
          have h2 : IsAlgebraic R0 (algebraMap (Polynomials K n) L b)⁻¹ :=
            (isAlgebraic_algebraMap (⟨_, hmem b⟩ : R0)).inv
          rw [div_eq_mul_inv]
          exact h1.mul h2
        have := hB.cardinalMk_eq_trdeg
        rw [Cardinal.mk_fin] at this
        exact this.symm
      rw [h5] at h4
      exact lt_of_le_of_lt h4 (Cardinal.natCast_lt_aleph0)
    have := Cardinal.toNat_le_toNat hle hfin
    rwa [Cardinal.mk_fin, Cardinal.toNat_natCast] at this
  let w : Fin r ⊕ Fin 2 → Certificate K m :=
    Sum.elim (fun k => ∑ j, C (c k j) * X (Sum.inl j)) (fun j => X (Sum.inr j))
  refine ⟨r, hrm, hrank, aeval w Q0, ⟨?_, ?_⟩, ?_⟩
  · have : (certificateSubstitute F f).comp (aeval (R := K) w).toRingHom = certificateSubstitute g f := by
      apply ringHom_ext
      · intro a; simp [certificateSubstitute, MvPolynomial.algebraMap_eq]
      · intro i
        rcases i with k | j
        · simp [certificateSubstitute, w, hg, extendPolynomial, map_sum, smul_eq_C_mul]
        · fin_cases j <;> simp [certificateSubstitute, w]
    exact (congrArg (fun h => h Q0) this).trans h1
  · have : (certificateSlice (K := K) (m := m)).comp (aeval (R := K) w).toRingHom
        = (aeval (R := K) (fun k => ∑ j, C (c k j) * X j : Fin r → Polynomials K m)).toRingHom.comp
            (certificateSlice (K := K) (m := r)) := by
      apply ringHom_ext
      · intro a; simp [certificateSlice, MvPolynomial.algebraMap_eq]
      · intro i
        rcases i with k | j
        · simp [certificateSlice, w, map_sum]
        · simp [certificateSlice, w]
    refine (congrArg (fun h => h Q0) this).trans ?_
    rw [RingHom.comp_apply, h2, map_one]
  · refine le_trans (totalDegree_aeval_le_of_le_one w ?_ Q0) h3
    rintro (k | j)
    · refine totalDegree_finsetSum_le (fun j _ => le_trans (totalDegree_mul _ _) ?_)
      rw [totalDegree_C, totalDegree_X]
    · simp [w, totalDegree_X]

theorem bound_mono {a b Δ : ℕ} (h : a ≤ b) (hΔ : 0 < Δ) : (a+2) * Δ^(a+1) ≤ (b+2) * Δ^(b+1) :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hΔ (by omega))

end APSCounting893.Main.Supplement.Dev.Bound

namespace APSCounting893.Main.Supplement

theorem chk_certificate_degree_bound (n m : ℕ) (F : PolynomialMap ℂ n m)
    (f : Polynomials ℂ n) (hint : IntegralOverGenerators F f) :
    (∃ Q : Certificate ℂ m, GlobalCertificate F f Q ∧ Q.totalDegree ≤ certificateBound F f) ∧
    (∀ (Fq : PolynomialMap ℚ n m) (fq : Polynomials ℚ n),
      (∀ i, MvPolynomial.map (algebraMap ℚ ℂ) (Fq i) = F i) →
      MvPolynomial.map (algebraMap ℚ ℂ) fq = f →
      ∃ Qq : Certificate ℚ m, GlobalCertificate Fq fq Qq ∧
        Qq.totalDegree ≤ certificateBound F f) := by
  have hΔ : 0 < certificateDelta F f := by unfold certificateDelta; omega
  obtain ⟨r, -, hr, Q, hQ, hQd⟩ := Dev.Bound.bounded_cert_infinite F f hint
  have hb : Q.totalDegree ≤ certificateBound F f := le_trans hQd (Dev.Bound.bound_mono hr hΔ)
  refine ⟨⟨Q, hQ, hb⟩, fun Fq fq hF hf => ?_⟩
  have hF' : (fun i => MvPolynomial.map (algebraMap ℚ ℂ) (Fq i)) = F := funext hF
  obtain ⟨Qq, h1, h2⟩ := Dev.Bound.descend (K := ℂ) (k := ℚ) Fq fq Q (by rw [hF', hf]; exact hQ)
  exact ⟨Qq, h1, le_trans h2 hb⟩

end APSCounting893.Main.Supplement
end

theorem solution : type_of% @APSCounting893.Main.Supplement.chk_certificate_degree_bound := @APSCounting893.Main.Supplement.chk_certificate_degree_bound
