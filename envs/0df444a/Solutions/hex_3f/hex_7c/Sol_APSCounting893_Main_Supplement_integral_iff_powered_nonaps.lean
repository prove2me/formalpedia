-- Prove2me | solution 1 for APSCounting893.Main.Supplement.integral_iff_powered_nonaps
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:17:15.446482+00:00
-- url     : https://prove2.me/submissions/4c4b3565-77b0-411d-8e84-dee5a8effe8f

import Definitions.hex_cc.hex_01.Def_APSCounting893_Main_Supplement_Certificates
import Theorems.hex_1c.hex_30.Thm_APSCounting893_Main_Supplement_certificate_degree_bound

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Cert

open MvPolynomial

variable {K : Type} [Field K] {n m : ℕ}

end APSCounting893.Main.Supplement.Dev.Cert

namespace APSCounting893.Main.Supplement

end APSCounting893.Main.Supplement
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement.Dev.Powered

open MvPolynomial APSCounting893.Main

variable {K : Type} [Field K] {n m : ℕ}

theorem aps_iff [Infinite K] (G : PolynomialMap K n m) :
    AlgebraicAPS G ↔ ∀ P : Polynomials K m, aeval G P = 0 → eval 0 P = 0 := by
  have key : ∀ P : Polynomials K m, (∀ y ∈ Set.range (evaluate G), eval y P = 0) ↔ aeval G P = 0 := by
    intro P
    have h : ∀ x : Fin n → K, eval (evaluate G x) P = eval x (aeval G P) := by
      intro x
      have : (eval x).comp (aeval (R := K) G).toRingHom = eval (evaluate G x) := by
        apply ringHom_ext
        · intro a; simp [MvPolynomial.algebraMap_eq]
        · intro i; simp [evaluate]
      exact (congrArg (fun h => h P) this).symm
    constructor
    · intro hP
      refine MvPolynomial.funext (fun x => ?_)
      rw [map_zero, ← h]
      exact hP _ ⟨x, rfl⟩
    · rintro hP y ⟨x, rfl⟩
      rw [h, hP, map_zero]
  unfold AlgebraicAPS imageClosure RSCapacity.zClosure
  rw [MvPolynomial.mem_zeroLocus_iff]
  constructor
  · intro h P hP
    have := h P (MvPolynomial.mem_vanishingIdeal_iff.2 (fun y hy => (key P).2 hP y hy))
    exact this
  · intro h P hP
    exact h P ((key P).1 (MvPolynomial.mem_vanishingIdeal_iff.1 hP))

theorem ps_castAdd (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ) (i : Fin m) :
    poweredSystem F f M (i.castAdd 2) = freshVariable n * extendPolynomial (F i) ^ M := by
  simp [poweredSystem]

theorem ps_U (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ) :
    poweredSystem F f M ((0 : Fin 2).natAdd m) = freshVariable n := by
  unfold poweredSystem; rw [Fin.addCases_right]; rfl

theorem ps_V (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ) :
    poweredSystem F f M ((1 : Fin 2).natAdd m) = 1 - freshVariable n * extendPolynomial f := by
  unfold poweredSystem; rw [Fin.addCases_right]; rfl

/-- integrality from an annihilator of the powered system with nonzero constant term -/
theorem integral_of_annihilator (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ)
    (P : Polynomials K (m+2)) (hP : aeval (poweredSystem F f M) P = 0) (h0 : eval 0 P ≠ 0) :
    IntegralOverGenerators F f := by
  by_cases hf : f = 0
  · rw [hf]; exact isIntegral_zero
  let R := generatedAlgebra F
  have hF : ∀ i, F i ∈ R := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  let c : K →+* R := algebraMap K R
  let L := FractionRing (Polynomials K n)
  let a := algebraMap (Polynomials K n) L
  have hfL : a f ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomials K n) L)).2 hf
  let w : Fin (m+2) → Polynomial R := Fin.addCases
    (fun i => Polynomial.C (⟨F i, hF i⟩ ^ M) * Polynomial.X)
    (fun j : Fin 2 => if j = 0 then Polynomial.X else 0)
  let χ : Polynomials K (m+2) →+* Polynomial R := eval₂Hom (Polynomial.C.comp c) w
  let ι : R →+* L := a.comp R.val.toRingHom
  let ψ : Polynomials K (n+1) →+* L :=
    eval₂Hom (a.comp C) (Fin.snoc (fun i : Fin n => a (X i)) (a f)⁻¹)
  have hψext : ∀ g : Polynomials K n, ψ (extendPolynomial g) = a g := by
    intro g
    have : ψ.comp (rename (R := K) Fin.castSucc).toRingHom = a := by
      apply ringHom_ext
      · intro r; simp [ψ]
      · intro i; simp [ψ]
    exact congrArg (fun h => h g) this
  have hψz : ψ (freshVariable n) = (a f)⁻¹ := by simp [ψ, freshVariable]
  have h1 : (Polynomial.eval₂RingHom ι (a f)⁻¹).comp χ
      = ψ.comp (aeval (R := K) (poweredSystem F f M)).toRingHom := by
    apply ringHom_ext
    · intro r
      have : ψ (C r) = a (C r) := by simp [ψ]
      simp only [RingHom.comp_apply, χ, eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, MvPolynomial.algebraMap_eq, this]
      rfl
    · intro i
      simp only [RingHom.comp_apply, χ, eval₂Hom_X', Polynomial.coe_eval₂RingHom,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      induction i using Fin.addCases with
      | left i =>
        simp only [w, Fin.addCases_left, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
          ps_castAdd, map_mul, map_pow, hψext, hψz]
        rw [mul_comm, Polynomial.eval₂_pow, Polynomial.eval₂_C]
        rfl
      | right j =>
        fin_cases j
        · simp only [w, Fin.addCases_right, Fin.zero_eta, if_true, Polynomial.eval₂_X, ps_U, hψz]
        · simp only [w, Fin.addCases_right, Fin.mk_one, one_ne_zero, if_false, Polynomial.eval₂_zero,
            ps_V, map_sub, map_one, map_mul, hψz, hψext]
          rw [inv_mul_cancel₀ hfL, sub_self]
  have h2 : (Polynomial.evalRingHom (0 : R)).comp χ = c.comp (eval (0 : Fin (m+2) → K)) := by
    apply ringHom_ext
    · intro r; simp [χ]
    · intro i
      induction i using Fin.addCases with
      | left i => simp [χ, w]
      | right j => fin_cases j <;> simp [χ, w]
  have h3 : (χ P).coeff 0 = c (eval 0 P) := by
    have := congrArg (fun g => g P) h2
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact this
  have h4 : Polynomial.eval₂ ι (a f)⁻¹ (χ P) = 0 := by
    have := congrArg (fun g => g P) h1
    refine this.trans ?_
    change ψ (aeval (poweredSystem F f M) P) = 0
    rw [hP, map_zero]
  have h5 : Polynomial.eval₂ ι (a f) (χ P).reverse = 0 := by
    letI : Invertible (a f)⁻¹ := invertibleOfNonzero (inv_ne_zero hfL)
    have := (Polynomial.eval₂_reverse_eq_zero_iff ι (a f)⁻¹ (χ P)).2 h4
    rw [invOf_eq_inv, inv_inv] at this
    exact this
  have hnt : (χ P).natTrailingDegree = 0 := by
    refine Nat.le_zero.1 (Polynomial.natTrailingDegree_le_of_ne_zero ?_)
    rw [h3]
    intro h
    exact h0 (c.injective (by rw [h, map_zero]))
  have hlead : (χ P).reverse.leadingCoeff = c (eval 0 P) := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hnt, h3]
  have h6 : (Polynomial.C (c (eval 0 P)⁻¹) * (χ P).reverse).Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hlead, ← map_mul, inv_mul_cancel₀ h0, map_one]
  have h7 : IsIntegral R (a f) := by
    refine ⟨_, h6, ?_⟩
    rw [Polynomial.eval₂_mul]
    change _ * Polynomial.eval₂ ι (a f) (χ P).reverse = 0
    rw [h5, mul_zero]
  exact (isIntegral_algebraMap_iff (IsFractionRing.injective (Polynomials K n) L)).1 h7

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- from a certificate of degree `< M`, an annihilator of the powered system with constant `≠ 0` -/
theorem annihilator_of_cert (F : PolynomialMap K n m) (f : Polynomials K n) (M : ℕ)
    (Q : Certificate K m) (hQ : GlobalCertificate F f Q) (hM : Q.totalDegree < M) :
    ∃ P : Polynomials K (m+2), aeval (poweredSystem F f M) P = 0 ∧ eval 0 P ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hf : f ≠ 0 := by
    intro hf
    have := hcon (X ((1 : Fin 2).natAdd m) - 1) (by
      rw [map_sub, aeval_X, map_one, ps_V, hf]; simp [extendPolynomial])
    simp at this
  set G := poweredSystem F f M with hG
  let R' := Algebra.adjoin K (Set.range G)
  have hGR : ∀ j, G j ∈ R' := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  let g : Fin (m+2) → R' := fun j => ⟨G j, hGR j⟩
  let 𝔪 : Ideal R' := Ideal.span (Set.range g)
  have hsur : ∀ r : R', ∃ A : Polynomials K (m+2), aeval G A = (r : Polynomials K (n+1)) := by
    intro r
    have : (r : Polynomials K (n+1)) ∈ (aeval (R := K) G).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact r.2
    exact this
  have h𝔪 : 𝔪 ≠ ⊤ := by
    intro h
    have h1 : (1 : R') ∈ 𝔪 := h ▸ Submodule.mem_top
    obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
    choose A hA using fun j => hsur (a j)
    have := hcon (1 - ∑ j, A j * X j) (by
      have h2 := congrArg (fun r : R' => (r : Polynomials K (n+1))) ha
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, OneMemClass.coe_one] at h2
      rw [map_sub, map_one, map_sum]
      have : ∑ j, aeval G (A j * X j) = 1 := by
        rw [← h2]
        exact Finset.sum_congr rfl (fun j _ => by rw [map_mul, hA, aeval_X])
      rw [this, sub_self])
    simp at this
  have hmax : 𝔪.IsMaximal := by
    refine Ideal.isMaximal_iff.2 ⟨fun h => h𝔪 ((Ideal.eq_top_iff_one _).2 h), fun J x hJ hx hxJ => ?_⟩
    -- every element is a constant modulo 𝔪
    have hconst : ∀ r : R', ∃ c : K, r - algebraMap K R' c ∈ 𝔪 := by
      intro r
      obtain ⟨r, hr⟩ := r
      induction hr using Algebra.adjoin_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        refine ⟨0, ?_⟩
        rw [map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_range_self j)
      | algebraMap c => exact ⟨c, by
          have : (⟨algebraMap K (Polynomials K (n+1)) c, Subalgebra.algebraMap_mem R' c⟩ : R')
              = algebraMap K R' c := rfl
          rw [this, sub_self]; exact zero_mem _⟩
      | add y z hy hz ihy ihz =>
        obtain ⟨c, hc⟩ := ihy
        obtain ⟨d, hd⟩ := ihz
        refine ⟨c + d, ?_⟩
        have : (⟨y + z, add_mem hy hz⟩ : R') - algebraMap K R' (c+d)
            = (⟨y, hy⟩ - algebraMap K R' c) + (⟨z, hz⟩ - algebraMap K R' d) := by
          have e : (⟨y + z, add_mem hy hz⟩ : R') = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
          rw [e, map_add]; ring
        rw [this]; exact add_mem hc hd
      | mul y z hy hz ihy ihz =>
        obtain ⟨c, hc⟩ := ihy
        obtain ⟨d, hd⟩ := ihz
        refine ⟨c * d, ?_⟩
        have : (⟨y * z, mul_mem hy hz⟩ : R') - algebraMap K R' (c*d)
            = (⟨y, hy⟩ - algebraMap K R' c) * ⟨z, hz⟩ + algebraMap K R' c * (⟨z, hz⟩ - algebraMap K R' d) := by
          have e : (⟨y * z, mul_mem hy hz⟩ : R') = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
          rw [e, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hd)
    obtain ⟨c, hc⟩ := hconst x
    have hc0 : c ≠ 0 := by
      intro h
      rw [h, map_zero, sub_zero] at hc
      exact hx hc
    have h2 : algebraMap K R' c ∈ J := by
      have := J.sub_mem hxJ (hJ hc)
      rwa [sub_sub_cancel] at this
    have := J.mul_mem_left (algebraMap K R' c⁻¹) h2
    rwa [← map_mul, inv_mul_cancel₀ hc0, map_one] at this
  -- the monomials of the certificate
  set N := Q.totalDegree with hN
  let z : Polynomials K (n+1) := freshVariable n
  let ef : Polynomials K (n+1) := extendPolynomial f
  let J := Q.support.filter (fun s => s (Sum.inr 1) = 0 ∧ s (Sum.inr 0) ≠ 0)
  let T : (Fin m ⊕ Fin 2 →₀ ℕ) → Polynomials K (n+1) :=
    fun s => (∏ i, extendPolynomial (F i) ^ s (Sum.inl i)) * z ^ s (Sum.inr 0)
  have hdeg : ∀ s ∈ Q.support, (∑ i, s (Sum.inl i)) + s (Sum.inr 0) + s (Sum.inr 1) ≤ N := by
    intro s hs
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type, Fin.sum_univ_two] at this
    omega
  have hTpow : ∀ s ∈ J, ∃ t : R', (t : Polynomials K (n+1)) = T s ^ M ∧ t ∈ 𝔪 := by
    intro s hs
    obtain ⟨hsQ, -, hb⟩ := Finset.mem_filter.1 hs
    have hd := hdeg s hsQ
    set α := ∑ i, s (Sum.inl i) with hα
    set b := s (Sum.inr 0) with hbdef
    have hαM : α < M := by omega
    have hbM : M ≤ b * M := Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hb)
    obtain ⟨e, he⟩ : ∃ e, b * M = α + (e + 1) := ⟨b * M - α - 1, by omega⟩
    let zR : R' := g ((0 : Fin 2).natAdd m)
    refine ⟨(∏ i, g (i.castAdd 2) ^ s (Sum.inl i)) * zR ^ (e+1), ?_, ?_⟩
    · have h1 : ((g ((0 : Fin 2).natAdd m) : R') : Polynomials K (n+1)) = z := ps_U F f M
      have h2 : ∀ i, ((g (i.castAdd 2) : R') : Polynomials K (n+1)) = z * extendPolynomial (F i) ^ M :=
        fun i => ps_castAdd F f M i
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, zR, h1, h2, T,
        mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, ← hα, ← hbdef, he, pow_add]
      have : ∏ i, extendPolynomial (F i) ^ (M * s (Sum.inl i))
          = ∏ i, extendPolynomial (F i) ^ (s (Sum.inl i) * M) :=
        Finset.prod_congr rfl (fun i _ => by rw [mul_comm])
      rw [this]; ring
    · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self _)) _ (Nat.succ_pos _))
  -- the integral extension
  let S := Algebra.adjoin R' (T '' (J : Set _))
  have hMpos : 0 < M := by omega
  haveI : Algebra.IsIntegral R' S := by
    refine Algebra.IsIntegral.adjoin (fun y hy => ?_)
    obtain ⟨s, hs, rfl⟩ := hy
    obtain ⟨t, ht, -⟩ := hTpow s hs
    refine IsIntegral.of_pow hMpos ?_
    rw [← ht]
    exact isIntegral_algebraMap
  have hinj : Function.Injective (algebraMap R' S) := by
    intro x y h
    exact Subtype.ext (congrArg (fun s : S => (s : Polynomials K (n+1))) h)
  obtain ⟨Qn, hQn, hover⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) 𝔪
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj]; exact bot_le)
  have hmem : ∀ r ∈ 𝔪, algebraMap R' S r ∈ Qn := by
    intro r hr
    rw [← hover] at hr
    exact hr
  have hTS : ∀ s ∈ J, T s ∈ S := fun s hs => Algebra.subset_adjoin ⟨s, hs, rfl⟩
  let tS : J → S := fun s => ⟨T s.1, hTS s.1 s.2⟩
  have htQ : ∀ s : J, tS s ∈ Qn := by
    intro s
    obtain ⟨t, ht, htm⟩ := hTpow s.1 s.2
    have : tS s ^ M = algebraMap R' S t := by
      apply Subtype.ext
      change T s.1 ^ M = (t : Polynomials K (n+1))
      exact ht.symm
    exact hQn.isPrime.mem_of_pow_mem M (this ▸ hmem t htm)
  let vR : R' := g ((1 : Fin 2).natAdd m)
  have hvR : (vR : Polynomials K (n+1)) = 1 - z * ef := ps_V F f M
  let yS : S := 1 - algebraMap R' S vR
  have hyS : (yS : Polynomials K (n+1)) = z * ef := by
    change 1 - (vR : Polynomials K (n+1)) = z * ef
    rw [hvR, sub_sub_cancel]
  -- the identity `Q(F, 1/f, 0) = 0`, cleared of denominators
  have hbase : ∑ s ∈ Q.support.filter (fun s => s (Sum.inr 1) = 0),
      C (coeff s Q) * (∏ i, F i ^ s (Sum.inl i)) * f ^ (N - s (Sum.inr 0)) = 0 := by
    let L := FractionRing (Polynomials K n)
    let a := algebraMap (Polynomials K n) L
    have ha : Function.Injective a := IsFractionRing.injective (Polynomials K n) L
    have hfL : a f ≠ 0 := (map_ne_zero_iff _ ha).2 hf
    let ψ : Polynomials K (n+1) →+* L :=
      eval₂Hom (a.comp C) (Fin.snoc (fun i : Fin n => a (X i)) (a f)⁻¹)
    have hψext : ∀ h : Polynomials K n, ψ (extendPolynomial h) = a h := by
      intro h
      have : ψ.comp (rename (R := K) Fin.castSucc).toRingHom = a := by
        apply ringHom_ext
        · intro r; simp [ψ]
        · intro i; simp [ψ]
      exact congrArg (fun q => q h) this
    have hψz : ψ (freshVariable n) = (a f)⁻¹ := by simp [ψ, freshVariable]
    let val : Fin m ⊕ Fin 2 → L := Sum.elim (fun i => a (F i)) (fun j => if j = 0 then (a f)⁻¹ else 0)
    have hcomp : ψ.comp (certificateSubstitute F f) = eval₂Hom (a.comp C) val := by
      apply ringHom_ext
      · intro r
        simp [certificateSubstitute, ψ, val]
      · intro i
        rcases i with i | j
        · simp [certificateSubstitute, val, hψext]
        · fin_cases j
          · simp [certificateSubstitute, val, hψz]
          · simp [certificateSubstitute, val, hψz, hψext, inv_mul_cancel₀ hfL]
    have h0 : eval₂ (a.comp C) val Q = 0 := by
      have := congrArg (fun q => q Q) hcomp
      change ψ (certificateSubstitute F f Q) = eval₂ (a.comp C) val Q at this
      rw [← this, hQ.1, map_zero]
    apply ha
    rw [map_zero, map_sum]
    have h1 : eval₂ (a.comp C) val Q * a f ^ N = ∑ s ∈ Q.support.filter (fun s => s (Sum.inr 1) = 0),
        a (C (coeff s Q) * (∏ i, F i ^ s (Sum.inl i)) * f ^ (N - s (Sum.inr 0))) := by
      rw [eval₂_eq', Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      rw [Fintype.prod_sum_type, Fin.prod_univ_two]
      simp only [val, Sum.elim_inl, Sum.elim_inr, one_ne_zero, if_true, if_false]
      by_cases h2 : s (Sum.inr 1) = 0
      · have hb : s (Sum.inr 0) ≤ N := by have := hdeg s hs; omega
        rw [if_pos h2, h2, pow_zero, mul_one, map_mul, map_mul, map_prod, map_pow]
        simp only [map_pow, RingHom.comp_apply]
        have : a f ^ N = a f ^ (N - s (Sum.inr 0)) * a f ^ s (Sum.inr 0) := by
          rw [← pow_add, Nat.sub_add_cancel hb]
        rw [this, inv_pow]
        have hne : a f ^ s (Sum.inr 0) ≠ 0 := pow_ne_zero _ hfL
        rw [show ∀ (A P Y X : L), A * (P * Y⁻¹) * (X * Y) = (A*P)*X * (Y⁻¹ * Y) from
          fun _ _ _ _ => by ring, inv_mul_cancel₀ hne, mul_one]
      · rw [if_neg h2, zero_pow h2]; ring
    rw [← h1, h0, zero_mul]
  have hslice : ∀ s ∈ Q.support, s (Sum.inr 1) = 0 → s (Sum.inr 0) = 0 → s = 0 ∧ coeff s Q = 1 := by
    intro s hs h1 h0
    let t : Fin m →₀ ℕ := s.comapDomain Sum.inl Sum.inl_injective.injOn
    have hst : s = t.mapDomain Sum.inl := by
      ext x
      rcases x with i | j
      · rw [Finsupp.mapDomain_apply Sum.inl_injective]; rfl
      · rw [Finsupp.mapDomain_of_notMem_range]
        · fin_cases j <;> assumption
        · simp
    have hco : ∀ u : Fin m →₀ ℕ, coeff u (certificateSlice Q) = coeff (u.mapDomain Sum.inl) Q := by
      intro u
      have : ∀ p : Certificate K m, coeff u (certificateSlice p) = coeff (u.mapDomain Sum.inl) p := by
        intro p
        induction p using MvPolynomial.induction_on' with
        | monomial d c =>
          have hsl : certificateSlice (monomial d c) = if (d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0)
              then monomial (d.comapDomain Sum.inl Sum.inl_injective.injOn) c else 0 := by
            have e : certificateSlice (monomial d c)
                = C c * ((∏ i : Fin m, X i ^ d (Sum.inl i)) * ∏ j : Fin 2, (0 : Polynomials K m) ^ d (Sum.inr j)) := by
              unfold certificateSlice
              rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
              rfl
            rw [e, Fin.prod_univ_two]
            split_ifs with h
            · rw [h.1, h.2, pow_zero, mul_one, mul_one, monomial_eq,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              rfl
            · rcases not_and_or.1 h with h | h
              · rw [zero_pow h]; ring
              · rw [zero_pow h]; ring
          have hiff : ((d (Sum.inr 0) = 0 ∧ d (Sum.inr 1) = 0) ∧ d.comapDomain Sum.inl Sum.inl_injective.injOn = u)
              ↔ d = u.mapDomain Sum.inl := by
            constructor
            · rintro ⟨⟨h0, h1⟩, h⟩
              ext x
              rcases x with i | j
              · rw [Finsupp.mapDomain_apply Sum.inl_injective, ← h]; rfl
              · rw [Finsupp.mapDomain_of_notMem_range]
                · fin_cases j <;> assumption
                · simp
            · intro h
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · rw [h, Finsupp.mapDomain_of_notMem_range]; simp
              · rw [h, Finsupp.mapDomain_of_notMem_range]; simp
              · ext i
                rw [Finsupp.comapDomain_apply, h, Finsupp.mapDomain_apply Sum.inl_injective]
          rw [hsl, coeff_monomial]
          by_cases h : d = u.mapDomain Sum.inl
          · obtain ⟨h1, h2⟩ := hiff.2 h
            rw [if_pos h, if_pos h1, coeff_monomial, if_pos h2]
          · rw [if_neg h]
            split_ifs with h1
            · rw [coeff_monomial, if_neg (fun h2 => h (hiff.1 ⟨h1, h2⟩))]
            · rw [coeff_zero]
        | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq]
      exact this Q
    have h2 := hco t
    rw [← hst, hQ.2, coeff_one] at h2
    have hsc : coeff s Q ≠ 0 := mem_support_iff.1 hs
    by_cases ht : (0 : Fin m →₀ ℕ) = t
    · rw [if_pos ht] at h2
      refine ⟨?_, h2.symm⟩
      rw [hst, ← ht, Finsupp.mapDomain_zero]
    · rw [if_neg ht] at h2
      exact absurd h2.symm hsc
  have h0mem : (0 : Fin m ⊕ Fin 2 →₀ ℕ) ∈ Q.support ∧ coeff 0 Q = 1 := by
    have : coeff 0 Q = 1 := by
      have h := congrArg (fun p => constantCoeff p) hQ.2
      have h2 : (constantCoeff (R := K) (σ := Fin m)).comp (certificateSlice (K := K) (m := m))
          = constantCoeff := by
        apply ringHom_ext
        · intro r; simp [certificateSlice]
        · intro i; rcases i with i | j <;> simp [certificateSlice]
      have h3 := congrArg (fun q => q Q) h2
      change constantCoeff (certificateSlice Q) = constantCoeff Q at h3
      rw [← constantCoeff_eq, ← h3]
      simpa using h
    exact ⟨mem_support_iff.2 (by rw [this]; exact one_ne_zero), this⟩
  have hsplit : Q.support.filter (fun s => s (Sum.inr 1) = 0) = insert 0 J := by
    ext s
    simp only [J, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hs, h1⟩
      by_cases h0 : s (Sum.inr 0) = 0
      · exact Or.inl (hslice s hs h1 h0).1
      · exact Or.inr ⟨hs, h1, h0⟩
    · rintro (rfl | ⟨hs, h1, -⟩)
      · exact ⟨h0mem.1, rfl⟩
      · exact ⟨hs, h1⟩
  have h0J : (0 : Fin m ⊕ Fin 2 →₀ ℕ) ∉ J := by simp [J]
  rw [hsplit, Finset.sum_insert h0J] at hbase
  have h00 : C (coeff 0 Q) * (∏ i, F i ^ (0 : Fin m ⊕ Fin 2 →₀ ℕ) (Sum.inl i))
      * f ^ (N - (0 : Fin m ⊕ Fin 2 →₀ ℕ) (Sum.inr 0)) = f ^ N := by
    rw [h0mem.2]; simp
  rw [h00] at hbase
  have hbase2 : (z * ef) ^ N + ∑ s ∈ J, C (coeff s Q) * T s * (z * ef) ^ (N - s (Sum.inr 0)) = 0 := by
    have := congrArg (fun p => z ^ N * extendPolynomial p) hbase
    have he0 : extendPolynomial (0 : Polynomials K n) = 0 := map_zero (rename Fin.castSucc)
    simp only [he0, mul_zero] at this
    rw [← this]
    have he : ∀ p : Polynomials K n, extendPolynomial p = rename Fin.castSucc p := fun _ => rfl
    simp only [he, map_add, map_sum, map_mul, map_pow, map_prod, rename_C]
    rw [mul_add, Finset.mul_sum, mul_pow]
    congr 1
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hsQ := (Finset.mem_filter.1 hs).1
    have hb : s (Sum.inr 0) ≤ N := by have := hdeg s hsQ; omega
    have hz : z ^ N = z ^ s (Sum.inr 0) * z ^ (N - s (Sum.inr 0)) := by
      rw [← pow_add, Nat.add_sub_cancel' hb]
    have hef : ef = rename Fin.castSucc f := rfl
    simp only [T, he, mul_pow, hef]
    rw [hz]; ring
  have hfin : yS ^ N ∈ Qn := by
    have : yS ^ N = -∑ s : J, algebraMap R' S (algebraMap K R' (coeff s.1 Q)) * tS s * yS ^ (N - s.1 (Sum.inr 0)) := by
      apply Subtype.ext
      have h1 : ((∑ s : J, algebraMap R' S (algebraMap K R' (coeff s.1 Q)) * tS s * yS ^ (N - s.1 (Sum.inr 0)) : S)
          : Polynomials K (n+1)) = ∑ s ∈ J, C (coeff s Q) * T s * (z * ef) ^ (N - s (Sum.inr 0)) := by
        rw [AddSubmonoidClass.coe_finsetSum]
        rw [← Finset.sum_coe_sort J (fun s => C (coeff s Q) * T s * (z * ef) ^ (N - s (Sum.inr 0)))]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, hyS]
        rfl
      rw [SubmonoidClass.coe_pow, hyS, NegMemClass.coe_neg, h1]
      exact eq_neg_of_add_eq_zero_left hbase2
    rw [this]
    exact neg_mem (Ideal.sum_mem _ (fun s _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (htQ s))))
  have hyQ : yS ∈ Qn := hQn.isPrime.mem_of_pow_mem N hfin
  have h1 : (1 : S) ∈ Qn := by
    have hv : algebraMap R' S vR ∈ Qn := hmem _ (Ideal.subset_span (Set.mem_range_self _))
    have := Qn.add_mem hyQ hv
    have e : yS + algebraMap R' S vR = 1 := by simp only [yS]; ring
    rwa [e] at this
  exact hQn.ne_top ((Ideal.eq_top_iff_one _).2 h1)

end APSCounting893.Main.Supplement.Dev.Powered
end

section
set_option autoImplicit false

namespace APSCounting893.Main.Supplement

theorem chk_integral_iff_powered_nonaps (n m : ℕ) (F : PolynomialMap ℂ n m)
    (f : Polynomials ℂ n) (D : ℕ) (hD : certificateBound F f ≤ D) :
    IntegralOverGenerators F f ↔ ¬ hasAPS (poweredSystem F f (D + 1)) := by
  have h : hasAPS (poweredSystem F f (D + 1)) ↔ AlgebraicAPS (poweredSystem F f (D + 1)) := Iff.rfl
  rw [h, Dev.Powered.aps_iff]
  constructor
  · intro hint hall
    obtain ⟨Q, hQ, hd⟩ := (certificate_degree_bound n m F f hint).1
    obtain ⟨P, hP, h0⟩ := Dev.Powered.annihilator_of_cert F f (D+1) Q hQ
      (Nat.lt_succ_of_le (le_trans hd hD))
    exact h0 (hall P hP)
  · intro hnot
    push Not at hnot
    obtain ⟨P, hP, h0⟩ := hnot
    exact Dev.Powered.integral_of_annihilator F f (D+1) P hP h0

end APSCounting893.Main.Supplement
end

theorem solution : type_of% @APSCounting893.Main.Supplement.chk_integral_iff_powered_nonaps := @APSCounting893.Main.Supplement.chk_integral_iff_powered_nonaps
