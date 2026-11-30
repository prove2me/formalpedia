-- Prove2me | Definitions.hex_cf.hex_22.Def_RSLDCap4
-- name    : RSLDCap4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:35.33014+00:00
-- url     : https://prove2.me/theorems/cf22ced2-6ead-424f-bf87-5859454921de
-- title:
--   RS list decoding library, part 4
-- statement:
--   Part 4 of a library formalizing the interpolation step (Section 3) of the capacity-achieving list decoder for Reed–Solomon codes.
--
--   This part proves the interpolation theorem. For $0<\varepsilon$ and $0<\theta<1$ there is $d_0\ge2$ such that for every $d\ge d_0$, every $n$ with $d<K=\lfloor(1-\theta)\varepsilon n\rfloor$, every prime $q$ and all $\alpha,y\in\mathbb F_q^n$, there is a nonzero differential polynomial $Q$ in the interpolation space with parameters $(m=d^3,A,K,B,W,C)$ that satisfies the local constraints of multiplicity $m$ at every point $(\alpha_i,y_i)$ (rank-nullity against the local rank bound, Lemma 3.12). It also proves that such a $Q$ annihilates every close codeword (Proposition 3.13): if $\deg P<K$ and $P(\alpha_i)=y_i$ for at least $A$ distinct indices, then
--   $$Q(X,P,P^{[1]},\dots,P^{[d]})=0,$$
--   using that the local constraints give a root of multiplicity $m$ at each agreeing point (Lemma 3.1) while the specialization has degree below $mA$.
--
--   It builds on Parts 1–3; all statements are proved, without additional axioms.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Definitions.hex_01.hex_62.Def_RSLDCap3

section
noncomputable section

namespace RSListDecoding

variable {F : Type*} [Field F]
variable {ι : Type*} [Fintype ι]
variable {V W : Type*}
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable [AddCommGroup W] [Module F W] [FiniteDimensional F W]

def aggregateLinearMap (φ : ι → V →ₗ[F] W) : V →ₗ[F] (ι → W) :=
  LinearMap.pi φ

omit [Fintype ι] [FiniteDimensional F V] [FiniteDimensional F W] in
@[simp]
theorem aggregateLinearMap_apply (φ : ι → V →ₗ[F] W) (v : V) (i : ι) :
    aggregateLinearMap φ v i = φ i v :=
  rfl

theorem finrank_pi_const :
    Module.finrank F (ι → W) = Fintype.card ι * Module.finrank F W := by
  rw [Module.finrank_pi_fintype]
  simp

theorem exists_ne_zero_forall_apply_eq_zero
    (φ : ι → V →ₗ[F] W)
    (hφ : Fintype.card ι * Module.finrank F W < Module.finrank F V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, φ i v = 0 := by
  let Φ : V →ₗ[F] (ι → W) := aggregateLinearMap φ
  have hdim : Module.finrank F (ι → W) < Module.finrank F V := by
    simpa only [finrank_pi_const] using hφ
  have hker : LinearMap.ker Φ ≠ ⊥ := Φ.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v, hvker, hvne⟩ := (Submodule.ne_bot_iff Φ.ker).mp hker
  refine ⟨v, hvne, fun i ↦ ?_⟩
  have hvzero : Φ v = 0 := LinearMap.mem_ker.mp hvker
  simpa only [Φ, aggregateLinearMap_apply, Pi.zero_apply] using congrFun hvzero i

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

def pointConstraintMap {q d m A K B W C : ℕ}
    (alpha y : ZMod q) :
    interpolationSpace q d m A K B W C →ₗ[ZMod q]
      contactEnvelopeSpace (R := ZMod q) (d := d) m W :=
  LinearMap.codRestrict
    (contactEnvelopeSpace (R := ZMod q) (d := d) m W)
    ((receivedConstraintMap (R := ZMod q) (d := d) m alpha y).domRestrict
      (interpolationSpace q d m A K B W C))
    (fun Q => by
      change receivedConstraintMap (d := d) m alpha y Q.1 ∈
        contactEnvelopeSpace (R := ZMod q) (d := d) m W
      rw [receivedConstraintMap_eq_localConstraintMap_translatedTruncation]
      apply localConstraintMap_mem_contactEnvelopeSpace
      exact translatedTruncation_mem_localVSpace Q.2 alpha y)

@[simp]
theorem pointConstraintMap_coe {q d m A K B W C : ℕ}
    (alpha y : ZMod q) (Q : interpolationSpace q d m A K B W C) :
    (pointConstraintMap alpha y Q : LocalPolynomial (ZMod q) d) =
      receivedConstraintMap (d := d) m alpha y Q.1 :=
  rfl

theorem pointConstraintMap_eq_zero_iff_satisfiesLocalConstraints
    {q d m A K B W C : ℕ}
    (alpha y : ZMod q) (Q : interpolationSpace q d m A K B W C) :
    pointConstraintMap alpha y Q = 0 ↔
      SatisfiesLocalConstraints m alpha y Q.1 := by
  rw [satisfiesLocalConstraints_iff_receivedConstraintMap_eq_zero]
  constructor
  · intro h
    have := congrArg
      (fun F : contactEnvelopeSpace (R := ZMod q) (d := d) m W =>
        (F.1 : LocalPolynomial (ZMod q) d)) h
    simpa using this
  · intro h
    apply Subtype.ext
    simpa using h

theorem exists_nonzero_interpolant_satisfying_constraints
    {q d m A K B W C n : ℕ} [Fact (Nat.Prime q)]
    (hd : 0 < d)
    (hdim :
      n * Module.finrank (ZMod q)
          (contactEnvelopeSpace (R := ZMod q) (d := d) m W) <
        Module.finrank (ZMod q)
          (interpolationSpace q d m A K B W C))
    (alpha y : Fin n → ZMod q) :
    ∃ Q : DifferentialPolynomial q d,
      Q ≠ 0 ∧ Q ∈ interpolationSpace q d m A K B W C ∧
      ∀ i : Fin n, SatisfiesLocalConstraints m (alpha i) (y i) Q := by
  let sourceBasis := interpolationSpaceBasis q d m A K B W C
  letI : Module.Finite (ZMod q)
      (interpolationSpace q d m A K B W C) :=
    Module.Finite.of_basis sourceBasis
  let code :
      {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e} →
        ContactEnvelopeCode d m W := encodeContactEnvelope hd
  letI : Fintype
      {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e} :=
    Fintype.ofInjective code (by
      simpa [code] using encodeContactEnvelope_injective (m := m) (W := W) hd)
  let targetBasis : Module.Basis
      {e : LocalVariable d →₀ ℕ // ContactEnvelopeExponent (d := d) m W e}
      (ZMod q) (contactEnvelopeSpace (R := ZMod q) (d := d) m W) :=
    MvPolynomial.basisRestrictSupport (ZMod q)
      {e | ContactEnvelopeExponent (d := d) m W e}
  letI : Module.Finite (ZMod q)
      (contactEnvelopeSpace (R := ZMod q) (d := d) m W) :=
    Module.Finite.of_basis targetBasis
  obtain ⟨Q, hQne, hQconstraints⟩ :=
    exists_ne_zero_forall_apply_eq_zero
      (F := ZMod q) (ι := Fin n)
      (fun i => pointConstraintMap (alpha i) (y i)) (by simpa using hdim)
  refine ⟨Q.1, ?_, Q.2, fun i => ?_⟩
  · intro hzero
    apply hQne
    apply Subtype.ext
    exact hzero
  · exact (pointConstraintMap_eq_zero_iff_satisfiesLocalConstraints
      (alpha i) (y i) Q).mp (hQconstraints i)

theorem exists_nonzero_interpolant_of_shell
    {q d A K B W C H R n : ℕ} [Fact (Nat.Prime q)]
    (hd : 0 < d)
    (hH : H ≤ d ^ 3) (hdegree : C + 2 * H ≤ B)
    (hweighted : (K - 1) * (C + 3 * H) ≤ d ^ 3 * A)
    (hshell : scaledExponentCount d (W + d ^ 3) ≤
      R * goodScaledExponentCount d W C)
    (harithmetic : n * (4 * d ^ 8 * R) < (K - 1) * H ^ 3)
    (alpha y : Fin n → ZMod q) :
    ∃ Q : DifferentialPolynomial q d,
      Q ≠ 0 ∧ Q ∈ interpolationSpace q d (d ^ 3) A K B W C ∧
      ∀ i : Fin n, SatisfiesLocalConstraints (d ^ 3) (alpha i) (y i) Q := by
  apply exists_nonzero_interpolant_satisfying_constraints hd _ alpha y
  exact total_contactEnvelope_finrank_lt_interpolationSpace
    hd hH hdegree hweighted hshell harithmetic

end RSListDecoding
end
end

section
noncomputable section

open scoped BigOperators

namespace RSListDecoding

open Polynomial

variable {R S : Type*}

theorem coeff_hasseDerivative [Semiring R] (P : Polynomial R) (ell n : ℕ) :
    (hasseDerivative ell P).coeff n =
      (Nat.choose (n + ell) ell : R) * P.coeff (n + ell) := by
  exact Polynomial.hasseDeriv_coeff ell P n

theorem hasseDerivative_map [Semiring R] [Semiring S] (f : R →+* S)
    (P : Polynomial R) (ell : ℕ) :
    hasseDerivative ell (P.map f) = (hasseDerivative ell P).map f := by
  ext n
  simp only [coeff_hasseDerivative, coeff_map, map_mul, map_natCast]

theorem hasseTaylor_forward [CommSemiring R] (P : Polynomial R) (x t : R) :
    P.eval (x + t) =
      ∑ ell ∈ Finset.range (P.natDegree + 1),
        hasseDerivativeAt ell P x * t ^ ell := by
  rw [add_comm, ← Polynomial.taylor_eval x P t]
  rw [Polynomial.eval_eq_sum_range]
  simp only [Polynomial.natDegree_taylor, Polynomial.taylor_coeff, hasseDerivativeAt]

theorem hasseTaylor_forward_of_natDegree_lt [CommSemiring R]
    (P : Polynomial R) {k : ℕ} (hP : P.natDegree < k) (x t : R) :
    P.eval (x + t) =
      ∑ ell ∈ Finset.range k, hasseDerivativeAt ell P x * t ^ ell := by
  rw [add_comm, ← Polynomial.taylor_eval x P t]
  rw [Polynomial.eval_eq_sum_range' (n := k)]
  · simp only [Polynomial.taylor_coeff, hasseDerivativeAt]
  · simpa only [Polynomial.natDegree_taylor] using hP

theorem hasseTaylor_backward [CommRing R] (P : Polynomial R) (x t : R) :
    P.eval x =
      ∑ ell ∈ Finset.range (P.natDegree + 1),
        hasseDerivativeAt ell P (x + t) * (-t) ^ ell := by
  simpa only [add_neg_cancel_right] using hasseTaylor_forward P (x + t) (-t)

theorem hasseTaylor_backward_of_natDegree_lt [CommRing R]
    (P : Polynomial R) {k : ℕ} (hP : P.natDegree < k) (x t : R) :
    P.eval x =
      ∑ ell ∈ Finset.range k,
        hasseDerivativeAt ell P (x + t) * (-t) ^ ell := by
  simpa only [add_neg_cancel_right] using
    hasseTaylor_forward_of_natDegree_lt P hP (x + t) (-t)

theorem hasseTaylor_forward_eval₂ [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (P : Polynomial R) {k : ℕ} (hP : P.natDegree < k)
    (x t : S) :
    P.eval₂ f (x + t) =
      ∑ ell ∈ Finset.range k,
        (hasseDerivative ell P).eval₂ f x * t ^ ell := by
  have hmap : (P.map f).natDegree < k :=
    (Polynomial.natDegree_map_le (p := P) (f := f)).trans_lt hP
  simpa only [Polynomial.eval_map, hasseDerivativeAt, hasseDerivative_map] using
    hasseTaylor_forward_of_natDegree_lt (P.map f) hmap x t

theorem hasseTaylor_backward_eval₂ [CommRing R] [CommRing S]
    (f : R →+* S) (P : Polynomial R) {k : ℕ} (hP : P.natDegree < k)
    (x t : S) :
    P.eval₂ f x =
      ∑ ell ∈ Finset.range k,
        (hasseDerivative ell P).eval₂ f (x + t) * (-t) ^ ell := by
  have hmap : (P.map f).natDegree < k :=
    (Polynomial.natDegree_map_le (p := P) (f := f)).trans_lt hP
  simpa only [Polynomial.eval_map, hasseDerivativeAt, hasseDerivative_map] using
    hasseTaylor_backward_of_natDegree_lt (P.map f) hmap x t

end RSListDecoding
end
end

section
noncomputable section

open scoped BigOperators

namespace RSListDecoding

open Polynomial

variable {R : Type*} [CommRing R]

def hiddenTaylorCorrection (P : Polynomial R) (alpha : R) (j : ℕ) : Polynomial R :=
  X * ((hasseDerivative j P).comp (C alpha + X) * (-X) ^ (j - 1))

def hiddenTaylorRemainder (d : ℕ) (P : Polynomial R) (alpha : R) : Polynomial R :=
  ∑ j ∈ Finset.Ico (d + 1) (max (d + 1) (P.natDegree + 1)),
    (hasseDerivative j P).comp (C alpha + X) * (-X) ^ (j - 1)

@[simp]
theorem hiddenTaylorRemainder_eq_zero_of_natDegree_le (d : ℕ) (P : Polynomial R)
    (alpha : R) (hP : P.natDegree ≤ d) :
    hiddenTaylorRemainder d P alpha = 0 := by
  rw [hiddenTaylorRemainder, max_eq_left (Nat.add_le_add_right hP 1)]
  simp

theorem hiddenTaylorCorrection_eq_signed (P : Polynomial R) (alpha : R) {j : ℕ}
    (hj : 1 ≤ j) :
    hiddenTaylorCorrection P alpha j =
      C ((-1 : R) ^ (j + 1)) * X ^ j *
        (hasseDerivative j P).comp (C alpha + X) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [hiddenTaylorCorrection, Nat.add_sub_cancel_left]
  rw [show (-X : Polynomial R) = (-1) * X by ring, mul_pow]
  simp only [map_pow, map_neg, map_one]
  simp only [Nat.add_comm 1 i]
  rw [show i + 1 + 1 = i + 2 by omega, pow_add, pow_succ]
  ring

theorem hiddenTaylor_identity (d : ℕ) (P : Polynomial R) (alpha : R) :
    P.comp (C alpha + X) =
      C (P.eval alpha) +
        ∑ j ∈ Finset.Ico 1 (d + 1), hiddenTaylorCorrection P alpha j +
          X * hiddenTaylorRemainder d P alpha := by
  let N := max (d + 1) (P.natDegree + 1)
  have hdeg : P.natDegree < N :=
    (Nat.lt_succ_self P.natDegree).trans_le (le_max_right _ _)
  have hbackward :=
    hasseTaylor_backward_eval₂ (C : R →+* Polynomial R) P hdeg (C alpha) X
  have hN : 0 < N := by
    dsimp [N]
    exact (Nat.succ_pos P.natDegree).trans_le (le_max_right _ _)
  have hsplit0 : Finset.range N = {0} ∪ Finset.Ico 1 N := by
    rw [Finset.range_eq_Ico, Finset.singleton_union]
    simpa using (Finset.insert_Ico_add_one_left_eq_Ico hN).symm
  have hsplitd : Finset.Ico 1 N =
      Finset.Ico 1 (d + 1) ∪ Finset.Ico (d + 1) N := by
    have hdN : d + 1 ≤ N := by
      dsimp [N]
      exact le_max_left _ _
    simpa only [Nat.succ_eq_add_one] using
      (Finset.Ico_union_Ico_eq_Ico (Nat.succ_le_succ d.zero_le) hdN).symm
  have hdisjoint0 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 N) := by
    simp
  have hdisjointd :
      Disjoint (Finset.Ico 1 (d + 1)) (Finset.Ico (d + 1) N) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  rw [hsplit0, Finset.sum_union hdisjoint0] at hbackward
  rw [hsplitd, Finset.sum_union hdisjointd] at hbackward
  simp only [Finset.sum_singleton, hasseDerivative, Polynomial.hasseDeriv_zero',
    Polynomial.eval₂_at_apply, pow_zero, mul_one] at hbackward
  change C (P.eval alpha) =
    P.comp (C alpha + X) +
      ((∑ j ∈ Finset.Ico 1 (d + 1),
          (hasseDerivative j P).comp (C alpha + X) * (-X) ^ j) +
        ∑ j ∈ Finset.Ico (d + 1) N,
          (hasseDerivative j P).comp (C alpha + X) * (-X) ^ j) at hbackward
  have hcorrection (j : ℕ) (hj : 1 ≤ j) :
      hiddenTaylorCorrection P alpha j =
        -((hasseDerivative j P).comp (C alpha + X) * (-X) ^ j) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [hiddenTaylorCorrection, Nat.add_sub_cancel_left]
    ring
  have hfirst :
      (∑ j ∈ Finset.Ico 1 (d + 1), hiddenTaylorCorrection P alpha j) =
        -∑ j ∈ Finset.Ico 1 (d + 1),
          (hasseDerivative j P).comp (C alpha + X) * (-X) ^ j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact hcorrection j (Finset.mem_Ico.mp hj).1
  have htail :
      X * hiddenTaylorRemainder d P alpha =
        -∑ j ∈ Finset.Ico (d + 1) N,
          (hasseDerivative j P).comp (C alpha + X) * (-X) ^ j := by
    dsimp [N]
    rw [hiddenTaylorRemainder, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Nat.succ_le_succ d.zero_le).trans (Finset.mem_Ico.mp hj).1
    exact hcorrection j hj1
  rw [hfirst, htail]
  rw [hbackward]
  ring

theorem hiddenTaylor_identity_signed (d : ℕ) (P : Polynomial R) (alpha : R) :
    P.comp (C alpha + X) =
      C (P.eval alpha) +
        ∑ j ∈ Finset.Ico 1 (d + 1),
          C ((-1 : R) ^ (j + 1)) * X ^ j *
            (hasseDerivative j P).comp (C alpha + X) +
          X * hiddenTaylorRemainder d P alpha := by
  rw [hiddenTaylor_identity]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  exact hiddenTaylorCorrection_eq_signed P alpha (Finset.mem_Ico.mp hj).1

theorem X_pow_dvd_hiddenTaylorRemainder (d : ℕ) (P : Polynomial R) (alpha : R) :
    X ^ d ∣ hiddenTaylorRemainder d P alpha := by
  rw [hiddenTaylorRemainder]
  apply Finset.dvd_sum
  intro j hj
  have hdj : d ≤ j - 1 := by
    have := (Finset.mem_Ico.mp hj).1
    omega
  exact dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd_of_le (by exact ⟨-1, by ring⟩ : X ∣ (-X)) hdj) _

theorem hiddenTaylor_numerator_eq (d : ℕ) (P : Polynomial R) (alpha : R) :
    P.comp (C alpha + X) - C (P.eval alpha) -
        ∑ j ∈ Finset.Ico 1 (d + 1),
          C ((-1 : R) ^ (j + 1)) * X ^ j *
            (hasseDerivative j P).comp (C alpha + X) =
      X * hiddenTaylorRemainder d P alpha := by
  rw [hiddenTaylor_identity_signed]
  ring

end RSListDecoding
end
end

section
noncomputable section

open scoped BigOperators

namespace RSListDecoding

open MvPolynomial Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]
variable {d m : ℕ}

theorem contactOrder_pow_dvd_monomialSpecialization
    (f : R →+* S) (g : LocalVariable d → S) (t : S)
    (hT : g (localT d) = t)
    (hE : t ^ d ∣ g (localE d))
    (e : LocalVariable d →₀ ℕ) :
    t ^ contactOrder d e ∣
      f (1 : R) * e.prod fun v exponent => g v ^ exponent := by
  have hprod :
      (∏ v ∈ e.support, t ^ (contactWeight d v * e v)) ∣
        ∏ v ∈ e.support, g v ^ e v := by
    apply Finset.prod_dvd_prod_of_dvd
    intro v hv
    rcases v with (_ | (_ | j))
    · have hT' : g none = t := by simpa [localT] using hT
      rw [hT']
      simp [contactWeight]
    · simpa [contactWeight, localE, pow_mul] using
        (pow_dvd_pow_of_dvd hE (e (some none)))
    · simp [contactWeight]
  simpa [contactOrder, Finsupp.sum, Finsupp.prod,
    Finset.prod_pow_eq_pow_sum] using hprod

theorem pow_dvd_eval₂Hom_of_lowContact_coeff_zero
    (F : LocalPolynomial R d)
    (hcoeff : ∀ e, contactOrder d e < m → MvPolynomial.coeff e F = 0)
    (f : R →+* S) (g : LocalVariable d → S) (t : S)
    (hT : g (localT d) = t)
    (hE : t ^ d ∣ g (localE d)) :
    t ^ m ∣ MvPolynomial.eval₂Hom f g F := by
  rw [F.as_sum, map_sum]
  apply Finset.dvd_sum
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial]
  have hne : MvPolynomial.coeff e F ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hm : m ≤ contactOrder d e := by
    by_contra h
    exact hne (hcoeff e (Nat.lt_of_not_ge h))
  refine (pow_dvd_pow t hm).trans ?_
  simpa [mul_assoc] using
    ((contactOrder_pow_dvd_monomialSpecialization f g t hT hE e).mul_left
      (f (MvPolynomial.coeff e F)))

theorem coeff_contactTranslate_eq_zero_of_satisfiesLocalConstraints
    (Q : MvPolynomial (JetVariable d) R) (alpha y : R)
    (hQ : SatisfiesLocalConstraints m alpha y Q)
    (e : LocalVariable d →₀ ℕ) (he : contactOrder d e < m) :
    MvPolynomial.coeff e (contactTranslate alpha y Q) = 0 := by
  have h := congrFun hQ (⟨e, he⟩ : LowContactIndex d m)
  change MvPolynomial.coeff e (contactTranslate alpha y Q) = (0 : R) at h
  exact h

theorem X_pow_dvd_contactEvaluation_of_satisfiesLocalConstraints
    (Q : MvPolynomial (JetVariable d) R) (alpha y : R)
    (hQ : SatisfiesLocalConstraints m alpha y Q)
    (E : Polynomial R) (hE : Polynomial.X ^ d ∣ E)
    (jets : Fin d → Polynomial R) :
    Polynomial.X ^ m ∣
      MvPolynomial.eval₂Hom Polynomial.C
        (fun v : LocalVariable d =>
          match v with
          | none => Polynomial.X
          | some none => E
          | some (some j) => jets j)
        (contactTranslate alpha y Q) := by
  apply pow_dvd_eval₂Hom_of_lowContact_coeff_zero
    (F := contactTranslate alpha y Q)
    (fun e he => coeff_contactTranslate_eq_zero_of_satisfiesLocalConstraints
      Q alpha y hQ e he)
    Polynomial.C _ Polynomial.X
  · rfl
  · exact hE

theorem eval₂Hom_contactTranslate_hiddenTaylor
    (Q : MvPolynomial (JetVariable d) R) (P : Polynomial R) (alpha y : R)
    (hy : P.eval alpha = y) :
    MvPolynomial.eval₂Hom Polynomial.C
        (fun v : LocalVariable d =>
          match v with
          | none => Polynomial.X
          | some none => hiddenTaylorRemainder d P alpha
          | some (some j) =>
              (hasseDerivative ((j : ℕ) + 1) P).comp
                (Polynomial.C alpha + Polynomial.X))
        (contactTranslate alpha y Q) =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun v : JetVariable d =>
          match v with
          | none => Polynomial.C alpha + Polynomial.X
          | some j =>
              (hasseDerivative (j : ℕ) P).comp
                (Polynomial.C alpha + Polynomial.X)) Q := by
  simp only [contactTranslate, AlgHom.comp_apply, rewriteUToE, translateToU,
    MvPolynomial.eval₂Hom_bind₁]
  apply MvPolynomial.eval₂Hom_congr rfl ?_ rfl
  funext v
  rcases v with (_ | j)
  · simp [localT]
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cases_zero, Fin.val_zero, hasseDerivative,
        Polynomial.hasseDeriv_zero']
      simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', localT, localU, localE]
      have hJet :
          MvPolynomial.eval₂Hom Polynomial.C
              (fun v : LocalVariable d =>
                match v with
                | none => Polynomial.X
                | some none => hiddenTaylorRemainder d P alpha
                | some (some j) =>
                    (hasseDerivative ((j : ℕ) + 1) P).comp
                      (Polynomial.C alpha + Polynomial.X))
              localJetSum =
            ∑ j : Fin d,
              Polynomial.C ((-1 : R) ^ ((j : ℕ) + 2)) *
                Polynomial.X ^ (j : ℕ) *
                  (hasseDerivative ((j : ℕ) + 1) P).comp
                    (Polynomial.C alpha + Polynomial.X) := by
        simp [localJetSum, localJetTerm, localT, localY]
      rw [hJet]
      have hReindex :
          Polynomial.X *
              (∑ j : Fin d,
                Polynomial.C ((-1 : R) ^ ((j : ℕ) + 2)) *
                  Polynomial.X ^ (j : ℕ) *
                    (hasseDerivative ((j : ℕ) + 1) P).comp
                      (Polynomial.C alpha + Polynomial.X)) =
            ∑ ell ∈ Finset.Ico 1 (d + 1),
              Polynomial.C ((-1 : R) ^ (ell + 1)) * Polynomial.X ^ ell *
                (hasseDerivative ell P).comp
                  (Polynomial.C alpha + Polynomial.X) := by
        let term : ℕ → Polynomial R := fun j =>
          Polynomial.C ((-1 : R) ^ (j + 2)) * Polynomial.X ^ j *
            (hasseDerivative (j + 1) P).comp
              (Polynomial.C alpha + Polynomial.X)
        change Polynomial.X * (∑ j : Fin d, term (j : ℕ)) = _
        rw [Fin.sum_univ_eq_sum_range term d, Finset.sum_Ico_eq_sum_range,
          show d + 1 - 1 = d by omega, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [term]
        simp only [Nat.one_add, pow_succ']
        ring
      rw [mul_add, hReindex]
      calc
        Polynomial.C y +
              (Polynomial.X * hiddenTaylorRemainder d P alpha +
                ∑ ell ∈ Finset.Ico 1 (d + 1),
                  Polynomial.C ((-1 : R) ^ (ell + 1)) * Polynomial.X ^ ell *
                    (hasseDerivative ell P).comp
                      (Polynomial.C alpha + Polynomial.X)) =
            Polynomial.C (P.eval alpha) +
              ∑ ell ∈ Finset.Ico 1 (d + 1),
                Polynomial.C ((-1 : R) ^ (ell + 1)) * Polynomial.X ^ ell *
                  (hasseDerivative ell P).comp
                    (Polynomial.C alpha + Polynomial.X) +
                Polynomial.X * hiddenTaylorRemainder d P alpha := by
                  rw [hy]
                  ring
        _ = P.comp (Polynomial.C alpha + Polynomial.X) :=
          (hiddenTaylor_identity_signed d P alpha).symm
    · simp [localY]

theorem X_pow_dvd_shiftedDifferentialSpecialization_of_contact
    (Q : MvPolynomial (JetVariable d) R) (P : Polynomial R) (alpha y : R)
    (hy : P.eval alpha = y)
    (hQ : SatisfiesLocalConstraints m alpha y Q) :
    Polynomial.X ^ m ∣
      MvPolynomial.eval₂Hom Polynomial.C
        (fun v : JetVariable d =>
          match v with
          | none => Polynomial.C alpha + Polynomial.X
          | some j =>
              (hasseDerivative (j : ℕ) P).comp
                (Polynomial.C alpha + Polynomial.X)) Q := by
  rw [← eval₂Hom_contactTranslate_hiddenTaylor Q P alpha y hy]
  exact X_pow_dvd_contactEvaluation_of_satisfiesLocalConstraints
    Q alpha y hQ (hiddenTaylorRemainder d P alpha)
      (X_pow_dvd_hiddenTaylorRemainder d P alpha)
      (fun j => (hasseDerivative ((j : ℕ) + 1) P).comp
        (Polynomial.C alpha + Polynomial.X))

theorem differentialSpecialization_comp_eq_shifted_eval₂Hom
    {q : ℕ} (Q : DifferentialPolynomial q d)
    (P : Polynomial (ZMod q)) (alpha : ZMod q) :
    (differentialSpecialization Q P).comp
        (Polynomial.C alpha + Polynomial.X) =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun v : JetVariable d =>
          match v with
          | none => Polynomial.C alpha + Polynomial.X
          | some j =>
              (hasseDerivative (j : ℕ) P).comp
                (Polynomial.C alpha + Polynomial.X)) Q := by
  rw [differentialSpecialization]
  change Polynomial.compRingHom (Polynomial.C alpha + Polynomial.X)
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun v : JetVariable d =>
          match v with
          | none => Polynomial.X
          | some j => hasseDerivative (j : ℕ) P) Q) = _
  rw [MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr
  · ext r
    simp
  · funext v
    rcases v with (_ | j) <;> simp [Polynomial.coe_compRingHom_apply]
  · rfl

theorem pow_X_sub_C_dvd_of_X_pow_dvd_comp_C_add_X
    (p : Polynomial R) (alpha : R)
    (h : Polynomial.X ^ m ∣
      p.comp (Polynomial.C alpha + Polynomial.X)) :
    (Polynomial.X - Polynomial.C alpha) ^ m ∣ p := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.comp (Polynomial.X - Polynomial.C alpha), ?_⟩
  have hcomp := congrArg
    (fun s : Polynomial R =>
      s.comp (Polynomial.X - Polynomial.C alpha)) hr
  simpa [Polynomial.comp_assoc] using hcomp

theorem X_pow_dvd_differentialSpecialization_comp_of_contact
    {q : ℕ} (Q : DifferentialPolynomial q d)
    (P : Polynomial (ZMod q)) (alpha y : ZMod q)
    (hy : P.eval alpha = y)
    (hQ : SatisfiesLocalConstraints m alpha y Q) :
    Polynomial.X ^ m ∣
      (differentialSpecialization Q P).comp
        (Polynomial.C alpha + Polynomial.X) := by
  rw [differentialSpecialization_comp_eq_shifted_eval₂Hom]
  exact X_pow_dvd_shiftedDifferentialSpecialization_of_contact
    Q P alpha y hy hQ

theorem pow_X_sub_C_dvd_differentialSpecialization_of_contact
    {q : ℕ} (Q : DifferentialPolynomial q d)
    (P : Polynomial (ZMod q)) (alpha y : ZMod q)
    (hy : P.eval alpha = y)
    (hQ : SatisfiesLocalConstraints m alpha y Q) :
    (Polynomial.X - Polynomial.C alpha) ^ m ∣
      differentialSpecialization Q P := by
  exact pow_X_sub_C_dvd_of_X_pow_dvd_comp_C_add_X
    (differentialSpecialization Q P) alpha
      (X_pow_dvd_differentialSpecialization_comp_of_contact
        Q P alpha y hy hQ)

end RSListDecoding
end
end

section
noncomputable section

open scoped BigOperators

namespace RSListDecoding

open Polynomial

theorem jetExponent_le_totalJetDegree {d : ℕ}
    (u : JetVariable d →₀ ℕ) (j : Fin (d + 1)) :
    u (some j) ≤ totalJetDegree u := by
  exact Finsupp.le_degree j u.some

theorem weight_jetWeight_le_x_add_totalJetDegree {d D : ℕ}
    (u : JetVariable d →₀ ℕ) :
    Finsupp.weight (jetWeight (r := d) D) u ≤
      u none + D * totalJetDegree u := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
  simp only [jetWeight, nsmul_eq_mul, mul_one]
  rw [totalJetDegree, Finsupp.degree_eq_sum]
  simp only [Finset.mul_sum]
  apply Nat.add_le_add_left
  exact Finset.sum_le_sum fun j _ => by
    simpa [mul_comm] using
      Nat.mul_le_mul_left (u (some j)) (Nat.sub_le D j.val)

theorem degreeOf_jet_le_of_mem_interpolationSpace
    {q d m A K B W C : ℕ} {Q : DifferentialPolynomial q d}
    (hQ : Q ∈ interpolationSpace q d m A K B W C)
    (j : Fin (d + 1)) :
    Q.degreeOf (some j) ≤ B := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro u hu
  exact (jetExponent_le_totalJetDegree u j).trans
    ((mem_interpolationSpace_iff.mp hQ u hu).2.1)

theorem weightedTotalDegree_lt_of_mem_interpolationSpace
    {q d m A K B W C : ℕ} {Q : DifferentialPolynomial q d}
    (hbudget : 0 < m * A)
    (hQ : Q ∈ interpolationSpace q d m A K B W C) :
    Q.weightedTotalDegree (jetWeight (r := d) (K - 1)) < m * A := by
  rw [MvPolynomial.weightedTotalDegree, Finset.sup_lt_iff hbudget]
  intro u hu
  exact (weight_jetWeight_le_x_add_totalJetDegree u).trans_lt
    ((mem_interpolationSpace_iff.mp hQ u hu).2.2.1)

theorem natDegree_specializationVariable_le {q r D : ℕ}
    (P : Polynomial (ZMod q)) (hP : P.natDegree ≤ D)
    (v : JetVariable r) :
    (match v with
      | none => Polynomial.X
      | some j => hasseDerivative (j : ℕ) P).natDegree ≤
      jetWeight D v := by
  cases v with
  | none => exact Polynomial.natDegree_X_le
  | some j =>
      exact (Polynomial.natDegree_hasseDeriv_le P j.val).trans
        (Nat.sub_le_sub_right hP j.val)

theorem natDegree_differentialSpecialization_le_weightedTotalDegree
    {q r D : ℕ} (Q : DifferentialPolynomial q r)
    (P : Polynomial (ZMod q)) (hP : P.natDegree ≤ D) :
    (differentialSpecialization Q P).natDegree ≤
      Q.weightedTotalDegree (jetWeight (r := r) D) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q]
  simp only [differentialSpecialization, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le u.support
    (fun v => (match v with
      | none => Polynomial.X
      | some j => hasseDerivative (j : ℕ) P) ^ u v)).trans ?_
  calc
    ∑ v ∈ u.support,
        ((match v with
          | none => Polynomial.X
          | some j => hasseDerivative (j : ℕ) P) ^ u v).natDegree
        ≤ ∑ v ∈ u.support, u v * jetWeight D v := by
          apply Finset.sum_le_sum
          intro v hv
          exact Polynomial.natDegree_pow_le.trans
            (Nat.mul_le_mul_left (u v)
              (natDegree_specializationVariable_le P hP v))
    _ = Finsupp.weight (jetWeight (r := r) D) u := by
          rw [Finsupp.weight_apply]
          simp only [Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
    _ ≤ Q.weightedTotalDegree (jetWeight (r := r) D) :=
          MvPolynomial.le_weightedTotalDegree _ hu

theorem natDegree_differentialSpecialization_lt_of_mem_interpolationSpace
    {q d m A K B W C : ℕ} {Q : DifferentialPolynomial q d}
    (hbudget : 0 < m * A)
    (hQ : Q ∈ interpolationSpace q d m A K B W C)
    (P : Polynomial (ZMod q)) (hP : P.natDegree ≤ K - 1) :
    (differentialSpecialization Q P).natDegree < m * A :=
  (natDegree_differentialSpecialization_le_weightedTotalDegree Q P hP).trans_lt
    (weightedTotalDegree_lt_of_mem_interpolationSpace hbudget hQ)

theorem scoped_degreeOf_jet_le_of_mem_interpolationSpace
    {q n W C : ℕ} {ε θ : ℝ}
    {Q : DifferentialPolynomial q (derivativeOrder ε θ)}
    (hQ : Q ∈ interpolationSpace q (derivativeOrder ε θ)
      (multiplicity ε θ) (agreementThreshold ε n)
      (ambientDimension ε θ n) (interpolationDegreeBudget ε θ n) W C)
    (j : Fin (derivativeOrder ε θ + 1)) :
    Q.degreeOf (some j) ≤ interpolationDegreeBudget ε θ n :=
  degreeOf_jet_le_of_mem_interpolationSpace hQ j

theorem scoped_weightedTotalDegree_lt_of_mem_interpolationSpace
    {q n W C : ℕ} {ε θ : ℝ}
    (hε : 0 < ε) (hn : 0 < n)
    {Q : DifferentialPolynomial q (derivativeOrder ε θ)}
    (hQ : Q ∈ interpolationSpace q (derivativeOrder ε θ)
      (multiplicity ε θ) (agreementThreshold ε n)
      (ambientDimension ε θ n) (interpolationDegreeBudget ε θ n) W C) :
    Q.weightedTotalDegree
        (jetWeight (r := derivativeOrder ε θ) (ambientDimension ε θ n - 1)) <
      multiplicity ε θ * agreementThreshold ε n := by
  apply weightedTotalDegree_lt_of_mem_interpolationSpace _ hQ
  exact Nat.mul_pos (multiplicity_pos θ hε) (agreementThreshold_pos hε hn)

theorem scoped_natDegree_differentialSpecialization_lt_of_mem_interpolationSpace
    {q n W C : ℕ} {ε θ : ℝ}
    (hε : 0 < ε) (hn : 0 < n)
    {Q : DifferentialPolynomial q (derivativeOrder ε θ)}
    (hQ : Q ∈ interpolationSpace q (derivativeOrder ε θ)
      (multiplicity ε θ) (agreementThreshold ε n)
      (ambientDimension ε θ n) (interpolationDegreeBudget ε θ n) W C)
    (P : Polynomial (ZMod q))
    (hP : P.natDegree ≤ ambientDimension ε θ n - 1) :
    (differentialSpecialization Q P).natDegree <
      multiplicity ε θ * agreementThreshold ε n := by
  exact natDegree_differentialSpecialization_lt_of_mem_interpolationSpace
    (Nat.mul_pos (multiplicity_pos θ hε) (agreementThreshold_pos hε hn)) hQ P hP

end RSListDecoding
end
end

section
open scoped BigOperators

namespace RSListDecoding

open Polynomial

theorem eq_zero_of_natDegree_lt_card_mul_of_pow_X_sub_C_dvd
    {F : Type*} [Field F] {n m : ℕ} (alpha : Fin n → F)
    (halpha : Function.Injective alpha) (S : Finset (Fin n)) (p : F[X])
    (hdiv : ∀ i ∈ S, (X - C (alpha i)) ^ m ∣ p)
    (hdeg : p.natDegree < m * S.card) :
    p = 0 := by
  have hpairwise :
      (S : Set (Fin n)).Pairwise
        (fun i j ↦ IsCoprime ((X - C (alpha i)) ^ m)
          ((X - C (alpha j)) ^ m)) := by
    intro i _hi j _hj hij
    exact (pairwise_coprime_X_sub_C halpha hij).pow
  have hproductDivides :
      (∏ i ∈ S, (X - C (alpha i)) ^ m) ∣ p :=
    Finset.prod_dvd_of_coprime hpairwise hdiv
  apply eq_zero_of_dvd_of_natDegree_lt hproductDivides
  rw [natDegree_prod_of_monic]
  · simpa [natDegree_pow, Nat.mul_comm] using hdeg
  · intro i _hi
    exact (monic_X_sub_C (alpha i)).pow m

theorem eq_zero_of_natDegree_lt_agreement_mul_of_pow_X_sub_C_dvd
    {F : Type*} [Field F] {n m A : ℕ} (alpha : Fin n → F)
    (halpha : Function.Injective alpha) (S : Finset (Fin n)) (p : F[X])
    (hcard : A ≤ S.card)
    (hdiv : ∀ i ∈ S, (X - C (alpha i)) ^ m ∣ p)
    (hdeg : p.natDegree < m * A) :
    p = 0 := by
  apply eq_zero_of_natDegree_lt_card_mul_of_pow_X_sub_C_dvd
      alpha halpha S p hdiv
  exact hdeg.trans_le (Nat.mul_le_mul_left m hcard)

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

theorem messagePolynomial_degree_lt {q D : ℕ} (p : Message q (D + 1)) :
    (messagePolynomial p).degree < (D + 1 : ℕ) := by
  exact Polynomial.mem_degreeLT.mp
    ((Polynomial.degreeLTEquiv (ZMod q) (D + 1)).symm p).property

@[simp]
theorem messagePolynomial_coeff {q D : ℕ} (p : Message q (D + 1))
    (i : Fin (D + 1)) :
    (messagePolynomial p).coeff (i : ℕ) = p i := by
  change (Polynomial.degreeLTEquiv (ZMod q) (D + 1)
    ((Polynomial.degreeLTEquiv (ZMod q) (D + 1)).symm p)) i = p i
  simp

@[simp]
theorem messagePolynomial_eval {q D : ℕ} (p : Message q (D + 1))
    (x : ZMod q) :
    (messagePolynomial p).eval x = evaluateMessage p x := by
  let P := (Polynomial.degreeLTEquiv (ZMod q) (D + 1)).symm p
  have h := Polynomial.eval_eq_sum_degreeLTEquiv P.property x
  simpa [messagePolynomial, evaluateMessage, P] using h

def messageDegreeCapEquiv {q K : ℕ} (hK : 0 < K) :
    Message q K ≃ Message q (K - 1 + 1) :=
  Equiv.cast <| congrArg (Message q) <|
    (Nat.sub_add_cancel (Nat.succ_le_iff.mpr hK)).symm

def messagePolynomialAtDimension {q K : ℕ} (hK : 0 < K)
    (p : Message q K) : Polynomial (ZMod q) :=
  messagePolynomial (messageDegreeCapEquiv hK p)

@[simp]
theorem messagePolynomialAtDimension_eval {q K : ℕ} (hK : 0 < K)
    (p : Message q K) (x : ZMod q) :
    (messagePolynomialAtDimension hK p).eval x = evaluateMessage p x := by
  cases K with
  | zero => omega
  | succ K =>
      simp [messagePolynomialAtDimension, messageDegreeCapEquiv]

end RSListDecoding
end
end

section
open scoped BigOperators

namespace RSListDecoding

@[simp]
theorem extendMessage_apply_of_lt {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q k) (i : Fin K) (hi : (i : ℕ) < k) :
    extendMessage hkK p i = p ⟨i, hi⟩ := by
  simp [extendMessage, hi]

@[simp]
theorem extendMessage_apply_of_not_lt {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q k) (i : Fin K) (hi : ¬(i : ℕ) < k) :
    extendMessage hkK p i = 0 := by
  simp [extendMessage, hi]

@[simp]
theorem extendMessage_castLE {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q k) (i : Fin k) :
    extendMessage hkK p (Fin.castLE hkK i) = p i := by
  simp [extendMessage]

theorem extendMessage_injective {q k K : ℕ} (hkK : k ≤ K) :
    Function.Injective (extendMessage (q := q) hkK) := by
  intro p r hpr
  funext i
  have hi := congrFun hpr (Fin.castLE hkK i)
  simpa using hi

@[simp]
theorem restrictMessage_extendMessage {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q k) :
    restrictMessage hkK (extendMessage hkK p) = p := by
  funext i
  simp [restrictMessage]

def ComesFromSubcode {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q K) : Prop :=
  extendMessage hkK (restrictMessage hkK p) = p

theorem comesFromSubcode_extendMessage {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q k) : ComesFromSubcode hkK (extendMessage hkK p) := by
  simp [ComesFromSubcode]

theorem evaluateMessage_extendMessage {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q k) (x : ZMod q) :
    evaluateMessage (extendMessage hkK p) x = evaluateMessage p x := by
  unfold evaluateMessage
  calc
    (∑ i : Fin K, extendMessage hkK p i * x ^ (i : ℕ)) =
        (∑ i : {i : Fin K // (i : ℕ) < k},
            extendMessage hkK p i * x ^ (i.1 : ℕ)) +
          ∑ i : {i : Fin K // ¬ (i : ℕ) < k},
            extendMessage hkK p i * x ^ (i.1 : ℕ) := by
              exact (Fintype.sum_subtype_add_sum_subtype
                (fun i : Fin K => (i : ℕ) < k)
                (fun i => extendMessage hkK p i * x ^ (i : ℕ))).symm
    _ = ∑ i : {i : Fin K // (i : ℕ) < k},
          extendMessage hkK p i * x ^ (i.1 : ℕ) := by
            have hzero : (∑ i : {i : Fin K // ¬ (i : ℕ) < k},
                extendMessage hkK p i * x ^ (i.1 : ℕ)) = 0 := by
              apply Fintype.sum_eq_zero
              intro i
              simp [extendMessage, i.property]
            rw [hzero, add_zero]
    _ = ∑ i : Fin k, p i * x ^ (i : ℕ) := by
      symm
      apply Fintype.sum_equiv (Fin.castLEquiv hkK)
      intro i
      simp [extendMessage]

theorem agreementCount_extendMessage {n q k K : ℕ} (hkK : k ≤ K)
    (α : Fin n → ZMod q) (y : Fin n → ZMod q) (p : Message q k) :
    agreementCount α y (extendMessage hkK p) = agreementCount α y p := by
  simp only [agreementCount, evaluateMessage_extendMessage]

@[simp]
theorem mem_decodingList {n q k : ℕ} (hq : q ≠ 0)
    (α : Fin n → ZMod q) (y : Fin n → ZMod q) (A : ℕ)
    (p : Message q k) :
    p ∈ decodingList hq α y A ↔ A ≤ agreementCount α y p := by
  letI : NeZero q := ⟨hq⟩
  simp [decodingList]

theorem extendMessage_mem_decodingList_iff {n q k K : ℕ} (hq : q ≠ 0)
    (hkK : k ≤ K) (α : Fin n → ZMod q) (y : Fin n → ZMod q) (A : ℕ)
    (p : Message q k) :
    extendMessage hkK p ∈ decodingList hq α y A ↔
      p ∈ decodingList hq α y A := by
  rw [mem_decodingList, mem_decodingList, agreementCount_extendMessage]

theorem decodingList_card_le_of_le_dimension {n q k K : ℕ} (hq : q ≠ 0)
    (hkK : k ≤ K) (α : Fin n → ZMod q) (y : Fin n → ZMod q) (A : ℕ) :
    (decodingList (k := k) hq α y A).card ≤
      (decodingList (k := K) hq α y A).card := by
  let e : Message q k ↪ Message q K :=
    ⟨extendMessage hkK, extendMessage_injective hkK⟩
  have hsubset : (decodingList (k := k) hq α y A).map e ⊆
      decodingList (k := K) hq α y A := by
    intro P hP
    rw [Finset.mem_map] at hP
    obtain ⟨p, hp, rfl⟩ := hP
    exact (extendMessage_mem_decodingList_iff hq hkK α y A p).2 hp
  calc
    (decodingList (k := k) hq α y A).card =
        ((decodingList (k := k) hq α y A).map e).card :=
      (Finset.card_map e).symm
    _ ≤ (decodingList (k := K) hq α y A).card :=
      Finset.card_le_card hsubset

theorem isListDecodableAtAgreement_of_le_dimension {n q k K A L : ℕ}
    (hq : q ≠ 0) (hkK : k ≤ K) (α : Fin n → ZMod q)
    (hK : IsListDecodableAtAgreement (k := K) hq α A L) :
    IsListDecodableAtAgreement (k := k) hq α A L := by
  intro y
  exact (decodingList_card_le_of_le_dimension hq hkK α y A).trans (hK y)

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

open Polynomial

theorem messagePolynomial_natDegree_le {q D : ℕ}
    (p : Message q (D + 1)) :
    (messagePolynomial p).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hDN
  have hdegree := messagePolynomial_degree_lt p
  rw [Polynomial.degree_lt_iff_coeff_zero] at hdegree
  exact hdegree N (by omega)

theorem messagePolynomialAtDimension_natDegree_le {q K : ℕ}
    (hK : 0 < K) (p : Message q K) :
    (messagePolynomialAtDimension hK p).natDegree ≤ K - 1 := by
  exact messagePolynomial_natDegree_le (messageDegreeCapEquiv hK p)

theorem decodingList_candidate_solves_of_constraints
    {n q d m A K B W C : ℕ}
    (hq : Nat.Prime q) (hK : 0 < K) (hmA : 0 < m * A)
    (alpha : Fin n → ZMod q) (halpha : Function.Injective alpha)
    (y : Fin n → ZMod q) {Q : DifferentialPolynomial q d}
    (hQspace : Q ∈ interpolationSpace q d m A K B W C)
    (hconstraints : ∀ i : Fin n,
      SatisfiesLocalConstraints m (alpha i) (y i) Q)
    (p : Message q K)
    (hp : p ∈ decodingList hq.ne_zero alpha y A) :
    differentialSpecialization Q
        (messagePolynomialAtDimension hK p) = 0 := by
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  let S : Finset (Fin n) :=
    Finset.univ.filter fun i => evaluateMessage p (alpha i) = y i
  apply eq_zero_of_natDegree_lt_agreement_mul_of_pow_X_sub_C_dvd
    alpha halpha S
  · have hp' := (mem_decodingList hq.ne_zero alpha y A p).mp hp
    simpa [agreementCount, S] using hp'
  · intro i hi
    have hagree : evaluateMessage p (alpha i) = y i :=
      (Finset.mem_filter.mp hi).2
    apply pow_X_sub_C_dvd_differentialSpecialization_of_contact
      Q (messagePolynomialAtDimension hK p) (alpha i) (y i)
    · simpa using hagree
    · exact hconstraints i
  · exact natDegree_differentialSpecialization_lt_of_mem_interpolationSpace
      hmA hQspace (messagePolynomialAtDimension hK p)
        (messagePolynomialAtDimension_natDegree_le hK p)

theorem ambient_explainer_of_nonzero_interpolant
    {n q d m A K B W C : ℕ}
    (hq : Nat.Prime q) (hK : 0 < K) (hmA : 0 < m * A)
    (alpha : Fin n → ZMod q) (halpha : Function.Injective alpha)
    (y : Fin n → ZMod q) {Q : DifferentialPolynomial q d}
    (hQne : Q ≠ 0)
    (hQspace : Q ∈ interpolationSpace q d m A K B W C)
    (hconstraints : ∀ i : Fin n,
      SatisfiesLocalConstraints m (alpha i) (y i) Q) :
    Q ≠ 0 ∧
      (∀ j : Fin (d + 1), Q.degreeOf (some j) ≤ B) ∧
      Q.weightedTotalDegree (jetWeight (r := d) (K - 1)) < m * A ∧
      ∀ p ∈ decodingList (k := K) hq.ne_zero alpha y A,
        differentialSpecialization Q
          (messagePolynomialAtDimension hK p) = 0 := by
  refine ⟨hQne, fun j => degreeOf_jet_le_of_mem_interpolationSpace hQspace j,
    weightedTotalDegree_lt_of_mem_interpolationSpace hmA hQspace, ?_⟩
  intro p hp
  exact decodingList_candidate_solves_of_constraints
    hq hK hmA alpha halpha y hQspace hconstraints p hp

theorem exists_ambient_explainer_of_nonzero_interpolant
    {n q d m A K B W C : ℕ}
    (hq : Nat.Prime q) (hK : 0 < K) (hmA : 0 < m * A)
    (alpha : Fin n → ZMod q) (halpha : Function.Injective alpha)
    (y : Fin n → ZMod q)
    (hexists : ∃ Q : DifferentialPolynomial q d,
      Q ≠ 0 ∧ Q ∈ interpolationSpace q d m A K B W C ∧
        ∀ i : Fin n, SatisfiesLocalConstraints m (alpha i) (y i) Q) :
    ∃ Q : DifferentialPolynomial q d,
      Q ≠ 0 ∧
      (∀ j : Fin (d + 1), Q.degreeOf (some j) ≤ B) ∧
      Q.weightedTotalDegree (jetWeight (r := d) (K - 1)) < m * A ∧
      ∀ p ∈ decodingList (k := K) hq.ne_zero alpha y A,
        differentialSpecialization Q
          (messagePolynomialAtDimension hK p) = 0 := by
  obtain ⟨Q, hQne, hQspace, hconstraints⟩ := hexists
  exact ⟨Q, ambient_explainer_of_nonzero_interpolant
    hq hK hmA alpha halpha y hQne hQspace hconstraints⟩

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

theorem interpolationBoxWidth_le_multiplicity {ε θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    interpolationBoxWidth ε θ ≤ multiplicity ε θ := by
  have hH := interpolationBoxWidth_cast_le (ε := ε) hθ.le
  have hm : 0 ≤ (multiplicity ε θ : ℝ) := by positivity
  have hθsixteen : θ / 16 ≤ 1 := by linarith
  have hreal :
      (interpolationBoxWidth ε θ : ℝ) ≤
        (multiplicity ε θ : ℝ) := by
    calc
      (interpolationBoxWidth ε θ : ℝ) ≤
          θ * (multiplicity ε θ : ℝ) / 16 := hH
      _ = (θ / 16) * (multiplicity ε θ : ℝ) := by ring
      _ ≤ 1 * (multiplicity ε θ : ℝ) :=
        mul_le_mul_of_nonneg_right hθsixteen hm
      _ = (multiplicity ε θ : ℝ) := one_mul _
  exact_mod_cast hreal

theorem higherJetDegreeBudget_add_two_boxWidth_le_interpolationDegreeBudget
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) (hn : 0 < n)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    higherJetDegreeBudget ε θ + 2 * interpolationBoxWidth ε θ ≤
      interpolationDegreeBudget ε θ n := by
  apply le_interpolationDegreeBudget_of_mul_denominator_lt hε hdK
  calc
    (higherJetDegreeBudget ε θ + 2 * interpolationBoxWidth ε θ) *
          (ambientDimension ε θ n - 1) =
        (ambientDimension ε θ n - 1) *
          (higherJetDegreeBudget ε θ + 2 * interpolationBoxWidth ε θ) := by
            ac_rfl
    _ ≤ (ambientDimension ε θ n - 1) *
          (higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ) := by
            gcongr
            omega
    _ < multiplicity ε θ * agreementThreshold ε n :=
      boxFamily_weightedBudget_lt hε hθ hθ₁ hn

theorem boxFamily_weightedBudget_le
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) (hn : 0 < n) :
    (ambientDimension ε θ n - 1) *
        (higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ) ≤
      multiplicity ε θ * agreementThreshold ε n :=
  (boxFamily_weightedBudget_lt hε hθ hθ₁ hn).le

theorem roundedGlobalDimensionSlacks
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) (hn : 0 < n)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    interpolationBoxWidth ε θ ≤ multiplicity ε θ ∧
      higherJetDegreeBudget ε θ + 2 * interpolationBoxWidth ε θ ≤
        interpolationDegreeBudget ε θ n ∧
      (ambientDimension ε θ n - 1) *
          (higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ) ≤
        multiplicity ε θ * agreementThreshold ε n := by
  exact ⟨interpolationBoxWidth_le_multiplicity hθ hθ₁,
    higherJetDegreeBudget_add_two_boxWidth_le_interpolationDegreeBudget
      hε hθ hθ₁ hn hdK,
    boxFamily_weightedBudget_le hε hθ hθ₁ hn⟩

theorem finrank_scopedInterpolationSpace_lowerBound
    {q : ℕ} {ε θ : ℝ} {n : ℕ} [Fact (1 < q)]
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) (hn : 0 < n)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    (goodHigherExponents
          (derivativeOrder ε θ)
          (interpolationWeightBudget ε θ)
          (higherJetDegreeBudget ε θ)).card *
        (ambientDimension ε θ n - 1) *
        interpolationBoxWidth ε θ ^ 3 ≤
      Module.finrank (ZMod q)
        (interpolationSpace q
          (derivativeOrder ε θ)
          (multiplicity ε θ)
          (agreementThreshold ε n)
          (ambientDimension ε θ n)
          (interpolationDegreeBudget ε θ n)
          (interpolationWeightBudget ε θ)
          (higherJetDegreeBudget ε θ)) := by
  obtain ⟨hH, hdegree, hweighted⟩ :=
    roundedGlobalDimensionSlacks hε hθ hθ₁ hn hdK
  exact finrank_interpolationSpace_lowerBound
    (Nat.succ_le_iff.mpr (derivativeOrder_pos θ hε))
    hH hdegree hweighted

theorem half_interpolationBoxWidthTarget_le_cast
    {ε θ : ℝ}
    (hlarge : 2 ≤ θ * (multiplicity ε θ : ℝ) / 16) :
    θ * (multiplicity ε θ : ℝ) / 32 ≤
      (interpolationBoxWidth ε θ : ℝ) := by
  have hfloor := Nat.div_two_lt_floor
    (a := θ * (multiplicity ε θ : ℝ) / 16) (by linarith)
  rw [interpolationBoxWidth]
  calc
    θ * (multiplicity ε θ : ℝ) / 32 =
        (θ * (multiplicity ε θ : ℝ) / 16) / 2 := by ring
    _ ≤ (⌊θ * (multiplicity ε θ : ℝ) / 16⌋₊ : ℝ) := hfloor.le

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

theorem exists_freeOrderThreshold
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
      2 ≤ d ∧
      2 ≤ θ * (multiplicityAt d : ℝ) / 16 ∧
      scaledExponentCount d
          (interpolationWeightBudgetAt θ d + multiplicityAt d) ≤
        scaledShellFactor θ d *
          goodScaledExponentCount d
            (interpolationWeightBudgetAt θ d)
            (higherJetDegreeBudgetAt θ d) ∧
      (scaledShellFactor θ d : ℝ) ≤
        2 * (d : ℝ) ^ scaledShellExponent θ ∧
      1 < (θ ^ 3 / 262144) * ((1 - θ) * ε / 2) *
        (d : ℝ) ^ rankSavingExponent θ := by
  obtain ⟨dShell, hShell⟩ := exists_scaledShellThreshold hθ hθ₁
  obtain ⟨dBox, hBox⟩ := exists_derivativeOrderThreshold_for_boxWidth hθ
  obtain ⟨dRank, hRank⟩ := exists_freeOrderRankThreshold hε hθ hθ₁
  let d₀ := max 2 (max dShell (max dBox dRank))
  refine ⟨d₀, ?_⟩
  intro d hd₀
  have hd2 : 2 ≤ d := (Nat.le_max_left 2 _).trans hd₀
  have hrest : max dShell (max dBox dRank) ≤ d :=
    (Nat.le_max_right 2 _).trans hd₀
  have hdShell : dShell ≤ d := (Nat.le_max_left _ _).trans hrest
  have hinner : max dBox dRank ≤ d := (Nat.le_max_right _ _).trans hrest
  have hdBox : dBox ≤ d := (Nat.le_max_left _ _).trans hinner
  have hdRank : dRank ≤ d := (Nat.le_max_right _ _).trans hinner
  obtain ⟨hbad, hratio⟩ := hShell d hdShell
  have hshellRaw := scaledShell_cardinality_bound hbad hratio
  have hshell :
      scaledExponentCount d
          (interpolationWeightBudgetAt θ d + multiplicityAt d) ≤
        scaledShellFactor θ d *
          goodScaledExponentCount d
            (interpolationWeightBudgetAt θ d)
            (higherJetDegreeBudgetAt θ d) := by
    simpa [multiplicityAt] using hshellRaw
  have hfactor := scaledShellFactor_cast_le_two_rpow hθ hθ₁
    (show 1 ≤ d by omega)
  have hboxRaw := hBox d hdBox
  have hbox : 2 ≤ θ * (multiplicityAt d : ℝ) / 16 := by
    simpa [multiplicityAt] using hboxRaw
  exact ⟨hd2, hbox, hshell, hfactor, hRank d hdRank⟩

theorem freeOrder_interpolation_dimension_lt
    {ε θ : ℝ} {d n q : ℕ} [Fact (Nat.Prime q)]
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hd2 : 2 ≤ d) (hn : 0 < n)
    (hdK : d < ambientDimension ε θ n)
    (hbox : 2 ≤ θ * (multiplicityAt d : ℝ) / 16)
    (hshell :
      scaledExponentCount d
          (interpolationWeightBudgetAt θ d + multiplicityAt d) ≤
        scaledShellFactor θ d *
          goodScaledExponentCount d
            (interpolationWeightBudgetAt θ d)
            (higherJetDegreeBudgetAt θ d))
    (hfactor :
      (scaledShellFactor θ d : ℝ) ≤
        2 * (d : ℝ) ^ scaledShellExponent θ)
    (hlarge :
      1 < (θ ^ 3 / 262144) * ((1 - θ) * ε / 2) *
        (d : ℝ) ^ rankSavingExponent θ) :
    n * Module.finrank (ZMod q)
        (contactEnvelopeSpace (R := ZMod q) (d := d)
          (multiplicityAt d) (interpolationWeightBudgetAt θ d)) <
      Module.finrank (ZMod q)
        (interpolationSpace q d (multiplicityAt d)
          (agreementThreshold ε n) (ambientDimension ε θ n)
          (interpolationDegreeBudgetAt d ε θ n)
          (interpolationWeightBudgetAt θ d)
          (higherJetDegreeBudgetAt θ d)) := by
  have hd : 0 < d := by omega
  have hwidth :
      θ * (multiplicityAt d : ℝ) / 32 ≤
        (interpolationBoxWidthAt θ d : ℝ) :=
    half_interpolationBoxWidthAtTarget_le_cast hbox
  have hfactor' :
      (scaledShellFactor θ d : ℝ) ≤
        2 * (d : ℝ) ^ shellExponent θ := by
    simpa [scaledShellExponent, shellExponent] using hfactor
  have hcompare := freeOrder_rank_comparison hθ hd2 hdK hlarge
  have harithmetic :
      n * (4 * d ^ 8 * scaledShellFactor θ d) <
        (ambientDimension ε θ n - 1) *
          interpolationBoxWidthAt θ d ^ 3 :=
    contactEnvelope_scalar_lt_globalRectangle
      hθ hd hn (by simpa [multiplicityAt] using hwidth) hfactor' hcompare
  obtain ⟨hH, hdegree, hweighted⟩ :=
    freeGlobalDimensionSlacks hε hθ hθ₁ hd hn hdK
  change
    n * Module.finrank (ZMod q)
        (contactEnvelopeSpace (R := ZMod q) (d := d)
          (d ^ 3) (interpolationWeightBudgetAt θ d)) <
      Module.finrank (ZMod q)
        (interpolationSpace q d (d ^ 3)
          (agreementThreshold ε n) (ambientDimension ε θ n)
          (interpolationDegreeBudgetAt d ε θ n)
          (interpolationWeightBudgetAt θ d)
          (higherJetDegreeBudgetAt θ d))
  exact total_contactEnvelope_finrank_lt_interpolationSpace
    (q := q) (A := agreementThreshold ε n)
    (K := ambientDimension ε θ n)
    (B := interpolationDegreeBudgetAt d ε θ n)
    (W := interpolationWeightBudgetAt θ d)
    (C := higherJetDegreeBudgetAt θ d)
    (H := interpolationBoxWidthAt θ d)
    (R := scaledShellFactor θ d)
    hd (by simpa [multiplicityAt] using hH) hdegree hweighted
      (by simpa [multiplicityAt] using hshell) harithmetic

theorem interp_capstone {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) :
  ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ n : ℕ, 0 < n → d < ambientDimension ε θ n →
    ∀ q : ℕ, Nat.Prime q → ∀ alpha y : Fin n → ZMod q,
      ∃ Q : DifferentialPolynomial q d, Q ≠ 0 ∧
        Q ∈ interpolationSpace q d (d ^ 3) (agreementThreshold ε n) (ambientDimension ε θ n)
          (interpolationDegreeBudgetAt d ε θ n) (interpolationWeightBudgetAt θ d) (higherJetDegreeBudgetAt θ d) ∧
        ∀ i : Fin n, SatisfiesLocalConstraints (d ^ 3) (alpha i) (y i) Q := by
  obtain ⟨d₀, hd₀⟩ := exists_freeOrderThreshold hε hθ hθ₁
  refine ⟨max 2 d₀, le_max_left _ _, ?_⟩
  intro d hd n hn hdK q hq alpha y
  letI : Fact (Nat.Prime q) := ⟨hq⟩
  obtain ⟨hd2, hbox, hshell, hfactor, hlarge⟩ := hd₀ d ((le_max_right _ _).trans hd)
  have hd : 0 < d := by omega
  have hdim := freeOrder_interpolation_dimension_lt
    (q := q) hε hθ hθ₁ hd2 hn hdK hbox hshell hfactor hlarge
  exact exists_nonzero_interpolant_satisfying_constraints hd hdim alpha y

end RSListDecoding
end
end


