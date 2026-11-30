-- Prove2me | solution 1 for RSListDecodingCapacity.AllRates.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:26:07.704419+00:00
-- url     : https://prove2.me/submissions/b4652901-e76d-4296-a330-407244b3e219

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Order.Interval.Finset.Nat
import Mathlib
import Definitions.hex_ba.hex_53.Def_RSListDecodingCapacity_AllRates_LocalConstraints

section
noncomputable section
namespace RSListDecoding
abbrev hasseDerivative {R : Type*} [Semiring R] (ell : ℕ)
    (P : Polynomial R) : Polynomial R :=
  Polynomial.hasseDeriv ell P
def hasseDerivativeAt {R : Type*} [Semiring R] (ell : ℕ)
    (P : Polynomial R) (x : R) : R :=
  (hasseDerivative ell P).eval x
end RSListDecoding
end
end

section
open scoped BigOperators
namespace RSListDecoding
abbrev Message (q k : ℕ) := Fin k → ZMod q
def extendMessage {q k K : ℕ} (_hkK : k ≤ K) (p : Message q k) : Message q K :=
  fun i => if hi : (i : ℕ) < k then p ⟨i, hi⟩ else 0
def restrictMessage {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q K) : Message q k :=
  fun i => p (Fin.castLE hkK i)
def evaluateMessage {q k : ℕ} (p : Message q k) (x : ZMod q) : ZMod q :=
  ∑ i : Fin k, p i * x ^ (i : ℕ)
def agreementCount {n k q : ℕ} (α : Fin n → ZMod q) (y : Fin n → ZMod q)
    (p : Message q k) : ℕ :=
  (Finset.univ.filter fun i => evaluateMessage p (α i) = y i).card
def decodingList {n k q : ℕ} (hq : q ≠ 0)
    (α : Fin n → ZMod q) (y : Fin n → ZMod q)
    (A : ℕ) : Finset (Message q k) := by
  letI : NeZero q := ⟨hq⟩
  exact Finset.univ.filter fun p => A ≤ agreementCount α y p
def IsListDecodableAtAgreement {n k q : ℕ} (hq : q ≠ 0)
    (α : Fin n → ZMod q) (A L : ℕ) : Prop :=
  ∀ y : Fin n → ZMod q,
    (decodingList (k := k) hq α y A).card ≤ L
end RSListDecoding
end

section
noncomputable section
namespace RSListDecoding
abbrev JetVariable (r : ℕ) := Option (Fin (r + 1))
abbrev DifferentialPolynomial (q r : ℕ) :=
  MvPolynomial (JetVariable r) (ZMod q)
def jetWeight {r : ℕ} (D : ℕ) : JetVariable r → ℕ
  | none => 1
  | some j => D - (j : ℕ)
def messagePolynomial {q D : ℕ} (p : Message q (D + 1)) : Polynomial (ZMod q) :=
  ↑((Polynomial.degreeLTEquiv (ZMod q) (D + 1)).symm p)
def differentialSpecialization {q r : ℕ} (Q : DifferentialPolynomial q r)
    (P : Polynomial (ZMod q)) : Polynomial (ZMod q) :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun v => match v with
      | none => Polynomial.X
      | some j => hasseDerivative (j : ℕ) P) Q
def differentialSolutions {q r : ℕ} (hq : q ≠ 0) (D : ℕ)
    (Q : DifferentialPolynomial q r) : Finset (Message q (D + 1)) := by
  letI : NeZero q := ⟨hq⟩
  exact Finset.univ.filter fun p =>
    differentialSpecialization Q (messagePolynomial p) = 0
end RSListDecoding
end
end

section
noncomputable section
open scoped BigOperators
namespace RSListDecoding
open MvPolynomial
abbrev LocalVariable (d : ℕ) := Option (Option (Fin d))
abbrev LocalPolynomial (R : Type*) [CommSemiring R] (d : ℕ) :=
  MvPolynomial (LocalVariable d) R
def localT (d : ℕ) : LocalVariable d := none
def localU (d : ℕ) : LocalVariable d := some none
def localE (d : ℕ) : LocalVariable d := some none
def localY {d : ℕ} (j : Fin d) : LocalVariable d := some (some j)
variable {R : Type*} [CommRing R]
variable {d : ℕ}
def translateToU (alpha y : R) :
    MvPolynomial (JetVariable d) R →ₐ[R] LocalPolynomial R d :=
  MvPolynomial.bind₁ fun v =>
    match v with
    | none => C alpha + X (localT d)
    | some j =>
        Fin.cases
          (C y + X (localT d) * X (localU d))
          (fun i => X (localY i)) j
def localJetTerm (j : Fin d) : LocalPolynomial R d :=
  C ((-1 : R) ^ ((j : ℕ) + 2)) *
    X (localT d) ^ (j : ℕ) * X (localY j)
def localJetSum : LocalPolynomial R d :=
  ∑ j : Fin d, localJetTerm (R := R) j
def rewriteUToE : LocalPolynomial R d →ₐ[R] LocalPolynomial R d :=
  MvPolynomial.bind₁ fun v =>
    match v with
    | none => X (localT d)
    | some none => X (localE d) + localJetSum (R := R) (d := d)
    | some (some j) => X (localY j)
def contactTranslate (alpha y : R) :
    MvPolynomial (JetVariable d) R →ₐ[R] LocalPolynomial R d :=
  (rewriteUToE (R := R) (d := d)).comp (translateToU alpha y)
def contactWeight (d : ℕ) : LocalVariable d → ℕ
  | none => 1
  | some none => d
  | some (some _) => 0
def contactOrder (d : ℕ) (e : LocalVariable d →₀ ℕ) : ℕ :=
  e.sum fun v exponent => contactWeight d v * exponent
def LowContactIndex (d m : ℕ) :=
  {e : LocalVariable d →₀ ℕ // contactOrder d e < m}
def lowContactCoefficients (m : ℕ) :
    LocalPolynomial R d →ₗ[R] (LowContactIndex d m → R) :=
  LinearMap.pi fun (e : LowContactIndex d m) => MvPolynomial.lcoeff R e.1
def SatisfiesLocalConstraints (m : ℕ) (alpha y : R)
    (Q : MvPolynomial (JetVariable d) R) : Prop :=
  lowContactCoefficients (R := R) (d := d) m (contactTranslate alpha y Q) = 0
def localFirstJetExponent (e : LocalVariable d →₀ ℕ) : ℕ :=
  e.sum fun v exponent =>
    match v with
    | some (some j) => if (j : ℕ) = 0 then exponent else 0
    | _ => 0
def localAnisotropicWeight (e : LocalVariable d →₀ ℕ) : ℕ :=
  e.sum fun v exponent =>
    match v with
    | some (some j) => (j : ℕ) * exponent
    | _ => 0
def VExponent (m W : ℕ) (e : LocalVariable d →₀ ℕ) : Prop :=
  e (localT d) < m ∧
    e (localU d) ≤ e (localT d) ∧
    localFirstJetExponent e ≤ m ∧
    localAnisotropicWeight e ≤ W + e (localT d)
def ContactEnvelopeExponent (m W : ℕ) (e : LocalVariable d →₀ ℕ) : Prop :=
  contactOrder d e < m ∧
    localFirstJetExponent e ≤ 2 * m - 1 ∧
    localAnisotropicWeight e ≤ W + m - 1
def localExponentSpan (predicate : (LocalVariable d →₀ ℕ) → Prop) :
    Submodule R (LocalPolynomial R d) :=
  MvPolynomial.restrictSupport R {e | predicate e}
def localVSpace (m W : ℕ) : Submodule R (LocalPolynomial R d) :=
  localExponentSpan (R := R) (VExponent (d := d) m W)
def contactEnvelopeSpace (m W : ℕ) : Submodule R (LocalPolynomial R d) :=
  localExponentSpan (R := R) (ContactEnvelopeExponent (d := d) m W)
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

open Polynomial
namespace RSListDecodingCapacity.AllRates
def ms31_e {d : ℕ} : LVar d → Option (Option (Fin d))
  | LVar.T => none
  | LVar.E => some none
  | LVar.Y j => some (some j)
def ms31_f {d : ℕ} : Option (Option (Fin d)) → LVar d
  | none => LVar.T
  | some none => LVar.E
  | some (some j) => LVar.Y j
def ms31_eq (d : ℕ) : LVar d ≃ Option (Option (Fin d)) where
  toFun := ms31_e
  invFun := ms31_f
  left_inv := by intro v; cases v <;> rfl
  right_inv := by intro v; rcases v with _ | _ | j <;> rfl
theorem ms31_rename {q : ℕ} (d : ℕ) (α y : ZMod q) :
    (MvPolynomial.rename (ms31_e (d := d))).comp (localSubst (F := ZMod q) d α y) =
      RSListDecoding.contactTranslate (d := d) α y := by
  apply MvPolynomial.algHom_ext
  intro v
  rcases v with _ | j
  · simp [localSubst, RSListDecoding.contactTranslate, RSListDecoding.translateToU,
      RSListDecoding.rewriteUToE, RSListDecoding.localT, ms31_e]
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [localSubst, RSListDecoding.contactTranslate, RSListDecoding.translateToU,
        RSListDecoding.rewriteUToE, RSListDecoding.localT, RSListDecoding.localU,
        RSListDecoding.localE, RSListDecoding.localY, RSListDecoding.localJetSum,
        RSListDecoding.localJetTerm, ms31_e, map_sum]
      rw [mul_add, Finset.mul_sum, ← add_assoc, add_right_comm]
      apply congrArg (HAdd.hAdd _)
      apply Finset.sum_congr rfl
      intro x _
      ring
    · simp [localSubst, RSListDecoding.contactTranslate, RSListDecoding.translateToU,
        RSListDecoding.rewriteUToE, RSListDecoding.localY, ms31_e]
theorem ms31_contactOrder {d : ℕ} (s : Option (Option (Fin d)) →₀ ℕ) :
    RSListDecoding.contactOrder d s = s none + d * s (some none) := by
  unfold RSListDecoding.contactOrder
  rw [Finsupp.sum_fintype _ _ (by intro v; simp)]
  simp [Fintype.sum_option, RSListDecoding.contactWeight]
theorem ms31_local {q : ℕ} (d m : ℕ) (α y : ZMod q) (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    (hQ : SatisfiesLocal d m α y Q) : RSListDecoding.SatisfiesLocalConstraints m α y Q := by
  unfold RSListDecoding.SatisfiesLocalConstraints
  funext s'
  obtain ⟨s', hs'⟩ := s'
  show MvPolynomial.coeff s' (RSListDecoding.contactTranslate α y Q) = 0
  rw [← ms31_rename, AlgHom.comp_apply]
  set s : LVar d →₀ ℕ := Finsupp.equivMapDomain (ms31_eq d).symm s' with hs
  have hss : s.mapDomain (ms31_eq d) = s' := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain, hs]
    ext v
    simp [Finsupp.equivMapDomain_apply]
  have hinj : Function.Injective (ms31_e (d := d)) := (ms31_eq d).injective
  rw [← hss]
  erw [MvPolynomial.coeff_rename_mapDomain _ hinj]
  rw [ms31_contactOrder] at hs'
  have hT : s LVar.T = s' none := by simp [hs, ms31_eq, ms31_e]
  have hE : s LVar.E = s' (some none) := by simp [hs, ms31_eq, ms31_e]
  apply hQ s
  · rw [hE]; omega
  · rw [hT, hE]; omega
end RSListDecodingCapacity.AllRates
open RSListDecodingCapacity.AllRates
theorem solution (q : ℕ) (hq : q.Prime) (d m : ℕ) (α y : ZMod q) (P : (ZMod q)[X])
    (Q : MvPolynomial (Option (Fin (d + 1))) (ZMod q))
    (hP : P.eval α = y) (hQ : SatisfiesLocal d m α y Q) :
    (X : (ZMod q)[X]) ^ m ∣
      MvPolynomial.aeval (fun v : Option (Fin (d + 1)) =>
        Option.elim v (C α + X) fun j => (hasseDeriv (j : ℕ) P).comp (C α + X)) Q := by
  have h := RSListDecoding.X_pow_dvd_shiftedDifferentialSpecialization_of_contact
    Q P α y hP (ms31_local d m α y Q hQ)
  convert h using 1
  rw [MvPolynomial.aeval_def, Polynomial.algebraMap_eq]
  show MvPolynomial.eval₂Hom C _ Q = _
  congr 2
  funext v
  rcases v with _ | j <;> rfl
