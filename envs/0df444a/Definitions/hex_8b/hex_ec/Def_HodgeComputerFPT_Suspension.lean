-- Prove2me | Definitions.hex_8b.hex_ec.Def_HodgeComputerFPT_Suspension
-- name    : HodgeComputerFPT_Suspension
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:55:13.988735+00:00
-- url     : https://prove2.me/theorems/8becb182-9687-538d-b533-b184c07a174b
-- title:
--   §2.8 Suspension Lift for `four-plus-two-residual`
-- statement:
--   Lifts any homogeneous four-variable core certificate
--   `3 * H_fpt * (G * div M - dG(M)) - 5 * G * dH_fpt(M) = 3 * H_fpt * G^2 * A_fpt`
--   (with `G ≠ 0` homogeneous of degree `k` and each `M r` homogeneous of degree `k + 7`)
--   to `HodgeComputer.HasCertificate (n := HodgeComputer.FourPlusTwoResidual.n) HodgeComputer.FourPlusTwoResidual.F HodgeComputer.FourPlusTwoResidual.A HodgeComputer.FourPlusTwoResidual.d HodgeComputer.FourPlusTwoResidual.q`
--   via the §2.8 suspension `(D, N, Q)` and pure-monicity coprimality (`IsRelPrime F D`),
--   without assuming `gcd(G, H_fpt) = 1`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptSuspension.lean

import Definitions.hex_c3.hex_41.Def_HodgeComputerFourPlusTwoResidual
import Definitions.hex_68.hex_80.Def_HodgeComputerFormal_Algebra
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic

/-!
# §2.8 Suspension Lift for `four-plus-two-residual`

Lifts any homogeneous four-variable core certificate
`3 * H_fpt * (G * div M - dG(M)) - 5 * G * dH_fpt(M) = 3 * H_fpt * G^2 * A_fpt`
(with `G ≠ 0` homogeneous of degree `k` and each `M r` homogeneous of degree `k + 7`)
to `HodgeComputer.HasCertificate (n := HodgeComputer.FourPlusTwoResidual.n) HodgeComputer.FourPlusTwoResidual.F HodgeComputer.FourPlusTwoResidual.A HodgeComputer.FourPlusTwoResidual.d HodgeComputer.FourPlusTwoResidual.q`
via the §2.8 suspension `(D, N, Q)` and pure-monicity coprimality (`IsRelPrime F D`),
without assuming `gcd(G, H_fpt) = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace FptSuspension

private theorem relPrime_of_retract {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (g : S →+* R) (hg : g.comp f = RingHom.id R) {a b : R}
    (h : IsRelPrime (f a) (f b)) : IsRelPrime a b := by
  intro p hp hq
  have hu := (h (map_dvd f hp) (map_dvd f hq)).map g
  simpa only [← RingHom.comp_apply, hg, RingHom.id_apply] using hu

open MvPolynomial
open scoped BigOperators

abbrev CorePoly := MvPolynomial (Fin 4) ℂ
abbrev AmbPoly := MvPolynomial (Fin 6) ℂ

/-- Embedding of the four core coordinates `(X0, X1, Y0, Y1)` into
`Fin 6 = (X0, X1, X2, Y0, Y1, Y2)`. -/
def coreEmbedIdx : Fin 4 → Fin 6 := ![0, 1, 3, 4]

theorem coreEmbedIdx_injective : Function.Injective coreEmbedIdx := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [coreEmbedIdx] at h ⊢

theorem coreEmbedIdx_ne_two (r : Fin 4) : coreEmbedIdx r ≠ 2 := by
  fin_cases r <;> decide

theorem coreEmbedIdx_ne_five (r : Fin 4) : coreEmbedIdx r ≠ 5 := by
  fin_cases r <;> decide

/-- Algebra embedding of four-variable core polynomials into ambient six-variable polynomials. -/
def coreEmbed : CorePoly →ₐ[ℂ] AmbPoly := MvPolynomial.rename coreEmbedIdx

theorem coreEmbed_injective : Function.Injective coreEmbed :=
  MvPolynomial.rename_injective coreEmbedIdx coreEmbedIdx_injective

theorem coreEmbed_ne_zero {P : CorePoly} (hP : P ≠ 0) : coreEmbed P ≠ 0 := by
  intro h
  exact hP (coreEmbed_injective (by simpa only [map_zero] using h))

theorem coreEmbed_isHomogeneous {P : CorePoly} {k : ℕ} (hP : P.IsHomogeneous k) :
    (coreEmbed P).IsHomogeneous k :=
  hP.rename_isHomogeneous (f := coreEmbedIdx)

/-- The four-variable sextic core `H` of `four-plus-two-residual`. -/
def H_fpt : CorePoly :=
  X 0 ^ 6 + C (5 / 7 : ℂ) * X 0 ^ 5 * X 1 + C (5 / 7 : ℂ) * X 0 ^ 3 * X 1 * X 2 * X 3 +
  C (10 / 7 : ℂ) * X 0 * X 1 ^ 5 + C (10 / 7 : ℂ) * X 0 * X 1 * X 2 ^ 3 * X 3 +
  X 1 ^ 6 + X 2 ^ 6 + C (5 / 7 : ℂ) * X 2 ^ 5 * X 3 + C (15 / 7 : ℂ) * X 2 * X 3 ^ 5 + X 3 ^ 6

/-- The four-variable source monomial `A = X0^3 * Y0^3`. -/
def A_fpt : CorePoly := X 0 ^ 3 * X 2 ^ 3

/-- The binary sextic summand `B(X2, Y2)` of `four-plus-two-residual`. -/
def B_fpt : AmbPoly :=
  X 2 ^ 6 + C (15 / 7 : ℂ) * X 2 ^ 4 * X 5 ^ 2 + C (10 / 7 : ℂ) * X 2 ^ 2 * X 5 ^ 4 + X 5 ^ 6

private theorem C_ofNat_eq {σ : Type*} (n : ℕ) [n.AtLeastTwo] :
    (C (OfNat.ofNat n : ℂ) : MvPolynomial σ ℂ) = OfNat.ofNat n :=
  map_ofNat C n

private theorem pderiv_ofNat_zero {σ : Type*} (j : σ) (n : ℕ) [n.AtLeastTwo] :
    pderiv j (OfNat.ofNat n : MvPolynomial σ ℂ) = 0 := by
  rw [← map_ofNat C n, pderiv_C]

theorem target_F_eq : (HodgeComputer.FourPlusTwoResidual.F : AmbPoly) = coreEmbed H_fpt + B_fpt := by
  have h5 : (5 : AmbPoly) * C (1 / 7 : ℂ) = C (5 / 7 : ℂ) := by
    rw [← C_ofNat_eq 5, ← map_mul]; congr 1; norm_num
  have h10 : (10 : AmbPoly) * C (1 / 7 : ℂ) = C (10 / 7 : ℂ) := by
    rw [← C_ofNat_eq 10, ← map_mul]; congr 1; norm_num
  have h15 : (15 : AmbPoly) * C (1 / 7 : ℂ) = C (15 / 7 : ℂ) := by
    rw [← C_ofNat_eq 15, ← map_mul]; congr 1; norm_num
  dsimp only [HodgeComputer.FourPlusTwoResidual.F, HodgeComputer.FourPlusTwoResidual.n,
    coreEmbed, H_fpt, B_fpt]
  simp only [map_add, map_mul, map_pow, rename_X, rename_C, coreEmbedIdx,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    X 0 ^ 5 * X 1 * h5 + X 0 ^ 3 * X 1 * X 3 * X 4 * h5 +
    X 0 * X 1 ^ 5 * h10 + X 0 * X 1 * X 3 ^ 3 * X 4 * h10 +
    X 2 ^ 4 * X 5 ^ 2 * h15 + X 2 ^ 2 * X 5 ^ 4 * h10 +
    X 3 ^ 5 * X 4 * h5 + X 3 * X 4 ^ 5 * h15

theorem target_A_eq : (HodgeComputer.FourPlusTwoResidual.A : AmbPoly) = coreEmbed A_fpt := by
  dsimp only [HodgeComputer.FourPlusTwoResidual.A, HodgeComputer.FourPlusTwoResidual.n,
    coreEmbed, A_fpt]
  simp [coreEmbedIdx]

theorem target_d_eq : HodgeComputer.FourPlusTwoResidual.d = 6 := rfl

theorem target_q_eq : HodgeComputer.FourPlusTwoResidual.q = 1 := rfl

private theorem isHomogeneous_X_pow {σ : Type*} (i : σ) (k : ℕ) :
    ((X i : MvPolynomial σ ℂ) ^ k).IsHomogeneous k := by
  simpa using (isHomogeneous_X ℂ i).pow k

private theorem isHomogeneous_C_mul {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (c : ℂ) (hP : P.IsHomogeneous k) : (C c * P).IsHomogeneous k := by
  simpa using (isHomogeneous_C σ c).mul hP

private theorem isHomogeneous_pderiv {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous (k + 1)) (r : σ) : (pderiv r P).IsHomogeneous k := by
  intro m hm
  rw [coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single r 1) ≠ 0 := by
    intro h0
    simp [h0] at hm
  have hdeg := hP hne
  rw [map_add] at hdeg
  have hsingle : Finsupp.weight (1 : σ → ℕ) (Finsupp.single r 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [hsingle] at hdeg
  omega

theorem H_fpt_isHomogeneous : H_fpt.IsHomogeneous 6 := by
  unfold H_fpt
  refine (((((((((isHomogeneous_X_pow 0 6).add ?_).add ?_).add ?_).add ?_).add
    (isHomogeneous_X_pow 1 6)).add (isHomogeneous_X_pow 2 6)).add ?_).add ?_).add
    (isHomogeneous_X_pow 3 6)
  · simpa [mul_assoc] using isHomogeneous_C_mul (5 / 7 : ℂ)
      ((isHomogeneous_X_pow 0 5).mul (isHomogeneous_X ℂ 1))
  · simpa [mul_assoc] using isHomogeneous_C_mul (5 / 7 : ℂ)
      ((((isHomogeneous_X_pow 0 3).mul (isHomogeneous_X ℂ 1)).mul
        (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3))
  · simpa [mul_assoc] using isHomogeneous_C_mul (10 / 7 : ℂ)
      ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X_pow 1 5))
  · simpa [mul_assoc] using isHomogeneous_C_mul (10 / 7 : ℂ)
      ((((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul
        (isHomogeneous_X_pow 2 3)).mul (isHomogeneous_X ℂ 3))
  · simpa [mul_assoc] using isHomogeneous_C_mul (5 / 7 : ℂ)
      ((isHomogeneous_X_pow 2 5).mul (isHomogeneous_X ℂ 3))
  · simpa [mul_assoc] using isHomogeneous_C_mul (15 / 7 : ℂ)
      ((isHomogeneous_X ℂ 2).mul (isHomogeneous_X_pow 3 5))

theorem A_fpt_isHomogeneous : A_fpt.IsHomogeneous 6 := by
  simpa [A_fpt] using (isHomogeneous_X_pow 0 3).mul (isHomogeneous_X_pow 2 3)

theorem B_fpt_isHomogeneous : B_fpt.IsHomogeneous 6 := by
  unfold B_fpt
  refine (((isHomogeneous_X_pow 2 6).add ?_).add ?_).add (isHomogeneous_X_pow 5 6)
  · simpa [mul_assoc] using isHomogeneous_C_mul (15 / 7 : ℂ)
      ((isHomogeneous_X_pow 2 4).mul (isHomogeneous_X_pow 5 2))
  · simpa [mul_assoc] using isHomogeneous_C_mul (10 / 7 : ℂ)
      ((isHomogeneous_X_pow 2 2).mul (isHomogeneous_X_pow 5 4))

theorem H_fpt_ne_zero : H_fpt ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h
  simp [H_fpt] at hev

theorem B_fpt_ne_zero : B_fpt ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0, 0]) h
  simp [B_fpt] at hev

theorem F_fpt_ne_zero : coreEmbed H_fpt + B_fpt ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0, 0]) h
  simp [coreEmbed, H_fpt, B_fpt, coreEmbedIdx] at hev

/-! ### Partial derivatives of embedded core polynomials and `B_fpt` -/

theorem pderiv_coreEmbed (r : Fin 4) (P : CorePoly) :
    pderiv (coreEmbedIdx r) (coreEmbed P) = coreEmbed (pderiv r P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : coreEmbed (C c) = C c := by simp [coreEmbed]
    rw [hC, pderiv_C, pderiv_C, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hmul : coreEmbed (p * X j) = coreEmbed p * X (coreEmbedIdx j) := by
      simp [coreEmbed]
    have hX : pderiv (coreEmbedIdx r) (X (coreEmbedIdx j) : AmbPoly) =
        coreEmbed (pderiv r (X j : CorePoly)) := by
      by_cases h : j = r
      · subst h; simp [coreEmbed]
      · have hne : coreEmbedIdx j ≠ coreEmbedIdx r := coreEmbedIdx_injective.ne h
        simp [pderiv_X_of_ne h, pderiv_X_of_ne hne, coreEmbed]
    rw [hmul, pderiv_mul, hp, hX, pderiv_mul, map_add, map_mul, map_mul]
    have hXj : coreEmbed (X j) = X (coreEmbedIdx j) := by simp [coreEmbed]
    rw [hXj]

theorem pderiv_coreEmbed_two (P : CorePoly) : pderiv 2 (coreEmbed P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : coreEmbed (C c) = C c := by simp [coreEmbed]
    rw [hC, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have hmul : coreEmbed (p * X j) = coreEmbed p * X (coreEmbedIdx j) := by
      simp [coreEmbed]
    rw [hmul, pderiv_mul, hp, pderiv_X_of_ne (coreEmbedIdx_ne_two j), zero_mul, mul_zero, add_zero]

theorem pderiv_coreEmbed_five (P : CorePoly) : pderiv 5 (coreEmbed P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hC : coreEmbed (C c) = C c := by simp [coreEmbed]
    rw [hC, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p j hp =>
    have hmul : coreEmbed (p * X j) = coreEmbed p * X (coreEmbedIdx j) := by
      simp [coreEmbed]
    rw [hmul, pderiv_mul, hp, pderiv_X_of_ne (coreEmbedIdx_ne_five j), zero_mul, mul_zero, add_zero]

theorem pderiv_B_fpt_core (r : Fin 4) : pderiv (coreEmbedIdx r) B_fpt = 0 := by
  have h2 : (2 : Fin 6) ≠ coreEmbedIdx r := (coreEmbedIdx_ne_two r).symm
  have h5 : (5 : Fin 6) ≠ coreEmbedIdx r := (coreEmbedIdx_ne_five r).symm
  unfold B_fpt
  simp [pderiv_X_of_ne h2, pderiv_X_of_ne h5]

theorem B_fpt_euler : X 2 * pderiv 2 B_fpt + X 5 * pderiv 5 B_fpt = 6 * B_fpt := by
  have h25 : (5 : Fin 6) ≠ 2 := by decide
  have h52 : (2 : Fin 6) ≠ 5 := by decide
  unfold B_fpt
  simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne h25, pderiv_X_of_ne h52, zero_mul, mul_zero, add_zero, zero_add, mul_one]
  ring

/-! ### Pure-monicity coprimality `IsRelPrime F D` -/

/-- Over any integral domain `R`, a monic polynomial is relatively prime to every nonzero constant
polynomial `Polynomial.C c`. -/
theorem isRelPrime_monic_C {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} {c : R} (hf : f.Monic) (hc : c ≠ 0) :
    IsRelPrime f (Polynomial.C c) := by
  intro p hpf hpc
  obtain ⟨q, hq⟩ := hpc
  have hCne : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
  have hpne : p ≠ 0 := fun hp => hCne (by simpa [hp] using hq)
  have hqne : q ≠ 0 := fun hq0 => hCne (by simpa [hq0] using hq)
  have hdeg : p.natDegree + q.natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hpne hqne, ← hq, Polynomial.natDegree_C]
  have hp0 : p.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
  obtain ⟨r, hr⟩ := hpf
  have hlc : p.coeff 0 * r.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff hr
    rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul, hpC, Polynomial.leadingCoeff_C] at h1
    exact h1.symm
  rw [hpC]
  exact (IsUnit.of_mul_eq_one _ hlc).map Polynomial.C

/-- Variable-separation equivalence putting coordinate `0` (`X0`) in the outer `Polynomial` slot. -/
private def sep0 : AmbPoly ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 5) ℂ) :=
  MvPolynomial.finSuccEquiv ℂ 5

/-- Variable-separation equivalence putting coordinate `2` (`X2`) in the outer `Polynomial` slot. -/
private def sep2 : AmbPoly ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 5) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 6) 2)).trans (MvPolynomial.finSuccEquiv ℂ 5)

private theorem sep0_C (c : ℂ) : sep0 (C c) = Polynomial.C (C c) := by
  have h : (MvPolynomial.finSuccEquiv ℂ 5).symm (Polynomial.C (C c)) = C c :=
    congrFun (congrArg DFunLike.coe (finSuccEquiv_comp_C_eq_C (R := ℂ) 5)) c
  simpa [sep0] using (congrArg (MvPolynomial.finSuccEquiv ℂ 5) h).symm

private theorem sep2_C (c : ℂ) : sep2 (C c) = Polynomial.C (C c) := by
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_C]
  exact sep0_C c

private theorem sep2_X_two : sep2 (X 2) = Polynomial.X := by
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, Equiv.swap_apply_right]
  exact finSuccEquiv_X_zero

private theorem sep2_X_zero : sep2 (X 0) = Polynomial.C (X 1) := by
  have h : Equiv.swap (0 : Fin 6) 2 0 = (1 : Fin 5).succ := by decide
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, h]
  exact finSuccEquiv_X_succ

private theorem sep2_X_one : sep2 (X 1) = Polynomial.C (X 0) := by
  have h : Equiv.swap (0 : Fin 6) 2 1 = (0 : Fin 5).succ := by decide
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, h]
  exact finSuccEquiv_X_succ

private theorem sep2_X_three : sep2 (X 3) = Polynomial.C (X 2) := by
  have h : Equiv.swap (0 : Fin 6) 2 3 = (2 : Fin 5).succ := by decide
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, h]
  exact finSuccEquiv_X_succ

private theorem sep2_X_four : sep2 (X 4) = Polynomial.C (X 3) := by
  have h : Equiv.swap (0 : Fin 6) 2 4 = (3 : Fin 5).succ := by decide
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, h]
  exact finSuccEquiv_X_succ

private theorem sep2_X_five : sep2 (X 5) = Polynomial.C (X 4) := by
  have h : Equiv.swap (0 : Fin 6) 2 5 = (4 : Fin 5).succ := by decide
  simp only [sep2, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, h]
  exact finSuccEquiv_X_succ

private theorem sep2_coreEmbed (P : CorePoly) :
    ∃ q : MvPolynomial (Fin 5) ℂ, sep2 (coreEmbed P) = Polynomial.C q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C c, ?_⟩
    have hC : coreEmbed (C c) = C c := by simp [coreEmbed]
    rw [hC, sep2_C]
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by rw [map_add, map_add, hp', hq', map_add]⟩
  | mul_X p j hp =>
    obtain ⟨p', hp'⟩ := hp
    have hX : ∃ x : MvPolynomial (Fin 5) ℂ, sep2 (X (coreEmbedIdx j)) = Polynomial.C x := by
      fin_cases j
      · exact ⟨X 1, sep2_X_zero⟩
      · exact ⟨X 0, sep2_X_one⟩
      · exact ⟨X 2, sep2_X_three⟩
      · exact ⟨X 3, sep2_X_four⟩
    obtain ⟨x, hx⟩ := hX
    refine ⟨p' * x, ?_⟩
    have hmul : coreEmbed (p * X j) = coreEmbed p * X (coreEmbedIdx j) := by
      simp [coreEmbed]
    rw [hmul, map_mul, hp', hx, map_mul]

private theorem sep0_B_fpt :
    ∃ q : MvPolynomial (Fin 5) ℂ, sep0 B_fpt = Polynomial.C q := by
  refine ⟨X 1 ^ 6 + C (15 / 7 : ℂ) * X 1 ^ 4 * X 4 ^ 2 +
      C (10 / 7 : ℂ) * X 1 ^ 2 * X 4 ^ 4 + X 4 ^ 6, ?_⟩
  have h2 : (2 : Fin 6) = (1 : Fin 5).succ := rfl
  have h5 : (5 : Fin 6) = (4 : Fin 5).succ := rfl
  have hX2 : sep0 (X 2) = Polynomial.C (X 1) := by rw [h2]; exact finSuccEquiv_X_succ
  have hX5 : sep0 (X 5) = Polynomial.C (X 4) := by rw [h5]; exact finSuccEquiv_X_succ
  unfold B_fpt
  simp only [map_add, map_mul, map_pow, hX2, hX5, sep0_C]

private theorem degree_C_mul_X_pow_lt {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) {m n : ℕ} (h : m < n) :
    (Polynomial.C a * Polynomial.X ^ m).degree < (Polynomial.X ^ n : Polynomial R).degree := by
  rw [Polynomial.degree_X_pow]
  calc (Polynomial.C a * Polynomial.X ^ m).degree
      ≤ (m : WithBot ℕ) := Polynomial.degree_C_mul_X_pow_le m a
    _ < (n : WithBot ℕ) := Nat.cast_lt.mpr h

private theorem degree_C_lt_X_pow {R : Type*} [CommRing R] [Nontrivial R]
    (a : R) {n : ℕ} (h : 0 < n) :
    (Polynomial.C a).degree < (Polynomial.X ^ n : Polynomial R).degree := by
  rw [Polynomial.degree_X_pow]
  exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_lt.mpr h)

private theorem sep2_F_monic : (sep2 (coreEmbed H_fpt + B_fpt)).Monic := by
  obtain ⟨h', hh'⟩ := sep2_coreEmbed H_fpt
  have hB : sep2 B_fpt = Polynomial.X ^ 6 +
      (Polynomial.C (C (15 / 7 : ℂ) * X 4 ^ 2) * Polynomial.X ^ 4 +
       Polynomial.C (C (10 / 7 : ℂ) * X 4 ^ 4) * Polynomial.X ^ 2 +
       Polynomial.C (X 4 ^ 6)) := by
    unfold B_fpt
    simp only [map_add, map_mul, map_pow, sep2_X_two, sep2_X_five, sep2_C]
    ring
  rw [map_add, hh', hB,
    show Polynomial.C h' + (Polynomial.X ^ 6 +
      (Polynomial.C (C (15 / 7 : ℂ) * X 4 ^ 2) * Polynomial.X ^ 4 +
       Polynomial.C (C (10 / 7 : ℂ) * X 4 ^ 4) * Polynomial.X ^ 2 +
       Polynomial.C (X 4 ^ 6))) =
      Polynomial.X ^ 6 +
      (Polynomial.C (C (15 / 7 : ℂ) * X 4 ^ 2) * Polynomial.X ^ 4 +
       Polynomial.C (C (10 / 7 : ℂ) * X 4 ^ 4) * Polynomial.X ^ 2 +
       Polynomial.C (X 4 ^ 6 + h')) by rw [map_add]; ring]
  refine (Polynomial.monic_X_pow 6).add_of_left ?_
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (degree_C_lt_X_pow _ (by decide)))
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt (degree_C_mul_X_pow_lt _ (by decide)) (degree_C_mul_X_pow_lt _ (by decide)))

private theorem sep0_F_monic : (sep0 (coreEmbed H_fpt + B_fpt)).Monic := by
  obtain ⟨b', hb'⟩ := sep0_B_fpt
  have hX0 : sep0 (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have hX1 : sep0 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := (0 : Fin 5))
  have hX3 : sep0 (X 3) = Polynomial.C (X 2) := finSuccEquiv_X_succ (j := (2 : Fin 5))
  have hX4 : sep0 (X 4) = Polynomial.C (X 3) := finSuccEquiv_X_succ (j := (3 : Fin 5))
  have hH : sep0 (coreEmbed H_fpt) = Polynomial.X ^ 6 +
      (Polynomial.C (C (5 / 7 : ℂ) * X 0) * Polynomial.X ^ 5 +
       Polynomial.C (C (5 / 7 : ℂ) * X 0 * X 2 * X 3) * Polynomial.X ^ 3 +
       Polynomial.C (C (10 / 7 : ℂ) * X 0 ^ 5 + C (10 / 7 : ℂ) * X 0 * X 2 ^ 3 * X 3) *
         Polynomial.X ^ 1 +
       Polynomial.C (X 0 ^ 6 + X 2 ^ 6 + C (5 / 7 : ℂ) * X 2 ^ 5 * X 3 +
         C (15 / 7 : ℂ) * X 2 * X 3 ^ 5 + X 3 ^ 6)) := by
    unfold coreEmbed H_fpt
    simp only [map_add, map_mul, map_pow, rename_X, rename_C, coreEmbedIdx,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hX0, hX1, hX3, hX4, sep0_C]
    ring
  rw [map_add, hH, hb']
  have hre : Polynomial.X ^ 6 +
      (Polynomial.C (C (5 / 7 : ℂ) * X 0) * Polynomial.X ^ 5 +
       Polynomial.C (C (5 / 7 : ℂ) * X 0 * X 2 * X 3) * Polynomial.X ^ 3 +
       Polynomial.C (C (10 / 7 : ℂ) * X 0 ^ 5 + C (10 / 7 : ℂ) * X 0 * X 2 ^ 3 * X 3) *
         Polynomial.X ^ 1 +
       Polynomial.C (X 0 ^ 6 + X 2 ^ 6 + C (5 / 7 : ℂ) * X 2 ^ 5 * X 3 +
         C (15 / 7 : ℂ) * X 2 * X 3 ^ 5 + X 3 ^ 6)) + Polynomial.C b' =
      Polynomial.X ^ 6 +
      (Polynomial.C (C (5 / 7 : ℂ) * X 0) * Polynomial.X ^ 5 +
       Polynomial.C (C (5 / 7 : ℂ) * X 0 * X 2 * X 3) * Polynomial.X ^ 3 +
       Polynomial.C (C (10 / 7 : ℂ) * X 0 ^ 5 + C (10 / 7 : ℂ) * X 0 * X 2 ^ 3 * X 3) *
         Polynomial.X ^ 1 +
       Polynomial.C (X 0 ^ 6 + X 2 ^ 6 + C (5 / 7 : ℂ) * X 2 ^ 5 * X 3 +
         C (15 / 7 : ℂ) * X 2 * X 3 ^ 5 + X 3 ^ 6 + b')) := by
    simp only [Polynomial.C_add]
    ring
  rw [hre]
  refine (Polynomial.monic_X_pow 6).add_of_left ?_
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ (degree_C_lt_X_pow _ (by decide)))
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt ?_ (degree_C_mul_X_pow_lt _ (by decide)))
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _)
    (max_lt (degree_C_mul_X_pow_lt _ (by decide)) (degree_C_mul_X_pow_lt _ (by decide)))

theorem isRelPrime_F_core (P : CorePoly) (hP : P ≠ 0) :
    IsRelPrime (coreEmbed H_fpt + B_fpt) (coreEmbed P) := by
  obtain ⟨q, hq⟩ := sep2_coreEmbed P
  have hqne : q ≠ 0 := by
    intro h0
    have : sep2 (coreEmbed P) = 0 := by simpa [h0] using hq
    exact coreEmbed_ne_zero hP (sep2.injective (by simpa using this))
  have hrel : IsRelPrime (sep2 (coreEmbed H_fpt + B_fpt)) (sep2 (coreEmbed P)) := by
    rw [hq]
    exact isRelPrime_monic_C sep2_F_monic hqne
  exact relPrime_of_retract sep2.toRingHom sep2.symm.toRingHom
    (RingHom.ext fun x => sep2.symm_apply_apply x) hrel

theorem isRelPrime_F_B : IsRelPrime (coreEmbed H_fpt + B_fpt) B_fpt := by
  obtain ⟨q, hq⟩ := sep0_B_fpt
  have hqne : q ≠ 0 := by
    intro h0
    have : sep0 B_fpt = 0 := by simpa [h0] using hq
    exact B_fpt_ne_zero (sep0.injective (by simpa using this))
  have hrel : IsRelPrime (sep0 (coreEmbed H_fpt + B_fpt)) (sep0 B_fpt) := by
    rw [hq]
    exact isRelPrime_monic_C sep0_F_monic hqne
  exact relPrime_of_retract sep0.toRingHom sep0.symm.toRingHom
    (RingHom.ext fun x => sep0.symm_apply_apply x) hrel

/-! ### §2.8 Suspension Lift into `HodgeComputer.HasCertificate` -/

/-- Purely algebraic ring identity underlying Eq. (2.8.2) — kept abstract over opaque ring
elements so `ring` never expands concrete sextic polynomials. -/
private theorem suspension_e2_algebra {R : Type*} [CommRing R]
    (H A B G K divM dirG : R)
    (hPDE : 3 * H * (G * divM - dirG) - 5 * G * K = 3 * H * G ^ 2 * A) :
    (18 * H * B * G) * (-12 * B * divM + 2 * (3 * H * G * A + 2 * K)) -
      (-216 * B ^ 2 * G * K - 216 * H * B ^ 2 * dirG +
        108 * H * B * G * (3 * H * G * A + 2 * K)) =
      (H + B) * (-72 * B * G * (3 * H * G * A + 2 * K)) := by
  linear_combination -72 * B ^ 2 * hPDE

private theorem suspension_e1_algebra {R : Type*} [CommRing R]
    (H A B G K dH0 dH1 dH3 dH4 m0 m1 m2 m3 x2 dB2 x5 dB5 : R)
    (hK : K = dH0 * m0 + dH1 * m1 + dH3 * m2 + dH4 * m3)
    (hEuler : x2 * dB2 + x5 * dB5 = 6 * B) :
    dH0 * (-12 * B * m0) + dH1 * (-12 * B * m1) + dB2 * (x2 * (3 * H * G * A + 2 * K)) +
      dH3 * (-12 * B * m2) + dH4 * (-12 * B * m3) + dB5 * (x5 * (3 * H * G * A + 2 * K)) =
      A * (18 * H * B * G) := by
  rw [hK]
  linear_combination (3 * H * G * A + 2 * (dH0 * m0 + dH1 * m1 + dH3 * m2 + dH4 * m3)) * hEuler

private theorem suspension_dirD_algebra {R : Type*} [CommRing R]
    (H B G K dirG Cpoly dH0 dH1 dH3 dH4 dG0 dG1 dG3 dG4 m0 m1 m2 m3 x2 dB2 x5 dB5 : R)
    (hK : K = dH0 * m0 + dH1 * m1 + dH3 * m2 + dH4 * m3)
    (hdirG : dirG = dG0 * m0 + dG1 * m1 + dG3 * m2 + dG4 * m3)
    (hEuler : x2 * dB2 + x5 * dB5 = 6 * B) :
    18 * B * (dH0 * G + H * dG0) * (-12 * B * m0) +
      18 * B * (dH1 * G + H * dG1) * (-12 * B * m1) +
      18 * H * G * dB2 * (x2 * Cpoly) +
      18 * B * (dH3 * G + H * dG3) * (-12 * B * m2) +
      18 * B * (dH4 * G + H * dG4) * (-12 * B * m3) +
      18 * H * G * dB5 * (x5 * Cpoly) =
    -216 * B ^ 2 * G * K - 216 * H * B ^ 2 * dirG + 108 * H * B * G * Cpoly := by
  rw [hK, hdirG]
  linear_combination 18 * H * G * Cpoly * hEuler

private theorem suspension_h1_h2
    (H A B G' K divM dirG : AmbPoly) (M' : Fin 4 → AmbPoly)
    (hK_eq : K = pderiv 0 H * M' 0 + pderiv 1 H * M' 1 +
      pderiv 3 H * M' 2 + pderiv 4 H * M' 3)
    (hdivM_eq : divM = pderiv 0 (M' 0) + pderiv 1 (M' 1) +
      pderiv 3 (M' 2) + pderiv 4 (M' 3))
    (hdirG_eq : dirG = pderiv 0 G' * M' 0 + pderiv 1 G' * M' 1 +
      pderiv 3 G' * M' 2 + pderiv 4 G' * M' 3)
    (hC_p2 : pderiv 2 (3 * H * G' * A + 2 * K) = 0)
    (hC_p5 : pderiv 5 (3 * H * G' * A + 2 * K) = 0)
    (hB0 : pderiv 0 B = 0) (hB1 : pderiv 1 B = 0)
    (hB3 : pderiv 3 B = 0) (hB4 : pderiv 4 B = 0)
    (hH2 : pderiv 2 H = 0) (hH5 : pderiv 5 H = 0)
    (hG2 : pderiv 2 G' = 0) (hG5 : pderiv 5 G' = 0)
    (hBeuler : X 2 * pderiv 2 B + X 5 * pderiv 5 B = 6 * B)
    (hPDE' : 3 * H * (G' * divM - dirG) - 5 * G' * K = 3 * H * G' ^ 2 * A) :
    let Cpoly : AmbPoly := 3 * H * G' * A + 2 * K
    let D : AmbPoly := 18 * H * B * G'
    let N : Fin 6 → AmbPoly :=
      ![-12 * B * M' 0, -12 * B * M' 1, X 2 * Cpoly, -12 * B * M' 2, -12 * B * M' 3, X 5 * Cpoly]
    let Q : AmbPoly := -72 * B * G' * Cpoly
    ((1 : ℕ) : AmbPoly) * HodgeTestbed.directional (H + B) N = A * D ∧
      HodgeTestbed.divergenceNumerator D N = (H + B) ^ 1 * Q := by
  intro Cpoly D N Q
  constructor
  · rw [Nat.cast_one, one_mul]
    simp only [HodgeTestbed.directional, Fin.sum_univ_six, N,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_add, hB0, hB1, hB3, hB4, hH2, hH5, add_zero, zero_add]
    exact suspension_e1_algebra H A B G' K (pderiv 0 H) (pderiv 1 H) (pderiv 3 H) (pderiv 4 H)
      (M' 0) (M' 1) (M' 2) (M' 3) (X 2) (pderiv 2 B) (X 5) (pderiv 5 B) hK_eq hBeuler
  · rw [pow_one]
    have hdivN : HodgeTestbed.divergence N = -12 * B * divM + 2 * Cpoly := by
      have hp12 (j : Fin 6) : pderiv j (12 : AmbPoly) = 0 := pderiv_ofNat_zero j 12
      have hpC2 : pderiv 2 Cpoly = 0 := hC_p2
      have hpC5 : pderiv 5 Cpoly = 0 := hC_p5
      conv_lhs =>
        simp only [HodgeTestbed.divergence, Fin.sum_univ_six, N,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          pderiv_mul, map_neg, hp12, pderiv_X_self,
          hB0, hB1, hB3, hB4, hpC2, hpC5, neg_zero, zero_mul, mul_zero, add_zero, zero_add]
      rw [hdivM_eq]
      ring
    have hdirD : HodgeTestbed.directional D N =
        -216 * B ^ 2 * G' * K - 216 * H * B ^ 2 * dirG + 108 * H * B * G' * Cpoly := by
      have hp18 (j : Fin 6) : pderiv j (18 : AmbPoly) = 0 := pderiv_ofNat_zero j 18
      have hpD_core (j : Fin 6) (hBj : pderiv j B = 0) :
          pderiv j D = 18 * B * (pderiv j H * G' + H * pderiv j G') := by
        have hDmul : D = (18 * B) * (H * G') := by dsimp only [D]; ring
        rw [hDmul, pderiv_mul, pderiv_mul, hp18, hBj, zero_mul, mul_zero, add_zero,
          zero_mul, zero_add, pderiv_mul]
      have hpD_bin (j : Fin 6) (hHj : pderiv j H = 0) (hGj : pderiv j G' = 0) :
          pderiv j D = 18 * H * G' * pderiv j B := by
        have hDmul : D = (18 * H * G') * B := by dsimp only [D]; ring
        rw [hDmul, pderiv_mul, pderiv_mul, pderiv_mul, hp18, hHj, hGj]
        ring
      have hpD0 := hpD_core 0 hB0
      have hpD1 := hpD_core 1 hB1
      have hpD3 := hpD_core 3 hB3
      have hpD4 := hpD_core 4 hB4
      have hpD2 := hpD_bin 2 hH2 hG2
      have hpD5 := hpD_bin 5 hH5 hG5
      simp only [HodgeTestbed.directional, Fin.sum_univ_six, N,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hpD0, hpD1, hpD2, hpD3, hpD4, hpD5]
      exact suspension_dirD_algebra H B G' K dirG Cpoly
        (pderiv 0 H) (pderiv 1 H) (pderiv 3 H) (pderiv 4 H)
        (pderiv 0 G') (pderiv 1 G') (pderiv 3 G') (pderiv 4 G')
        (M' 0) (M' 1) (M' 2) (M' 3) (X 2) (pderiv 2 B) (X 5) (pderiv 5 B)
        hK_eq hdirG_eq hBeuler
    unfold HodgeTestbed.divergenceNumerator
    rw [hdivN, hdirD]
    exact suspension_e2_algebra H A B G' K divM dirG hPDE'

/-- Exact §2.8 suspension: any homogeneous degree-7 rational core primitive `M / G` solving
`3 * H_fpt * (G * div M - dG(M)) - 5 * G * dH_fpt(M) = 3 * H_fpt * G^2 * A_fpt`
supplies a legal `HodgeComputer.Verify` certificate for `four-plus-two-residual`. -/
private theorem hasCertificate_of_core_certificate_aux
    {k : ℕ} {G : CorePoly} {M : Fin 4 → CorePoly}
    (hG_ne : G ≠ 0)
    (hG_hom : G.IsHomogeneous k)
    (hM_hom : ∀ r, (M r).IsHomogeneous (k + 7))
    (hPDE : 3 * H_fpt * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_fpt M = 3 * H_fpt * G ^ 2 * A_fpt) :
    HodgeComputer.HasCertificate (n := 5) (coreEmbed H_fpt + B_fpt) (coreEmbed A_fpt) 6 1 := by
  let H : AmbPoly := coreEmbed H_fpt
  let A : AmbPoly := coreEmbed A_fpt
  let B : AmbPoly := B_fpt
  let F : AmbPoly := H + B
  let G' : AmbPoly := coreEmbed G
  let M' : Fin 4 → AmbPoly := fun r => coreEmbed (M r)
  let K : AmbPoly := coreEmbed (HodgeTestbed.directional H_fpt M)
  let Cpoly : AmbPoly := 3 * H * G' * A + 2 * K
  let D : AmbPoly := 18 * H * B * G'
  let N : Fin 6 → AmbPoly :=
    ![-12 * B * M' 0, -12 * B * M' 1, X 2 * Cpoly, -12 * B * M' 2, -12 * B * M' 3, X 5 * Cpoly]
  let Q : AmbPoly := -72 * B * G' * Cpoly
  have hH_hom : H.IsHomogeneous 6 := coreEmbed_isHomogeneous H_fpt_isHomogeneous
  have hA_hom : A.IsHomogeneous 6 := coreEmbed_isHomogeneous A_fpt_isHomogeneous
  have hB_hom : B.IsHomogeneous 6 := B_fpt_isHomogeneous
  have hF_hom : F.IsHomogeneous 6 := hH_hom.add hB_hom
  have hG'_hom : G'.IsHomogeneous k := coreEmbed_isHomogeneous hG_hom
  have hM'_hom : ∀ r, (M' r).IsHomogeneous (k + 7) := fun r => coreEmbed_isHomogeneous (hM_hom r)
  have hK_hom : K.IsHomogeneous (k + 12) := by
    apply coreEmbed_isHomogeneous
    unfold HodgeTestbed.directional
    apply IsHomogeneous.sum
    intro r _
    have hp : (pderiv r H_fpt).IsHomogeneous 5 := isHomogeneous_pderiv H_fpt_isHomogeneous r
    have hmul : (pderiv r H_fpt * M r).IsHomogeneous (5 + (k + 7)) := hp.mul (hM_hom r)
    rwa [show 5 + (k + 7) = k + 12 by omega] at hmul
  have hC_hom : Cpoly.IsHomogeneous (k + 12) := by
    have h1 : (3 * H * G' * A).IsHomogeneous (k + 12) := by
      have hHGA : (H * G' * A).IsHomogeneous (6 + k + 6) := (hH_hom.mul hG'_hom).mul hA_hom
      have hdeg : 6 + k + 6 = k + 12 := by omega
      rw [hdeg] at hHGA
      have h3 : 3 * H * G' * A = C (3 : ℂ) * (H * G' * A) := by
        rw [C_ofNat_eq 3]; ring
      rw [h3]
      exact isHomogeneous_C_mul (3 : ℂ) hHGA
    have h2 : (2 * K).IsHomogeneous (k + 12) := by
      rw [← C_ofNat_eq 2]
      exact isHomogeneous_C_mul (2 : ℂ) hK_hom
    exact h1.add h2
  have hD_hom : D.IsHomogeneous (k + 12) := by
    have hHBG : (H * B * G').IsHomogeneous (6 + 6 + k) := (hH_hom.mul hB_hom).mul hG'_hom
    have hdeg : 6 + 6 + k = k + 12 := by omega
    rw [hdeg] at hHBG
    have h18 : D = C (18 : ℂ) * (H * B * G') := by
      dsimp only [D]; rw [C_ofNat_eq 18]; ring
    rw [h18]
    exact isHomogeneous_C_mul (18 : ℂ) hHBG
  have hD_ne : D ≠ 0 := by
    have h18 : (18 : AmbPoly) ≠ 0 := by
      rw [← C_ofNat_eq 18]
      exact C_ne_zero.mpr (by norm_num)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h18 (coreEmbed_ne_zero H_fpt_ne_zero)) B_fpt_ne_zero)
      (coreEmbed_ne_zero hG_ne)
  have hD_deg : D.totalDegree = k + 12 := hD_hom.totalDegree hD_ne
  have hN_hom : ∀ i : Fin 6, HodgeComputer.Homogeneous (N i) ((D.totalDegree : ℤ) + 6 * 1 - 5) := by
    have htarget : ((D.totalDegree : ℤ) + 6 * 1 - 5) = ((k + 13 : ℕ) : ℤ) := by
      rw [hD_deg]; omega
    rw [htarget]
    intro i
    apply HodgeComputer.Homogeneous.of_isHomogeneous
    have hBM (r : Fin 4) : (-12 * B * M' r).IsHomogeneous (k + 13) := by
      have hmul : (B * M' r).IsHomogeneous (6 + (k + 7)) := hB_hom.mul (hM'_hom r)
      have hdeg : 6 + (k + 7) = k + 13 := by omega
      rw [hdeg] at hmul
      have h12 : -12 * B * M' r = C (-12 : ℂ) * (B * M' r) := by
        rw [map_neg, C_ofNat_eq 12]; ring
      rw [h12]
      exact isHomogeneous_C_mul (-12 : ℂ) hmul
    have hXC (j : Fin 6) : (X j * Cpoly).IsHomogeneous (k + 13) := by
      have hmul : (X j * Cpoly).IsHomogeneous (1 + (k + 12)) := (isHomogeneous_X ℂ j).mul hC_hom
      have hdeg : 1 + (k + 12) = k + 13 := by omega
      rwa [hdeg] at hmul
    fin_cases i
    · exact hBM 0
    · exact hBM 1
    · exact hXC 2
    · exact hBM 2
    · exact hBM 3
    · exact hXC 5
  have hD_rel : IsRelPrime F D := by
    have hHG_ne : H_fpt * G ≠ 0 := mul_ne_zero H_fpt_ne_zero hG_ne
    have h18u : IsUnit (18 : AmbPoly) := by
      rw [← C_ofNat_eq 18]
      exact (isUnit_iff_ne_zero.mpr (by norm_num : (18 : ℂ) ≠ 0)).map C
    have hDeq : D = 18 * coreEmbed (H_fpt * G) * B := by
      dsimp only [D, H, G', B]; rw [map_mul]; ring
    rw [hDeq]
    have h18_rel : IsRelPrime F (18 : AmbPoly) := fun p _ hp => isUnit_of_dvd_unit hp h18u
    exact (h18_rel.mul_right (isRelPrime_F_core (H_fpt * G) hHG_ne)).mul_right isRelPrime_F_B
  -- Embedded core differential identities
  have hK_eq : K = pderiv 0 H * M' 0 + pderiv 1 H * M' 1 +
      pderiv 3 H * M' 2 + pderiv 4 H * M' 3 := by
    have hsum : HodgeTestbed.directional H_fpt M =
        pderiv 0 H_fpt * M 0 + pderiv 1 H_fpt * M 1 +
        pderiv 2 H_fpt * M 2 + pderiv 3 H_fpt * M 3 := by
      simp [HodgeTestbed.directional, Fin.sum_univ_four]
    rw [show K = coreEmbed (HodgeTestbed.directional H_fpt M) from rfl, hsum]
    simp only [map_add, map_mul]
    rw [← pderiv_coreEmbed 0 H_fpt, ← pderiv_coreEmbed 1 H_fpt,
        ← pderiv_coreEmbed 2 H_fpt, ← pderiv_coreEmbed 3 H_fpt]
    rfl
  have hdivM_eq : coreEmbed (HodgeTestbed.divergence M) =
      pderiv 0 (M' 0) + pderiv 1 (M' 1) + pderiv 3 (M' 2) + pderiv 4 (M' 3) := by
    have hsum : HodgeTestbed.divergence M =
        pderiv 0 (M 0) + pderiv 1 (M 1) + pderiv 2 (M 2) + pderiv 3 (M 3) := by
      simp [HodgeTestbed.divergence, Fin.sum_univ_four]
    rw [hsum]
    simp only [map_add]
    rw [← pderiv_coreEmbed 0 (M 0), ← pderiv_coreEmbed 1 (M 1),
        ← pderiv_coreEmbed 2 (M 2), ← pderiv_coreEmbed 3 (M 3)]
    rfl
  have hdirG_eq : coreEmbed (HodgeTestbed.directional G M) =
      pderiv 0 G' * M' 0 + pderiv 1 G' * M' 1 +
      pderiv 3 G' * M' 2 + pderiv 4 G' * M' 3 := by
    have hsum : HodgeTestbed.directional G M =
        pderiv 0 G * M 0 + pderiv 1 G * M 1 +
        pderiv 2 G * M 2 + pderiv 3 G * M 3 := by
      simp [HodgeTestbed.directional, Fin.sum_univ_four]
    rw [hsum]
    simp only [map_add, map_mul]
    rw [← pderiv_coreEmbed 0 G, ← pderiv_coreEmbed 1 G,
        ← pderiv_coreEmbed 2 G, ← pderiv_coreEmbed 3 G]
    rfl
  have hC_p2 : pderiv 2 Cpoly = 0 := by
    have hCcore : Cpoly = coreEmbed (3 * H_fpt * G * A_fpt + 2 * HodgeTestbed.directional H_fpt M) := by
      dsimp only [Cpoly, H, G', A, K]
      simp only [map_add, map_mul, map_ofNat]
    rw [hCcore]
    exact pderiv_coreEmbed_two _
  have hC_p5 : pderiv 5 Cpoly = 0 := by
    have hCcore : Cpoly = coreEmbed (3 * H_fpt * G * A_fpt + 2 * HodgeTestbed.directional H_fpt M) := by
      dsimp only [Cpoly, H, G', A, K]
      simp only [map_add, map_mul, map_ofNat]
    rw [hCcore]
    exact pderiv_coreEmbed_five _
  have hB0 : pderiv 0 B = 0 := pderiv_B_fpt_core 0
  have hB1 : pderiv 1 B = 0 := pderiv_B_fpt_core 1
  have hB3 : pderiv 3 B = 0 := pderiv_B_fpt_core 2
  have hB4 : pderiv 4 B = 0 := pderiv_B_fpt_core 3
  have hH2 : pderiv 2 H = 0 := pderiv_coreEmbed_two H_fpt
  have hH5 : pderiv 5 H = 0 := pderiv_coreEmbed_five H_fpt
  have hG2 : pderiv 2 G' = 0 := pderiv_coreEmbed_two G
  have hG5 : pderiv 5 G' = 0 := pderiv_coreEmbed_five G
  have hPDE' : 3 * H * (G' * coreEmbed (HodgeTestbed.divergence M) -
      coreEmbed (HodgeTestbed.directional G M)) - 5 * G' * K = 3 * H * G' ^ 2 * A := by
    have h := congrArg coreEmbed hPDE
    simpa only [map_sub, map_mul, map_pow, map_ofNat] using h
  have ⟨h1, h2⟩ := suspension_h1_h2 H A B G' K
    (coreEmbed (HodgeTestbed.divergence M)) (coreEmbed (HodgeTestbed.directional G M)) M'
    hK_eq hdivM_eq hdirG_eq hC_p2 hC_p5 hB0 hB1 hB3 hB4 hH2 hH5 hG2 hG5 B_fpt_euler hPDE'
  have hVerify : HodgeComputer.Verify F A 6 1 D N Q := {
    hypersurface_ne_zero := F_fpt_ne_zero
    hypersurface_homogeneous := hF_hom
    source_homogeneous := by
      simpa using HodgeComputer.Homogeneous.of_isHomogeneous hA_hom
    denominator_ne_zero := hD_ne
    denominator_homogeneous := hD_deg ▸ hD_hom
    numerator_homogeneous := hN_hom
    denominator_legal := hD_rel
    identity := HodgeComputer.normalized_identity h1 h2
  }
  exact ⟨D, N, Q, hVerify⟩

theorem hasCertificate_of_core_certificate
    {k : ℕ} {G : CorePoly} {M : Fin 4 → CorePoly}
    (hG_ne : G ≠ 0)
    (hG_hom : G.IsHomogeneous k)
    (hM_hom : ∀ r, (M r).IsHomogeneous (k + 7))
    (hPDE : 3 * H_fpt * (G * HodgeTestbed.divergence M - HodgeTestbed.directional G M) -
            5 * G * HodgeTestbed.directional H_fpt M = 3 * H_fpt * G ^ 2 * A_fpt) :
    HodgeComputer.HasCertificate (n := HodgeComputer.FourPlusTwoResidual.n) HodgeComputer.FourPlusTwoResidual.F HodgeComputer.FourPlusTwoResidual.A HodgeComputer.FourPlusTwoResidual.d HodgeComputer.FourPlusTwoResidual.q := by
  change HodgeComputer.HasCertificate (n := 5)
    (HodgeComputer.FourPlusTwoResidual.F : AmbPoly)
    (HodgeComputer.FourPlusTwoResidual.A : AmbPoly)
    HodgeComputer.FourPlusTwoResidual.d
    HodgeComputer.FourPlusTwoResidual.q
  rw [target_F_eq, target_A_eq, target_d_eq, target_q_eq]
  exact hasCertificate_of_core_certificate_aux hG_ne hG_hom hM_hom hPDE

end FptSuspension

end


