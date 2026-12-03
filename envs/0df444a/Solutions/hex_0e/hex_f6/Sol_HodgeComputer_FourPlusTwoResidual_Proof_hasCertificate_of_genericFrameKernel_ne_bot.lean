-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.hasCertificate_of_genericFrameKernel_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:40:16.97171+00:00
-- url     : https://prove2.me/submissions/a8a7ea3c-44b5-432f-a0d2-82069e0a9d31

import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Definitions.hex_8b.hex_ec.Def_HodgeComputerFPT_Suspension
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
import Theorems.hex_d1.hex_72.Thm_HodgeComputer_FourPlusTwoResidual_Proof_genericFrameKernel_eq_top_of_ne_bot
import Theorems.hex_77.hex_cf.Thm_HodgeComputer_FourPlusTwoResidual_Proof_specialization_hasCertificate

set_option autoImplicit false

noncomputable section

namespace FptPillar1

open MvPolynomial FptMonomials FptSymbols FptSuspension
open scoped BigOperators

private theorem genericFrameKernel_eq_top_of_ne_bot (h : genericFrameKernel ≠ ⊥) :
    genericFrameKernel = ⊤ :=
  HodgeComputer.FourPlusTwoResidual.Proof.genericFrameKernel_eq_top_of_ne_bot h

private theorem hasCertificate_of_generic_solution
    {E : Type*} [Fintype E]
    (H_param : MvPolynomial (Fin 4) (MvPolynomial E ℂ))
    (t0 : E → ℂ)
    (hH0_eq : MvPolynomial.map (MvPolynomial.eval t0) H_param = H_fpt)
    {instA : Algebra ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))}
    (D : Fin 4 →
      @Derivation ℤ (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
        (FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ)))) _ _ _ instA _ _)
    (hD : ∀ (i : Fin 4) (P : MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))),
      D i (algebraMap _ _ P) = algebraMap _ _ (pderiv i P))
    (W : Fin 4 → FractionRing (MvPolynomial (Fin 4) (FractionRing (MvPolynomial E ℂ))))
    (hW :
      let K := FractionRing (MvPolynomial E ℂ)
      let P_K := MvPolynomial (Fin 4) K
      let F_K := FractionRing P_K
      let H_K : P_K := MvPolynomial.map (algebraMap (MvPolynomial E ℂ) K) H_param
      let A_K : P_K := MvPolynomial.map ((algebraMap (MvPolynomial E ℂ) K).comp MvPolynomial.C) A_fpt
      (∑ i : Fin 4, D i (W i)) -
        ((5 : F_K) / (3 * algebraMap P_K F_K H_K)) *
          (∑ i : Fin 4, W i * algebraMap P_K F_K (pderiv i H_K)) =
        algebraMap P_K F_K A_K) :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.FourPlusTwoResidual.n)
      HodgeComputer.FourPlusTwoResidual.F
      HodgeComputer.FourPlusTwoResidual.A
      HodgeComputer.FourPlusTwoResidual.d
      HodgeComputer.FourPlusTwoResidual.q :=
  HodgeComputer.FourPlusTwoResidual.Proof.specialization_hasCertificate H_param t0 hH0_eq D hD W hW

def targetPointC : Fin 44 → ℂ := fun e => (targetPointQ e : ℂ)

private theorem monomial_toExp_eq {R : Type*} [CommRing R] (a b c d : ℕ) (r : R) :
    MvPolynomial.monomial (toExp ![a, b, c, d]) r =
      MvPolynomial.C r * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b *
        MvPolynomial.X 2 ^ c * MvPolynomial.X 3 ^ d := by
  have hexp : toExp ![a, b, c, d] =
      Finsupp.single (0 : Fin 4) a + Finsupp.single (1 : Fin 4) b +
        Finsupp.single (2 : Fin 4) c + Finsupp.single (3 : Fin 4) d := by
    ext i
    simp only [toExp_apply, Finsupp.add_apply, Finsupp.single_apply]
    fin_cases i <;> simp
  rw [hexp, MvPolynomial.C_apply]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, zero_add, mul_one]

/-- Specializing `universalH ℂ` at `targetPointC` recovers `FptSuspension.H_fpt`. -/
theorem map_universalH_target :
    MvPolynomial.map (MvPolynomial.eval targetPointC) (universalH ℂ) = H_fpt := by
  simp only [universalH, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_X]
  let S : Finset (Fin 44) := {0, 1, 5, 6, 15, 19, 24, 35, 42, 43}
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · dsimp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
    have hE0 : E44 0 = ![0, 0, 0, 6] := by decide
    have hE1 : E44 1 = ![0, 0, 1, 5] := by decide
    have hE5 : E44 5 = ![0, 0, 5, 1] := by decide
    have hE6 : E44 6 = ![0, 0, 6, 0] := by decide
    have hE15 : E44 15 = ![0, 6, 0, 0] := by decide
    have hE19 : E44 19 = ![1, 1, 3, 1] := by decide
    have hE24 : E44 24 = ![1, 5, 0, 0] := by decide
    have hE35 : E44 35 = ![3, 1, 1, 1] := by decide
    have hE42 : E44 42 = ![5, 1, 0, 0] := by decide
    have hE43 : E44 43 = ![6, 0, 0, 0] := by decide
    have ht0 : targetPointC 0 = (1 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht1 : targetPointC 1 = (15 / 7 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht5 : targetPointC 5 = (5 / 7 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht6 : targetPointC 6 = (1 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht15 : targetPointC 15 = (1 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht19 : targetPointC 19 = (10 / 7 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht24 : targetPointC 24 = (10 / 7 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht35 : targetPointC 35 = (5 / 7 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht42 : targetPointC 42 = (5 / 7 : ℂ) := by simp [targetPointC, targetPointQ]
    have ht43 : targetPointC 43 = (1 : ℂ) := by simp [targetPointC, targetPointQ]
    rw [hE0, hE1, hE5, hE6, hE15, hE19, hE24, hE35, hE42, hE43,
        ht0, ht1, ht5, ht6, ht15, ht19, ht24, ht35, ht42, ht43]
    simp only [monomial_toExp_eq, map_one, pow_zero, pow_one, one_mul, mul_one, H_fpt]
    ring
  · intro e _ he
    have hq0 : targetPointQ e = 0 := by
      have hne : e ∉ ({0, 1, 5, 6, 15, 19, 24, 35, 42, 43} : Finset (Fin 44)) := he
      fin_cases e <;> first | exact False.elim (hne (by decide)) | rfl
    simp [targetPointC, hq0]

/-- The 27th basis monomial `mon GenericField (B6 targetAIdx)` equals the generic embedding of `A_fpt`. -/
theorem mon_targetAIdx_eq :
    mon GenericField (B6 targetAIdx) =
      MvPolynomial.map ((algebraMap ParamPoly GenericField).comp MvPolynomial.C) A_fpt := by
  rw [mon, B6_targetAIdx, monomial_toExp_eq]
  simp only [A_fpt, map_one, map_mul, map_pow, MvPolynomial.map_X, pow_zero, one_mul, mul_one]

/-- Any nontrivial element of `FptSymbols.genericFrameKernel` produces
a full Hodge certificate for `four-plus-two-residual`. -/
theorem hasCertificate_of_genericFrameKernel_ne_bot
    (h : FptSymbols.genericFrameKernel ≠ ⊥) :
    HodgeComputer.HasCertificate (n := HodgeComputer.FourPlusTwoResidual.n) HodgeComputer.FourPlusTwoResidual.F HodgeComputer.FourPlusTwoResidual.A HodgeComputer.FourPlusTwoResidual.d HodgeComputer.FourPlusTwoResidual.q := by
  classical
  have htop : FptSymbols.genericFrameKernel = ⊤ := genericFrameKernel_eq_top_of_ne_bot h
  let v : Label → GenericField := Pi.single (Sum.inl targetAIdx) 1
  have hv : v ∈ FptSymbols.genericFrameKernel := by
    rw [htop]; trivial
  obtain ⟨W, hW⟩ := (mem_genericFrameKernel_iff v).mp hv
  have hsum6 :
      (∑ i : Fin 32, algebraMap GenericField GenericSpatialRat (v (.inl i)) *
          algebraMap GenericSpatialPoly GenericSpatialRat (mon GenericField (B6 i))) =
        algebraMap GenericSpatialPoly GenericSpatialRat (mon GenericField (B6 targetAIdx)) := by
    rw [Finset.sum_eq_single targetAIdx]
    · simp [v]
    · intro i _ hi
      have hne : (Sum.inl i : Label) ≠ Sum.inl targetAIdx := fun heq => hi (Sum.inl.inj heq)
      simp [v, Pi.single_eq_of_ne hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hsum12 :
      (∑ j : Fin 16, algebraMap GenericField GenericSpatialRat (v (.inr j)) *
          algebraMap GenericSpatialPoly GenericSpatialRat (mon GenericField (B12 j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [v]
  rw [hsum6, hsum12, mul_zero, zero_mul, add_zero] at hW
  let W_scaled : Fin 4 → GenericSpatialRat := ((3 / 2 : GenericField) • W)
  have hW_scaled :
      twistedDiv genericH W_scaled =
        algebraMap GenericSpatialPoly GenericSpatialRat
          (MvPolynomial.map ((algebraMap ParamPoly GenericField).comp MvPolynomial.C) A_fpt) := by
    dsimp only [W_scaled]
    rw [twistedDiv_smul, hW, Algebra.smul_def, ← mon_targetAIdx_eq]
    have h32 : algebraMap GenericField GenericSpatialRat (3 / 2 : GenericField) =
        (3 / 2 : GenericSpatialRat) := by
      simp only [map_div₀, map_ofNat]
    rw [h32, ← mul_assoc]
    have hcancel : (3 / 2 : GenericSpatialRat) * (2 / 3 : GenericSpatialRat) = 1 := by norm_num
    rw [hcancel, one_mul]
  exact hasCertificate_of_generic_solution (universalH ℂ) targetPointC map_universalH_target
    (spatialPartial GenericField) (spatialPartial_algebraMap GenericField) W_scaled hW_scaled

end FptPillar1

end

theorem solution
    (h : FptSymbols.genericFrameKernel ≠ ⊥) :
    HodgeComputer.HasCertificate
      (n := HodgeComputer.FourPlusTwoResidual.n)
      HodgeComputer.FourPlusTwoResidual.F
      HodgeComputer.FourPlusTwoResidual.A
      HodgeComputer.FourPlusTwoResidual.d
      HodgeComputer.FourPlusTwoResidual.q :=
  FptPillar1.hasCertificate_of_genericFrameKernel_ne_bot h
