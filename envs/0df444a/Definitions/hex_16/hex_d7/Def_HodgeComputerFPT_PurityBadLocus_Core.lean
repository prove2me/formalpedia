-- Prove2me | Definitions.hex_16.hex_d7.Def_HodgeComputerFPT_PurityBadLocus_Core
-- name    : HodgeComputerFPT_PurityBadLocus_Core
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:22:42.17741+00:00
-- url     : https://prove2.me/theorems/16d7b092-7358-577f-a23e-0a27a0f522a8
-- title:
--   HodgeComputer definitions: PurityBadLocus Core
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityBadLocus_Core` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityBadLocus.lean

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Definitions.hex_30.hex_47.Def_HodgeComputerFPT_NormContactMapAPI

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed FptNormContactMap

namespace FptPurityBadLocus

instance : IsDedekindDomain R1 :=
  IsLocalization.isDedekindDomain O0Ring
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr sOpen_ne_zero)) R1

private lemma algebraMap_O0Ring_R1_tO0 :
    algebraMap O0Ring R1 tO0 = tParamR1 := by
  apply r1ToLGamma_injective
  rw [r1ToLGamma_algebraMap, algebraMap_tO0, tParamR1, r1ToLGamma_zVarsR1]
  rfl

private lemma isUnit_algebraMap_O0Ring_R1_tO0 : IsUnit (algebraMap O0Ring R1 tO0) := by
  rw [algebraMap_O0Ring_R1_tO0]; exact isUnit_tParamR1

private def o0AwayTToR1 : O0AwayT →ₐ[K] R1 where
  __ := IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1) isUnit_algebraMap_O0Ring_R1_tO0
  commutes' c := by
    change IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1) isUnit_algebraMap_O0Ring_R1_tO0
      (algebraMap O0Ring O0AwayT (algebraMap K O0Ring c)) = algebraMap K R1 c
    rw [IsLocalization.Away.lift_eq]
    rfl

private lemma r1ToLGamma_o0AwayTToR1 (z : O0AwayT) :
    r1ToLGamma (o0AwayTToR1 z) = o0AwayTToLGamma z := by
  have h : r1ToLGamma.comp o0AwayTToR1.toRingHom = o0AwayTToLGamma := by
    apply IsLocalization.ringHom_ext (Submonoid.powers tO0)
    ext x
    change r1ToLGamma (IsLocalization.Away.lift tO0 (g := algebraMap O0Ring R1)
      isUnit_algebraMap_O0Ring_R1_tO0 (algebraMap O0Ring O0AwayT x)) =
      o0AwayTToLGamma (algebraMap O0Ring O0AwayT x)
    rw [IsLocalization.Away.lift_eq, r1ToLGamma_algebraMap]
    exact (IsLocalization.Away.lift_eq tO0 _ x).symm
  exact congrArg (fun f : O0AwayT →+* LGamma => f z) h

/-- Canonical `K`-algebra hom `OInfRing →ₐ[K] R1` via `OInfRing → OInfAwayT ≃ O0AwayT → R1`. -/
def oInfToR1 : OInfRing →ₐ[K] R1 :=
  o0AwayTToR1.comp (overlapAlgEquiv.symm.toAlgHom.comp (IsScalarTower.toAlgHom K OInfRing OInfAwayT))

/-- Compatibility of `oInfToR1` with `r1ToLGamma` and `lGammaEquivInf`. -/
theorem r1ToLGamma_oInfToR1 (y : OInfRing) :
    r1ToLGamma (oInfToR1 y) = lGammaEquivInf.symm (algebraMap OInfRing LGammaInf y) := by
  change r1ToLGamma (o0AwayTToR1 (overlapEquiv.symm (algebraMap OInfRing OInfAwayT y))) = _
  rw [r1ToLGamma_o0AwayTToR1]
  apply lGammaEquivInf.injective
  rw [lGammaEquivInf.apply_symm_apply]
  have h := oInfAwayTToLGammaInf_overlapHom (overlapEquiv.symm (algebraMap OInfRing OInfAwayT y))
  have h2 : overlapHom (overlapEquiv.symm (algebraMap OInfRing OInfAwayT y)) =
      algebraMap OInfRing OInfAwayT y :=
    overlapEquiv.apply_symm_apply (algebraMap OInfRing OInfAwayT y)
  have h3 : oInfAwayTToLGammaInf (algebraMap OInfRing OInfAwayT y) = algebraMap OInfRing LGammaInf y :=
    IsLocalization.Away.lift_eq tOInf _ y
  rw [h2, h3] at h
  exact h.symm

structure BadLocusData where
  G : MvPolynomial (Fin 4) K
  G_deg : ℕ
  G_deg_pos : 0 < G_deg
  G_ne_zero : G ≠ 0
  G_isHomogeneous : G.IsHomogeneous G_deg
  isRelPrime_genericH_G : IsRelPrime FptSymbols.genericH G
  isRelPrime_F_Z_G : IsRelPrime F_Z G
  n0 : ℕ
  nInf : ℕ
  deg0 : Fin n0 → ℕ
  degInf : Fin nInf → ℕ
  deg0_pos : ∀ i, 0 < deg0 i
  degInf_pos : ∀ j, 0 < degInf j
  tildeG0 : Fin n0 → MvPolynomial (Fin 4) O0Ring
  tildeGInf : Fin nInf → MvPolynomial (Fin 4) OInfRing
  tildeG0_isHomogeneous : ∀ i, (tildeG0 i).IsHomogeneous (deg0 i)
  tildeGInf_isHomogeneous : ∀ j, (tildeGInf j).IsHomogeneous (degInf j)
  tildeG0_mem_ideal_R1 : ∀ i,
    MvPolynomial.map (algebraMap O0Ring R1) (tildeG0 i) ∈
      Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1))
  tildeGInf_mem_ideal_R1 : ∀ j,
    MvPolynomial.map oInfToR1.toRingHom (tildeGInf j) ∈
      Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1))
  exists_tildeG0_at_prime : ∀ p : PrimeSpectrum O0Ring, sOpen ∈ p.asIdeal →
    ∃ (i : Fin n0) (s : O0Ring) (R : MvPolynomial (Fin 4) K),
      s ∉ p.asIdeal ∧
      MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) (tildeG0 i) *
          MvPolynomial.map (algebraMap K (O0Ring ⧸ p.asIdeal)) R =
        MvPolynomial.C (Ideal.Quotient.mk p.asIdeal s) *
          MvPolynomial.map (algebraMap K (O0Ring ⧸ p.asIdeal)) G
  exists_tildeGInf_at_prime : ∀ q : PrimeSpectrum OInfRing, tOInf ∈ q.asIdeal →
    ∃ (j : Fin nInf) (s : OInfRing) (R : MvPolynomial (Fin 4) K),
      s ∉ q.asIdeal ∧
      MvPolynomial.map (Ideal.Quotient.mk q.asIdeal) (tildeGInf j) *
          MvPolynomial.map (algebraMap K (OInfRing ⧸ q.asIdeal)) R =
        MvPolynomial.C (Ideal.Quotient.mk q.asIdeal s) *
          MvPolynomial.map (algebraMap K (OInfRing ⧸ q.asIdeal)) G

/-- Bundled coprimality and DVR-saturation descent theorems for `(Q2_R1, h_R1)`. -/
structure DescentBundle : Prop where
  isRelPrime_Q2_L_h_L : IsRelPrime Q2_L h_L
  mem_ideal_Q2_h_R1_of_mem_ideal_L : ∀ {D : ℕ} (P : MvPolynomial (Fin 4) R1),
    P.IsHomogeneous D →
    MvPolynomial.map r1ToLGamma P ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma)) →
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (D - 2) ∧ B.IsHomogeneous (D - 3) ∧ P = A * Q2_R1 + B * h_R1
  F_Z_mem_ideal_R1 :
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (F_Z_deg - 2) ∧ B.IsHomogeneous (F_Z_deg - 3) ∧
      MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1

/-- Bundled finite-residue-field lemma and existence of the global bad-locus avoidance package. -/
structure PackageBundle : Prop where
  finiteDimensional_quotient_of_finite_poly : ∀ {A : Type} [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    (p : Ideal A), p.IsPrime → p ≠ ⊥ → FiniteDimensional K (A ⧸ p)
  exists_badLocus : Nonempty BadLocusData

end FptPurityBadLocus


