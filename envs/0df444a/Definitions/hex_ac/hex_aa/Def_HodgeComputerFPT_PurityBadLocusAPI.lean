-- Prove2me | Definitions.hex_ac.hex_aa.Def_HodgeComputerFPT_PurityBadLocusAPI
-- name    : HodgeComputerFPT_PurityBadLocusAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:30:02.864431+00:00
-- url     : https://prove2.me/theorems/acaa713a-a1b7-5359-95ac-a19423e76a6c
-- title:
--   HodgeComputer definitions: PurityBadLocusAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_PurityBadLocusAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptPurityBadLocus.lean

import Definitions.hex_16.hex_d7.Def_HodgeComputerFPT_PurityBadLocus_Core
import Theorems.hex_0a.hex_91.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityBadLocus_descent
import Theorems.hex_5c.hex_e9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityBadLocus_package

set_option autoImplicit false

noncomputable section

open MvPolynomial FptMonomials FptSymbols FptNormContactSeed FptNormContactMap

namespace FptPurityBadLocus

lemma isRelPrime_Q2_L_h_L : IsRelPrime Q2_L h_L :=
  HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_descent.isRelPrime_Q2_L_h_L

theorem mem_ideal_Q2_h_R1_of_mem_ideal_L {D : ℕ} (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous D)
    (hmem : MvPolynomial.map r1ToLGamma P ∈ Ideal.span ({Q2_L, h_L} : Set (MvPolynomial (Fin 4) LGamma))) :
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (D - 2) ∧ B.IsHomogeneous (D - 3) ∧ P = A * Q2_R1 + B * h_R1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_descent.mem_ideal_Q2_h_R1_of_mem_ideal_L P hP hmem

theorem F_Z_mem_ideal_R1 :
    ∃ A B : MvPolynomial (Fin 4) R1,
      A.IsHomogeneous (F_Z_deg - 2) ∧ B.IsHomogeneous (F_Z_deg - 3) ∧
      MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_descent.F_Z_mem_ideal_R1

theorem finiteDimensional_quotient_of_finite_poly {A : Type} [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra (Polynomial K) A] [IsScalarTower K (Polynomial K) A]
    [Module.Finite (Polynomial K) A]
    (p : Ideal A) (hp : p.IsPrime) (hp0 : p ≠ ⊥) :
    FiniteDimensional K (A ⧸ p) :=
  HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_package.finiteDimensional_quotient_of_finite_poly p hp hp0

def badLocus : BadLocusData := Classical.choice HodgeComputer.FourPlusTwoResidual.Proof.purityBadLocus_package.exists_badLocus

def G : MvPolynomial (Fin 4) K := badLocus.G
def G_deg : ℕ := badLocus.G_deg
theorem G_deg_pos : 0 < G_deg := badLocus.G_deg_pos
theorem G_ne_zero : G ≠ 0 := badLocus.G_ne_zero
theorem G_isHomogeneous : G.IsHomogeneous G_deg := badLocus.G_isHomogeneous
theorem isRelPrime_genericH_G : IsRelPrime FptSymbols.genericH G := badLocus.isRelPrime_genericH_G
theorem isRelPrime_F_Z_G : IsRelPrime F_Z G := badLocus.isRelPrime_F_Z_G

def n0 : ℕ := badLocus.n0
def nInf : ℕ := badLocus.nInf
def deg0 : Fin n0 → ℕ := badLocus.deg0
def degInf : Fin nInf → ℕ := badLocus.degInf
theorem deg0_pos (i : Fin n0) : 0 < deg0 i := badLocus.deg0_pos i
theorem degInf_pos (j : Fin nInf) : 0 < degInf j := badLocus.degInf_pos j
def tildeG0 : Fin n0 → MvPolynomial (Fin 4) O0Ring := badLocus.tildeG0
def tildeGInf : Fin nInf → MvPolynomial (Fin 4) OInfRing := badLocus.tildeGInf
theorem tildeG0_isHomogeneous (i : Fin n0) : (tildeG0 i).IsHomogeneous (deg0 i) :=
  badLocus.tildeG0_isHomogeneous i
theorem tildeGInf_isHomogeneous (j : Fin nInf) : (tildeGInf j).IsHomogeneous (degInf j) :=
  badLocus.tildeGInf_isHomogeneous j
theorem tildeG0_mem_ideal_R1 (i : Fin n0) :
    MvPolynomial.map (algebraMap O0Ring R1) (tildeG0 i) ∈
      Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1)) :=
  badLocus.tildeG0_mem_ideal_R1 i
theorem tildeGInf_mem_ideal_R1 (j : Fin nInf) :
    MvPolynomial.map oInfToR1.toRingHom (tildeGInf j) ∈
      Ideal.span ({Q2_R1, h_R1} : Set (MvPolynomial (Fin 4) R1)) :=
  badLocus.tildeGInf_mem_ideal_R1 j
theorem exists_tildeG0_at_prime (p : PrimeSpectrum O0Ring) (hp : sOpen ∈ p.asIdeal) :
    ∃ (i : Fin n0) (s : O0Ring) (R : MvPolynomial (Fin 4) K),
      s ∉ p.asIdeal ∧
      MvPolynomial.map (Ideal.Quotient.mk p.asIdeal) (tildeG0 i) *
          MvPolynomial.map (algebraMap K (O0Ring ⧸ p.asIdeal)) R =
        MvPolynomial.C (Ideal.Quotient.mk p.asIdeal s) *
          MvPolynomial.map (algebraMap K (O0Ring ⧸ p.asIdeal)) G :=
  badLocus.exists_tildeG0_at_prime p hp
theorem exists_tildeGInf_at_prime (q : PrimeSpectrum OInfRing) (hq : tOInf ∈ q.asIdeal) :
    ∃ (j : Fin nInf) (s : OInfRing) (R : MvPolynomial (Fin 4) K),
      s ∉ q.asIdeal ∧
      MvPolynomial.map (Ideal.Quotient.mk q.asIdeal) (tildeGInf j) *
          MvPolynomial.map (algebraMap K (OInfRing ⧸ q.asIdeal)) R =
        MvPolynomial.C (Ideal.Quotient.mk q.asIdeal s) *
          MvPolynomial.map (algebraMap K (OInfRing ⧸ q.asIdeal)) G :=
  badLocus.exists_tildeGInf_at_prime q hq

end FptPurityBadLocus


