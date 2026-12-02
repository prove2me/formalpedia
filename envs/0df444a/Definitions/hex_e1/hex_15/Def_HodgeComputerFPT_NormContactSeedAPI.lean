-- Prove2me | Definitions.hex_e1.hex_15.Def_HodgeComputerFPT_NormContactSeedAPI
-- name    : HodgeComputerFPT_NormContactSeedAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:58:42.368187+00:00
-- url     : https://prove2.me/theorems/e115e4ea-1f71-5d7d-a39f-11cae1c79cf8
-- title:
--   HodgeComputer definitions: NormContactSeedAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactSeedAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactSeed.lean

import Definitions.hex_04.hex_08.Def_HodgeComputerFPT_NormContactSeed
import Theorems.hex_e5.hex_52.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_jac_and_dual
import Theorems.hex_ed.hex_3a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_C0_deg21
import Theorems.hex_57.hex_00.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_Art_deg37
import Theorems.hex_36.hex_21.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactSeed_H0_deg65

set_option autoImplicit false

namespace FptNormContactSeed

open MvPolynomial FptMonomials
open scoped BigOperators

theorem seed_jac_sub_det_ne_zero_field (K : Type*) [Field K] [CharZero K] :
    ((psiJac (fun j => (seedZ j : K))).submatrix id pivCols).det ≠ 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_jac_and_dual.jac_sub_det_ne_zero_field K

theorem seed_jac_mulVec_tangentZ :
    (psiJac seedZ).mulVec seedTangentZ = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_jac_and_dual.{0}.jac_mulVec_tangentZ

theorem seed_test_not_mem_artinian (K : Type*) [Field K] [CharZero K] :
    MvPolynomial.map (Int.castRingHom K) seedTestZ ∉
      Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.map (Int.castRingHom K) (artinianGensZ j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_jac_and_dual.test_not_mem_artinian K

theorem seed_C0_deg21_homog_mem {K : Type*} [Field K] [CharZero K]
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 21) :
    ∃ q : Fin 8 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (21 - degs_C0 j)) ∧
      monomial e (1 : K) = ∑ j : Fin 8, q j * MvPolynomial.map (Int.castRingHom K) (gensZ_C0 j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_C0_deg21 e he

theorem seed_Art_deg37_homog_mem {K : Type*} [Field K] [CharZero K]
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 37) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (37 - degs_Art j)) ∧
      monomial e (1 : K) = ∑ j : Fin 4, q j * MvPolynomial.map (Int.castRingHom K) (gensZ_Art j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_Art_deg37 e he

theorem seed_H0_deg65_homog_mem {K : Type*} [Field K] [CharZero K]
    (e : Exp) (he : e 0 + e 1 + e 2 + e 3 = 65) :
    ∃ q : Fin 4 → MvPolynomial (Fin 4) K,
      (∀ j, (q j).IsHomogeneous (65 - degs_H0 j)) ∧
      monomial e (1 : K) = ∑ j : Fin 4, q j * MvPolynomial.map (Int.castRingHom K) (gensZ_H0 j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactSeed_H0_deg65 e he

end FptNormContactSeed


