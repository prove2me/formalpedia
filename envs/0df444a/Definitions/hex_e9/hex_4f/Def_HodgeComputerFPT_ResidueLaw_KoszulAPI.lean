-- Prove2me | Definitions.hex_e9.hex_4f.Def_HodgeComputerFPT_ResidueLaw_KoszulAPI
-- name    : HodgeComputerFPT_ResidueLaw_KoszulAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T15:58:46.829463+00:00
-- url     : https://prove2.me/theorems/e94f2f9e-4217-5e26-8bb0-46ee5376c05e
-- title:
--   HodgeComputer definitions: ResidueLaw KoszulAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_ResidueLaw_KoszulAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptResidueLaw.lean

import Definitions.hex_c0.hex_8d.Def_HodgeComputerFPT_ResidueLaw_Koszul
import Theorems.hex_42.hex_7c.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_koszul_exact
import Theorems.hex_ca.hex_e7.Thm_HodgeComputer_FourPlusTwoResidual_Proof_residueLaw_graded_hilbert

set_option autoImplicit false

open MvPolynomial

namespace FptResidueLaw

universe u

theorem koszul_exact_of_powers_mem {R : Type u} [CommRing R]
    (f : Fin 4 → MvPolynomial (Fin 4) R) (D : ℕ)
    (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f)) :
    let fs := [f 0, f 1, f 2, f 3]
    let S := MvPolynomial (Fin 4) R
    (∀ x : KoszulObj fs S 0, koszulD fs S 0 x = 0 → x = 0) ∧
    (∀ x : KoszulObj fs S 1, koszulD fs S 1 x = 0 →
      ∃ y : KoszulObj fs S 0, koszulD fs S 0 y = x) ∧
    (∀ x : KoszulObj fs S 2, koszulD fs S 2 x = 0 →
      ∃ y : KoszulObj fs S 1, koszulD fs S 1 y = x) ∧
    (∀ x : KoszulObj fs S 3, koszulD fs S 3 x = 0 →
      ∃ y : KoszulObj fs S 2, koszulD fs S 2 y = x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_koszul_exact.{u}.koszul_exact_of_powers_mem f D hpow

theorem homogeneous_mem_ideal_of_gt_socle {L : Type u} [Field L]
    (f : Fin 4 → MvPolynomial (Fin 4) L) (d : Fin 4 → ℕ)
    (hd : ∀ i : Fin 4, 0 < d i) (hf : ∀ i : Fin 4, (f i).IsHomogeneous (d i))
    (D : ℕ) (hpow : ∀ j : Fin 4, (MvPolynomial.X j) ^ D ∈ Ideal.span (Set.range f))
    {n : ℕ} (hn : (d 0 - 1) + (d 1 - 1) + (d 2 - 1) + (d 3 - 1) < n)
    {P : MvPolynomial (Fin 4) L} (hP : P.IsHomogeneous n) :
    P ∈ Ideal.span (Set.range f) :=
  HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_graded_hilbert.{u}.homogeneous_mem_ideal_of_gt_socle f d hd hf D hpow hn hP

end FptResidueLaw


