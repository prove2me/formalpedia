-- Prove2me | Definitions.hex_30.hex_47.Def_HodgeComputerFPT_NormContactMapAPI
-- name    : HodgeComputerFPT_NormContactMapAPI
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:14:30.263157+00:00
-- url     : https://prove2.me/theorems/3047c8a5-b4bc-593d-96a9-a67625902dc8
-- title:
--   HodgeComputer definitions: NormContactMapAPI
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_NormContactMapAPI` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptNormContactMap.lean

import Definitions.hex_88.hex_08.Def_HodgeComputerFPT_NormContactMap_Curve
import Theorems.hex_9a.hex_da.Thm_HodgeComputer_FourPlusTwoResidual_Proof_normContactMap_curve_final

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Limits

namespace FptNormContactMap

instance isSeparated_sC : IsSeparated sC :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_curve_final.isSeparated_sC

instance : curveC.IsSeparated := ⟨by
  have : IsSeparated (sC ≫ Limits.terminal.from SpecK) := inferInstance
  rwa [Subsingleton.elim (sC ≫ Limits.terminal.from SpecK) (Limits.terminal.from curveC)] at this⟩

theorem globalFunc_isAlgebraic_over_K (x : O0Ring) (y : OInfRing)
    (hxy : lGammaEquivInf (algebraMap O0Ring LGamma x) = algebraMap OInfRing LGammaInf y) :
    IsAlgebraic K (algebraMap O0Ring LGamma x) :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_curve_final.globalFunc_isAlgebraic_over_K x y hxy

theorem exists_r_FZ_mem_ideal_R1 :
    ∃ (r : R1) (A B : MvPolynomial (Fin 4) R1),
      r ≠ 0 ∧
      MvPolynomial.C r * MvPolynomial.map (algebraMap K R1) F_Z = A * Q2_R1 + B * h_R1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.normContactMap_curve_final.exists_r_FZ_mem_ideal_R1

end FptNormContactMap


