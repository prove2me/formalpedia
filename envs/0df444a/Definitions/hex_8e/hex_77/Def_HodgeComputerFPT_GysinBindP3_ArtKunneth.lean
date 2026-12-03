-- Prove2me | Definitions.hex_8e.hex_77.Def_HodgeComputerFPT_GysinBindP3_ArtKunneth
-- name    : HodgeComputerFPT_GysinBindP3_ArtKunneth
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:59:06.771601+00:00
-- url     : https://prove2.me/theorems/8e77d446-41a1-5e09-83ed-8c71e641e4b1
-- title:
--   HodgeComputer definitions: GysinBindP3 ArtKunneth
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinBindP3_ArtKunneth` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinBindP3.lean

import Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass
import Definitions.hex_40.hex_a0.Def_HodgeComputerFPT_GysinBindP3_KunnethSpec
import Theorems.hex_66.hex_de.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_cup43

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

structure GysinBindP3ArtKunnethBundle : Prop where
  artClassU1xP3_eq_sum_kunneth : ∀ (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)),
    S.artClassU1xP3 P hP =
      ∑ e ∈ (P * S.A.det).support.attach,
        H_dR_kunnethMap prodDataU1xP3 ⟨curveU1Cover1⟩ ⟨p3StdCover⟩ ⟨rectP3Cover⟩ (1 + 6)
          (HdRTensor.single (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ sP3 ⟨p3StdCover⟩ 1 6
            (r1OneFormClass ((P * S.A.det).coeff e.1) ⊗ₜ[K]
              stdEulerClass S.hN e.1 (by
                have hh := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_cup43.P_mul_detA_homog S P hP
                  (MvPolynomial.mem_support_iff.mp e.2)
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh)))

end FptGysinBindP3


