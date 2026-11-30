-- Prove2me | solution 1 for BookProof.QuantumGravity3DGauge.qg3D_symmetricOn
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T09:47:55.497343+00:00
-- url     : https://prove2.me/submissions/2e8376ab-0394-4938-8a0c-a3e37f0d86f7

-- Generated from ChapterQuantumGravity3DGauge.lean — solution of BookProof.QuantumGravity3DGauge.qg3D_symmetricOn
import Mathlib
import Definitions.hex_58.hex_53.Def_ChapterQuantumGravity3DGauge
import Theorems.hex_fe.hex_45.Thm_BookProof_QuantumGravity3DGauge_signedOp_symmetricOn
import Theorems.hex_0e.hex_25.Thm_BookProof_QuantumGravity3DGauge_signedOp_quadForm
import Theorems.hex_78.hex_d6.Thm_BookProof_QuantumGravity3DGauge_torsionOps_symmetricOn
import Theorems.hex_9d.hex_93.Thm_BookProof_QuantumGravity3DGauge_qgMom_symmetricOn
open BookProof.QuantumGravity3DGauge




open MeasureTheory Complex MvPolynomial Filter Topology
open BookProof.HermiteProductCore BookProof.YangMillsHermite BookProof.YangMillsFriedrichs
open BookProof.FarisLavine BookProof.FriedrichsExtension BookProof.HermiteGalerkin
open BookProof.HashimotoShiftInvert BookProof.QuantumGravityDensitized

noncomputable section

variable {d : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {D : Submodule ℂ F}
variable {D : Submodule ℂ (L2d 84)}

set_option maxHeartbeats 1000000 in
theorem solution (Φ : CoreRep 84 D) (x : D) :
    quadForm (qg3DHamiltonian Φ) x
      = 1 / 2 * (∑ j, qgKappa j * ‖((qgMom Φ j x : D) : L2d 84)‖ ^ 2)
        + 1 / 2 * ∑ m, ‖((torsionOps Φ m x : D) : L2d 84)‖ ^ 2 :=
  signedOp_quadForm (qgMom_symmetricOn Φ) (torsionOps_symmetricOn Φ) x
