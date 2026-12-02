-- Prove2me | Definitions.hex_0b.hex_06.Def_Quantum_QuantumMechanics_OperatorInstancesProbe
-- name    : Quantum_QuantumMechanics_OperatorInstancesProbe
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T00:34:43.299844+00:00
-- url     : https://prove2.me/theorems/0b06ad65-1643-567e-86b0-21fbe2a1652f
-- title:
--   Operator Instances Probe
-- statement:
--   Definitions and structural lemmas for Operator Instances Probe, from Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Lisa Mizuno, Takahiro Namatame, Yuta Oriike, Masaya Taniguchi, Sho Sonoda, and Hayata Yamasaki (Hayata-Yamasaki-Group/lean-quantum; see pinned Apache-2.0 LICENSE and README.md)'s pinned Lean-Quantum: Quantum Information Theory, Löwner-Heinz, Lieb-Ando, and Sandwiched Rényi DPI development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/OperatorInstancesProbe.lean

import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
set_option autoImplicit true
namespace QuantumChannel
open QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]
example :
    (inferInstance : Norm (L ℋ)) =
      (inferInstance : CStarAlgebra (L ℋ)).toNorm := by
  with_reducible_and_instances rfl
example :
    (inferInstance : MetricSpace (L ℋ)) =
      (inferInstance : CStarAlgebra (L ℋ)).toMetricSpace := by
  with_reducible_and_instances rfl
example :
    (Module.End.instRing : Ring (L ℋ)) =
      (inferInstance : CStarAlgebra (L ℋ)).toNormedRing.toRing := by
  with_reducible_and_instances rfl
example :
    (LinearMap.instStarRingId : StarRing (L ℋ)) =
      (inferInstance : CStarAlgebra (L ℋ)).toStarRing := by
  with_reducible_and_instances rfl
example :
    (Module.End.instAlgebra ℂ ℂ ℋ : Algebra ℂ (L ℋ)) =
      (inferInstance : CStarAlgebra (L ℋ)).toNormedAlgebra.toAlgebra := by
  with_reducible_and_instances rfl
example :
    (LinearMap.instStarModuleId : StarModule ℂ (L ℋ)) =
      (inferInstance : CStarAlgebra (L ℋ)).toStarModule := by
  with_reducible_and_instances rfl
example (X : L ℋ) : ‖X‖ = ‖X.toContinuousLinearMap‖ := rfl
example (x y : L ℋ) : dist x y = dist x.toContinuousLinearMap y.toContinuousLinearMap := rfl
example (x y : L ℋ) : (x ≤ y) = (y - x).IsPositive := rfl
end QuantumChannel


