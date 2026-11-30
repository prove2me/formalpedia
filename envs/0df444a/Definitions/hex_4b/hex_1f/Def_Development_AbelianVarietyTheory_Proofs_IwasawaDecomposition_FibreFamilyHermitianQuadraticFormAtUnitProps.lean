-- Prove2me | Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:17:10.023864+00:00
-- url     : https://prove2.me/theorems/4b1f2d24-4b98-5ce3-b347-9581fd442a8f
-- title:
--   Fibre Family Hermitian Quadratic Form At Unit Props
-- statement:
--   Definitions and structural lemmas for Fibre Family Hermitian Quadratic Form At Unit Props, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FibreFamilyHermitianQuadraticFormAtUnitProps.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.GaugeEx.FibBasic
section General
variable {V X : Type} [TopologicalSpace V] [MeasurableSpace V] [TopologicalSpace X]
  [MeasurableSpace X] {μ : Measure V} {f : V → X} {ν : Measure X} {B : Set X}
end General
end GlobalTheory.GaugeEx.FibBasic


