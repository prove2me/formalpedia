-- Prove2me | Definitions.hex_4f.hex_4c.Def_SimpleExcursionConfiguration
-- name    : SimpleExcursionConfiguration
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T12:47:46.50851+00:00
-- url     : https://prove2.me/theorems/4f4c45be-8a3e-5419-a516-69c187425995
-- title:
--   SimpleExcursionConfiguration
-- statement:
--   Automatically extracted helper definition SimpleExcursionConfiguration from oversized parent candidate dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5.
-- source:
--   candidate-decomposition:bb6645a7-4533-5be4-beda-a7c29f43bffd:dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

def SimpleExcursionConfiguration
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) : Prop :=
  ∀ᵐ w ∂P, ∃ A : Set (NNReal × ExcursionMarkV2),
    A.Countable ∧ (∀ a ∈ A, 0 < a.1 ∧ (a.1 : WithTop NNReal) < life w ∧
      excursionLifetimeV2 a.2 ≠ ⊤) ∧
    (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
    config w = Measure.sum (fun a : A => Measure.dirac a.val) ∧
    (∀ H δ : NNReal, (H : WithTop NNReal) < life w → 0 < δ →
      {a ∈ A | a.1 ≤ H ∧ (δ : WithTop NNReal) ≤ excursionLifetimeV2 a.2}.Finite)


