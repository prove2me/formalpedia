-- Prove2me | Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
-- name    : StrictTailRegeneration
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-02T12:47:49.650382+00:00
-- url     : https://prove2.me/theorems/f8fd0a9e-d8cc-5c12-ab34-769a109bc382
-- title:
--   StrictTailRegeneration
-- statement:
--   Automatically extracted helper definition StrictTailRegeneration from oversized parent candidate dd7399f0f0935d3f9b54d850978da3cf11039de894fb60102c0c9ca124b9d9c5.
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

def StrictTailRegeneration
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (term : Omega → Option ExcursionMarkV2)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) : Prop :=
  let actual : Omega → WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    fun w => (life w, term w, config w)
  let prior (s : NNReal) (w : Omega) :=
    (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
  let tail (s : NNReal) (w : Omega) :
      WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) :=
    (if life w = ⊤ then ⊤ else ((life w).untopD 0-s : NNReal), term w,
      ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
        (fun a => (a.1-s,a.2)))
  ∀ (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2)))
    (B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2))),
    MeasurableSet A → MeasurableSet B →
    P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A ∧ tail s w ∈ B} =
      P {w | (s : WithTop NNReal) < life w ∧ prior s w ∈ A} *
        P {w | actual w ∈ B}


