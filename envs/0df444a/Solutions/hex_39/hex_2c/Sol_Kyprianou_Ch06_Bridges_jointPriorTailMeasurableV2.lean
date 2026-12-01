-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.jointPriorTailMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:39:56.360163+00:00
-- url     : https://prove2.me/submissions/a869dc72-880a-48f2-98b1-48455eec96b1

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_19.hex_19.Thm_Kyprianou_Ch06_Bridges_priorConfigComposeMeasurableV2
import Theorems.hex_0f.hex_a9.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeCompMeasurableV2
import Theorems.hex_79.hex_6c.Thm_Kyprianou_Ch06_Bridges_tailConfigComposeMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => ((config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s},
      ((if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))))) := by
  have hP : Measurable (fun w : Omega =>
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) :=
    Kyprianou.Ch06.Bridges.priorConfigComposeMeasurableV2 config hConfig s
  have hR : Measurable (fun w : Omega =>
      (if life w = ⊤ then (⊤ : WithTop NNReal) else
        (((life w).untopD 0 - s : NNReal) : WithTop NNReal))) :=
    Kyprianou.Ch06.Bridges.tailRemainingLifeCompMeasurableV2 life hLife s
  have hC : Measurable (fun w : Omega =>
      ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
        (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2))) :=
    Kyprianou.Ch06.Bridges.tailConfigComposeMeasurableV2 config hConfig s
  have hT : Measurable (fun w : Omega =>
      ((if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)),
        term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)))) :=
    hR.prodMk (hTerm.prodMk hC)
  exact hP.prodMk hT
