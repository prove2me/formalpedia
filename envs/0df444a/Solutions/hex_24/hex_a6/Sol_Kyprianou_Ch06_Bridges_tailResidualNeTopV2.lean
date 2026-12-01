-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailResidualNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:56:44.618971+00:00
-- url     : https://prove2.me/submissions/2f9d32e6-28b4-4237-9052-6ab67c052543

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} (life : Omega → WithTop NNReal) (s : NNReal) (w : Omega)
    (hfin : life w ≠ ⊤) :
    (if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) ≠ ⊤ := by
  have h : (if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)) = ((((life w).untopD 0 - s : NNReal) : WithTop NNReal)) := by
    simp [hfin]
  rw [h]
  exact WithTop.coe_ne_top
