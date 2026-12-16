-- Prove2me | Definitions.hex_01.hex_55.Def_DynApproxIdx_Main_D02Assembly21At
-- name    : DynApproxIdx_Main_D02Assembly21At
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-16T15:08:08.284111+00:00
-- url     : https://prove2.me/theorems/0155f601-a5da-5b1f-be3c-08bd9e28fb9b
-- title:
--   Assembly contracts at the repaired E21 certificate (exponent four, $K=\max(C_0,10^{24})$)
-- statement:
--   The image, the two run contracts and the residual of the fixed-scale machine stated at the repaired E21 certificate's pinned image: `FinalHandlerRuns21`, `FinalPerScaleHandlerRunResidual21At`, `UniformFinalPerScaleHandlerRunResidual21At`, definitionally the E20 objects.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; the E21 certificate is the repaired E19/P20 certificate (the empty-history Live conjunct of the E19 certificate is false at the one-operation probe, see the machine-checked audit).

import Mathlib
import Definitions.hex_de.hex_de.Def_DynApproxIdx_Main_D02Assembly20At

set_option autoImplicit false

/-!
# D02 at the pinned image — the E21 definition layer

The E21 repair of the refuted E19/E20 body certificate (`results/FINDING-27.md`) changes
only the edit-body certificate (`Definitions.Def_DynApproxIdx_Main_ActualBodies21`): its
first branch drops the pre-edit `Live` conjunct.  The run contracts, the pinned image
`Wave25Pin.pinnedFinalUniformImage20`, the schedules and the residuals are unchanged from
the accepted E20 layer `Definitions.Def_DynApproxIdx_Main_D02Assembly20At`.

This module names the E21 objects as definitional aliases of the E20 ones:

* `FinalHandlerRuns21 C₀ ops updates queries k s σ` is `Wave25Pin.FinalHandlerRuns20`
  (the edit and query contracts at `c = 2`, `e = 4`, `levels = 0`, `power = 1`,
  `K = countingK18 C₀` against the pinned image);
* `FinalPerScaleHandlerRunResidual21At d₀ C₀` is
  `Wave25Pin.FinalPerScaleHandlerRunResidual20At d₀ C₀`;
* `UniformFinalPerScaleHandlerRunResidual21At` is
  `Wave25Pin.UniformFinalPerScaleHandlerRunResidual20At`.

All three are definitionally equal to their E20 counterparts, so the accepted E20 closing
reduction applies verbatim.  Definitions only; no inhabitant is claimed.
-/

namespace DynApproxIdx.Main.Wave28Repair

open DynBrooks
open DynApproxIdx.Main.Wave25Pin

/-- The edit and query contracts at exponent four and `K = countingK18 C₀`, at the pinned
image.  Definitionally `Wave25Pin.FinalHandlerRuns20`. -/
def FinalHandlerRuns21 (C₀ : ℕ) (ops : ℕ → FragmentPass) (updates queries : ℕ → Program)
    {w : ℕ} (k s : ℕ) (σ : List Op) : Prop :=
  Wave25Pin.FinalHandlerRuns20 C₀ ops updates queries k s σ (w := w)

/-- Definitional unfolding of `FinalHandlerRuns21`. -/
theorem FinalHandlerRuns21_eq (C₀ : ℕ) (ops : ℕ → FragmentPass)
    (updates queries : ℕ → Program) {w : ℕ} (k s : ℕ) (σ : List Op) :
    FinalHandlerRuns21 C₀ ops updates queries k s σ (w := w) =
      Wave25Pin.FinalHandlerRuns20 C₀ ops updates queries k s σ (w := w) := rfl

/-- Global programs; the schedule is chosen inside each workload/width and shared by both
runs.  Definitionally `Wave25Pin.FinalPerScaleHandlerRunResidual20At`. -/
def FinalPerScaleHandlerRunResidual21At (d₀ C₀ : ℕ) : Prop :=
  Wave25Pin.FinalPerScaleHandlerRunResidual20At d₀ C₀

/-- Uniformity in the residual parameter `b` of the mission target.  Definitionally
`Wave25Pin.UniformFinalPerScaleHandlerRunResidual20At`. -/
def UniformFinalPerScaleHandlerRunResidual21At : Prop :=
  Wave25Pin.UniformFinalPerScaleHandlerRunResidual20At

/-- The E21 uniform residual is the E20 one (definitional equality). -/
theorem UniformFinalPerScaleHandlerRunResidual21At_iff :
    UniformFinalPerScaleHandlerRunResidual21At ↔
      Wave25Pin.UniformFinalPerScaleHandlerRunResidual20At :=
  Iff.rfl

end DynApproxIdx.Main.Wave28Repair


