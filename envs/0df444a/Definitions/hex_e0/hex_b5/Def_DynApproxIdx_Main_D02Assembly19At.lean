-- Prove2me | Definitions.hex_e0.hex_b5.Def_DynApproxIdx_Main_D02Assembly19At
-- name    : DynApproxIdx_Main_D02Assembly19At
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T15:46:18.095537+00:00
-- url     : https://prove2.me/theorems/e0b59f0b-e89f-569b-b67a-607a0ac4f73d
-- title:
--   Assembly contracts at the repaired E19 layer (exponent four, $K=\max(C_0,10^{24})$)
-- statement:
--   The image, the two run contracts and the residual of the fixed-scale machine at exponent four and $K=\max(C_0,10^{24})$, at the repaired E19 layer: `finalUniformImage19`, `FinalHandlerRuns19`, `FinalPerScaleHandlerRunResidual19At`, `UniformFinalPerScaleHandlerRunResidual19At`. Definitionally the accepted E18 layer (the repair lives in the body certificate), so the closing reduction transfers unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; constants and field shapes from the machine-checked clock and budget audits (waves 21-24).

import Definitions.hex_94.hex_5d.Def_DynApproxIdx_Main_D02Assembly18At
import Definitions.hex_44.hex_fa.Def_DynApproxIdx_Main_GrowthBudget18

set_option autoImplicit false

/-!
# D02 run contracts at the repaired directory reserve (the E19 layer)

Wave 24's definition layer.  This file is the `D02Assembly18At` companion of the
repaired edit certificate `ActualBodiesAt19` (in
`Def_DynApproxIdx_Main_ActualBodies19`): the assembly image, the budget
expressions the repaired reserve is stated against, and the residual at
`c = 2`, `e = 4`, `levels = 0`, `power = 1`, `K = countingK18 C₀`.

Nothing here changes the run contracts of wave 23: `EditSupport 2 4 0 1` and
`QuerySupport 2 4 0 1` at `countingK18 C₀` on `Set.univ` against the same image
are one and the same statement as at 18 (`finalUniformImage19` is
`finalUniformImage18` is `finalUniformImage17`, definitionally).  What is new is
that the two **budgets** the repaired reserve is stated against are named here,
so that the reserve of `ActualBodies19` is a statement about published objects
rather than about an expression copied into every file.

The two budget shapes are the ones `FixedScaleImageInterface.EditSupport`
already uses, with `c = 2`:

* `spaceBudget K e k s = K * s * F * L^e` (`F = 2^k L^k / k!`, `L = logb 2 s`);
* `clockBudget K e k s = K * F * L^e` — the same without the sequence factor `s`.

`spaceBudget K 4 k s` is therefore *the* `space` of `EditSupport 2 4 0 1` at
`countingK18 C₀`, and `clockBudget K 4 k s` is its clock coefficient.

Namespace note: this layer is the wave-24 E19 layer.  It is **not** the wave-19
local material of `.ultramath/smxn31nnk/m2/` (`FirstActualBodiesAt19`,
`NonemptyActualBodiesAt19`, which are certificates at the *pinned* E17 image);
none of those declarations are imported here and none of their names is
redeclared.

Definitions only; no execution and no resource bound is asserted.
-/

namespace DynApproxIdx.Main

open DynBrooks
open FixedScaleInterface
open Wave12Counting (scaleBound windowBound)
open Wave12Edit (historyRoomBudget)
open Wave16Edit (handlerWidth)
open Wave17Counting (countingK18 growthBudget17)

namespace Wave24Edit

/-- The per-order factor `F = 2^k L^k / k!` at `c = 2`, `L = logb 2 s`. -/
noncomputable def layerF (k s : ℕ) : ℝ :=
  (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)

/-- The cell budget `K * s * F * L^e`: the `space` of
`FixedScaleImageInterface.EditSupport 2 e levels power`. -/
noncomputable def spaceBudget (K : ℝ) (e k s : ℕ) : ℝ :=
  K * (s : ℝ) * layerF k s * (Real.logb 2 s) ^ e

/-- The step budget `K * F * L^e`: the clock coefficient of
`FixedScaleImageInterface.EditSupport 2 e levels power`, without the sequence
factor `s`.  A step limit is compared with this, a cell allowance with
`spaceBudget`. -/
noncomputable def clockBudget (K : ℝ) (e k s : ℕ) : ℝ :=
  K * layerF k s * (Real.logb 2 s) ^ e

lemma layerF_def (k s : ℕ) :
    layerF k s = (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := rfl

/-- `spaceBudget` in the exact shape `EditSupport` writes it. -/
lemma spaceBudget_explicit (K : ℝ) (e k s : ℕ) :
    spaceBudget K e k s =
      K * (s : ℝ) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ e := rfl

/-- `clockBudget` in the exact shape the residual clock of `EditSupport`
writes it. -/
lemma clockBudget_explicit (K : ℝ) (e k s : ℕ) :
    clockBudget K e k s =
      K * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ e := rfl

/-- The assembly image at the 19 definitions.  The cell allowance is
`growthBudget17` (no `K` occurs in it), so this is `finalUniformImage18` and
`finalUniformImage17`; the definition is unfolded here so that the published
object names its own budget. -/
def finalUniformImage19 (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    (ℕ → BitVec w) → NativeDirectFixedScaleInvariant.Image w :=
  Wave14Counting.reachableUniformImage w (scaleBound k s σ) (windowBound k σ)
    (Wave17Counting.growthBudget17 0 1 k s σ)
    (Wave12Edit.historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 s ops

lemma finalUniformImage19_eq (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    finalUniformImage19 w k s σ ops = Wave17Counting.finalUniformImage17 w k s σ ops :=
  rfl

lemma finalUniformImage19_eq18 (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    finalUniformImage19 w k s σ ops = Wave17Counting.finalUniformImage18 w k s σ ops :=
  rfl

/-- The edit and query contracts at exponent four and `K = max C₀ 10^24` share
programs, schedule and image.  Same statement as `FinalHandlerRuns18`. -/
def FinalHandlerRuns19 (C₀ : ℕ) (ops : ℕ → FragmentPass)
    (updates queries : ℕ → Program) {w : ℕ} (k s : ℕ) (σ : List Op) : Prop :=
  EditSupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ
    (finalUniformImage19 w k s σ ops) ∧
  QuerySupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ
    (finalUniformImage19 w k s σ ops)

/-- Global programs; the schedule is chosen inside each workload/width and
shared by both runs. -/
def FinalPerScaleHandlerRunResidual19At (d₀ C₀ : ℕ) : Prop :=
  ∃ (updates queries : ℕ → Program),
    ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
      ∀ w : ℕ, handlerWidth d₀ * Nat.clog 2
        (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ∃ ops : ℕ → FragmentPass,
        (∀ j, NativeParseInfo.kind (ops j) =
          if j % 2 = 0 then .runs else .pairs) ∧
        FinalHandlerRuns19 C₀ ops updates queries k s σ (w := w)

/-- Uniformity in the residual parameter `b` of the mission target: the whole
residual holds at every `b > 0`, every width parameter `d₀` and every `C₀ > 0`. -/
def UniformFinalPerScaleHandlerRunResidual19At : Prop :=
  ∀ b : ℝ, 0 < b → ∀ (d₀ C₀ : ℕ), 0 < C₀ →
    FinalPerScaleHandlerRunResidual19At d₀ C₀

end Wave24Edit

end DynApproxIdx.Main


