-- Prove2me | Definitions.hex_94.hex_5d.Def_DynApproxIdx_Main_D02Assembly18At
-- name    : DynApproxIdx_Main_D02Assembly18At
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:54:22.673435+00:00
-- url     : https://prove2.me/theorems/945d422f-f731-58f2-83ad-d79675478ddb
-- title:
--   Assembly contracts at exponent four and $K = \max(C_0,10^{24})$
-- statement:
--   The two run contracts (edit and residual query) of the fixed-scale machine at exponent four and the corrected counting constant, together with the image they are stated at (`finalUniformImage18`, definitionally the published `finalUniformImage17`) and the residual that the closed reduction consumes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; counting constant corrected by the machine-checked clock audit of the published directory charge.

import Definitions.hex_bf.hex_d0.Def_DynApproxIdx_Main_D02Assembly17At
import Definitions.hex_44.hex_fa.Def_DynApproxIdx_Main_GrowthBudget18

set_option autoImplicit false

/-! D02 run contracts at the corrected clock exponent `e = 4` and the counting
constant `K = max C₀ 10^24`, with the corrected handler width.

The only differences from `Def_DynApproxIdx_Main_D02Assembly17At` are the
exponent `3 → 4` and `countingK17 → countingK18` in the two run contracts.  The
image is unchanged: `growthBudget17` carries no `K`, so `finalUniformImage18`
is `finalUniformImage17` definitionally.  Definitions only. -/

namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks FixedScaleInterface
open FixedScaleController (arenaSize levels)
open Wave12Counting (scaleBound windowBound initialCells)
open Wave12Edit (historyRoomBudget)

/-- The assembly image at the 18 definitions.  The cell allowance is
`growthBudget18`, which is `growthBudget17`; the definition is unfolded here so
that the published object names its own budget. -/
def finalUniformImage18 (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    (ℕ → BitVec w) → NativeDirectFixedScaleInvariant.Image w :=
  Wave14Counting.reachableUniformImage w (scaleBound k s σ) (windowBound k σ)
    (growthBudget18 0 1 k s σ)
    (Wave12Edit.historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 s ops

lemma finalUniformImage18_eq (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    finalUniformImage18 w k s σ ops = finalUniformImage17 w k s σ ops := rfl

/-- The edit and query contracts at exponent four and `K = max C₀ 10^24` share
programs, schedule and image. -/
def FinalHandlerRuns18 (C₀ : ℕ) (ops : ℕ → FragmentPass)
    (updates queries : ℕ → Program) {w : ℕ} (k s : ℕ) (σ : List Op) : Prop :=
  EditSupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ
    (finalUniformImage18 w k s σ ops) ∧
  QuerySupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ
    (finalUniformImage18 w k s σ ops)

end DynApproxIdx.Main.Wave17Counting

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks FixedScaleInterface Wave16Edit Wave17Counting

/-- Global programs; the schedule is chosen inside each workload/width and
shared by both runs. -/
def FinalPerScaleHandlerRunResidual18At (d₀ C₀ : ℕ) : Prop :=
  ∃ (updates queries : ℕ → Program),
    ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
      ∀ w : ℕ, handlerWidth d₀ * Nat.clog 2
        (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ∃ ops : ℕ → FragmentPass,
        (∀ j, NativeParseInfo.kind (ops j) =
          if j % 2 = 0 then .runs else .pairs) ∧
        FinalHandlerRuns18 C₀ ops updates queries k s σ (w := w)

def UniformFinalPerScaleHandlerRunResidual18At : Prop :=
  ∀ b : ℝ, 0 < b → ∀ (d₀ C₀ : ℕ), 0 < C₀ →
    FinalPerScaleHandlerRunResidual18At d₀ C₀

end DynApproxIdx.Main.Wave18Edit


