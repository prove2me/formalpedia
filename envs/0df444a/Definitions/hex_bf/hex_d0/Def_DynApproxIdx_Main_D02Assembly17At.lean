-- Prove2me | Definitions.hex_bf.hex_d0.Def_DynApproxIdx_Main_D02Assembly17At
-- name    : DynApproxIdx_Main_D02Assembly17At
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T10:58:39.531241+00:00
-- url     : https://prove2.me/theorems/bfd06f03-18ac-535d-a351-46d15005be0a
-- title:
--   Closing run contracts at the cell parameter of record, with the corrected word width
-- statement:
--   **Definition.** The closing run contracts of the fixed-scale machine at the cell parameter of record, at the **corrected** word width.
--
--   `FinalHandlerRuns17 C₀ ops updates queries k s σ` is the conjunction of `EditSupport` and `QuerySupport` at $(c,e) = (2,3)$, constant `K₁₇(C_0)`, on the whole coin space, against the assembly image `finalUniformImage17` — with one `ops` shared by both branches.
--
--   `FinalPerScaleHandlerRunResidual17At d₀ C₀` then says: there are global programs `updates`, `queries` such that for every restricted workload and every width $w$ with
--   $$w \;\ge\; \mathrm{handlerWidth}(d_0)\cdot\lceil \log_2 (s + \mathrm{maxLen} + \mathrm{maxWord} + 3)\rceil$$
--   there is an alternating schedule `ops` satisfying the two contracts. `UniformFinalPerScaleHandlerRunResidual17At` quantifies over the error exponent and the constants.
--
--   **Why `handlerWidth`.** `native_fallback_fits` needs `fallbackWidth ≤ d`, and `fallbackWidth = 376` while `recommendedD 0 = 200`; a dispatcher-only width therefore does not suffice. The width function used here is the maximum of the two, and the width premise is stated at it so that the residual is actually satisfiable at the widths the interface can supply.
--
--   **Role.** This is the premise of the closing reduction: `UniformSupport` follows from `UniformFinalPerScaleHandlerRunResidual17At` alone, with all constants, arithmetic and the image already provided.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the two per-scale run contracts of the fixed-scale machine, extending DynApproxIdx_Main_ActualBodies17 (aff26d53-ba21-54f7-b3ad-336b445fab59) and DynApproxIdx_Main_GrowthBudget17 (5ac56010-d716-551d-b023-ee0ca6f52858).

import Definitions.hex_af.hex_f2.Def_DynApproxIdx_Main_ActualBodies17

set_option autoImplicit false

/-! D02 run contracts at E17 and the corrected handler width.  Definitions only. -/

namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks FixedScaleInterface

/-- The edit and query contracts share programs, schedule and enlarged-budget image. -/
def FinalHandlerRuns17 (C₀ : ℕ) (ops : ℕ → FragmentPass)
    (updates queries : ℕ → Program) {w : ℕ} (k s : ℕ) (σ : List Op) : Prop :=
  EditSupport 2 3 0 1 updates queries (countingK17 C₀) k s σ Set.univ
    (finalUniformImage17 w k s σ ops) ∧
  QuerySupport 2 3 0 1 updates queries (countingK17 C₀) k s σ Set.univ
    (finalUniformImage17 w k s σ ops)

end DynApproxIdx.Main.Wave17Counting

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks FixedScaleInterface Wave16Edit Wave17Counting

/-- Global programs; the schedule is chosen inside each workload/width and shared by both runs. -/
def FinalPerScaleHandlerRunResidual17At (d₀ C₀ : ℕ) : Prop :=
  ∃ (updates queries : ℕ → Program),
    ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
      ∀ w : ℕ, handlerWidth d₀ * Nat.clog 2
        (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ∃ ops : ℕ → FragmentPass,
        (∀ j, NativeParseInfo.kind (ops j) =
          if j % 2 = 0 then .runs else .pairs) ∧
        FinalHandlerRuns17 C₀ ops updates queries k s σ (w := w)

def UniformFinalPerScaleHandlerRunResidual17At : Prop :=
  ∀ b : ℝ, 0 < b → ∀ (d₀ C₀ : ℕ), 0 < C₀ →
    FinalPerScaleHandlerRunResidual17At d₀ C₀

end DynApproxIdx.Main.Wave18Edit


