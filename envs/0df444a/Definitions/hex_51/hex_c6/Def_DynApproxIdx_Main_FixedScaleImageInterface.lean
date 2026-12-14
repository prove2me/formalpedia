-- Prove2me | Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface
-- name    : DynApproxIdx_Main_FixedScaleImageInterface
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T02:10:45.180794+00:00
-- url     : https://prove2.me/theorems/51c622d9-2336-5601-a258-114f962e4512
-- title:
--   Image-level support interface for the fixed-scale machine
-- statement:
--   **Definition.** For the fixed-scale machine the closing argument needs five predicates, gathered here in one namespace:
--
--   * `GoodEvent(w,s,b,good)` — the set `good` of coin sequences carries all but an `s^{-b}` fraction of the probability.
--   * `PersistentImage(levels,power,k,s,w,image)` — the image is stable under every counter change that respects the frame, and it holds in every initialized state at the start of the machine.
--   * `DispatchSupport` — every state carrying the invariant occupies at most `space` cells once the dispatcher's own overhead is added.
--   * `EditSupport` and `QuerySupport` — the edit branch (for a non-query operation) and the residual-query branch (for a query whose pattern is not answered directly) are single `RunHandler`s at the exact space and time budget the mission's `Operations` structure asks for, with no fallback-allocation hypothesis.
--   * `ScaleArithmetic` and `ScaleSupport` bundle the three arithmetic conjuncts at one scale and the existence of one event, one image and the three branches; `UniformResidual` is the per-scale residual left after the constants and all space arithmetic are fixed.
--
--   **Role.** These are the image-level vocabulary of the final close: the mission target `UniformSupport` is reduced to `UniformResidual` by pure interface manipulation, so every remaining obligation is one of `GoodEvent`, `PersistentImage`, `DispatchSupport`, `EditSupport`, `QuerySupport` at a fixed scale. Definitions only — no handler, image or arithmetic fact is asserted here.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf; the five obligations of the fixed-scale dispatcher interface.

import Definitions.hex_f1.hex_5a.Def_DynApproxIdx_Main_NativeFixedScaleHandlers

/-!
The image-level support interface for the fixed-scale machine: one probability
event, one persistent image predicate, and the three operation branches that the
mission's `Operations` structure asks for.  Definitions only.
-/

namespace DynApproxIdx.Main.FixedScaleInterface

open DynBrooks
open FixedScaleController (Initialized observe)
open FixedScaleDispatch (machine startPc endPc charge overhead widthD)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open NativeFixedScaleHandlers (Operations)

/-- Default exponent for the concrete closing interface. -/
def exponent : ℕ := 0

/-- The constant the closing interface can always use. -/
def recommendedK (C₀ : ℕ) : ℝ :=
  max (C₀ : ℝ) (max 4 (overhead + 4 : ℝ))

/-- The word width the closing interface can always use. -/
def recommendedD (d₀ : ℕ) : ℕ := max d₀ (8 * (widthD + 1))

/-- The exact probability requirement, isolated from both handlers. -/
def GoodEvent (w s : ℕ) (b : ℝ) (good : Set (ℕ → BitVec w)) : Prop :=
  coinMeasure w goodᶜ ≤ ENNReal.ofReal ((s : ℝ) ^ (-b))

/-- Stability and initialization are facts about the image alone. -/
def PersistentImage (levels power k s w : ℕ)
    (image : (ℕ → BitVec w) → Image w) : Prop :=
  (∀ η, Stable (image η)) ∧
    (∀ η z, Initialized levels power k s (observe (initConfig w [k, s]))
      (observe z) → z.coinPos = 0 → image η [] [] 0 z.mem)

/-- Dispatcher space, for every state carrying the selected invariant. -/
def DispatchSupport (levels power : ℕ) {w : ℕ} (k _s : ℕ) (σ : List Op)
    (space : ℝ) (image : (ℕ → BitVec w) → Image w) : Prop :=
  ∀ η i o v, σ[i]? = some o →
    Invariant (image η) σ k (startPc levels power) i v →
    LeReal (usedCells v + overhead) space

/-- The edit branch at a fixed scale.  Its conclusion is literally the
`RunHandler` required by `NativeFixedScaleHandlers.Operations`; in particular,
there is no fallback-allocation hypothesis. -/
def EditSupport (c : ℝ) (e levels power : ℕ) (updates queries : ℕ → Program)
    (K : ℝ) {w : ℕ} (k s : ℕ) (σ : List Op)
    (good : Set (ℕ → BitVec w)) (image : (ℕ → BitVec w) → Image w) : Prop :=
  let R := machine levels power updates queries
  let entry := startPc levels power
  let upd := endPc entry
  let hard := upd + (updates upd).length
  let L := Real.logb 2 s
  let F := c ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := K * s * F * L ^ e
  ∀ η i o v, σ[i]? = some o → Invariant (image η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      RunHandler R η (Invariant (image η) σ k entry) i k (textAt σ i) o
        space (K * (F + queryCharge k σ i) * L ^ e -
          (overhead + 4 * charge k (textAt σ i).length o : ℝ)) (η ∈ good) u

/-- The residual-query branch at a fixed scale.  No direct-query case occurs
in this interface. -/
def QuerySupport (c : ℝ) (e levels power : ℕ) (updates queries : ℕ → Program)
    (K : ℝ) {w : ℕ} (k s : ℕ) (σ : List Op)
    (good : Set (ℕ → BitVec w)) (image : (ℕ → BitVec w) → Image w) : Prop :=
  let R := machine levels power updates queries
  let entry := startPc levels power
  let upd := endPc entry
  let hard := upd + (updates upd).length
  let L := Real.logb 2 s
  let F := c ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := K * s * F * L ^ e
  ∀ η i o v, σ[i]? = some o → Invariant (image η) σ k entry i v →
    ∀ κ pat, o = .qry κ pat →
      directCount k (textAt σ i).length pat.length κ = none → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      RunHandler R η (Invariant (image η) σ k entry) i k (textAt σ i) o
        space (K * (F + queryCharge k σ i) * L ^ e -
          (overhead + 4 * charge k (textAt σ i).length o : ℝ)) (η ∈ good) u

/-- The three arithmetic conjuncts at one scale. -/
def ScaleArithmetic (c : ℝ) (e : ℕ) (C₀ : ℕ) (K : ℝ)
    (k s : ℕ) : Prop :=
  let L := Real.logb 2 s
  let F := c ^ k * L ^ k / (Nat.factorial k : ℝ)
  (C₀ : ℝ) * s ≤ K * s * F * L ^ e ∧
    4 ≤ K * L ^ e ∧ (overhead + 4 : ℝ) ≤ (K * L ^ e) * F

/-- Everything still requiring a construction after constants and arithmetic
have been fixed. -/
def ScaleSupport (c : ℝ) (e : ℕ) (b : ℝ) (levels power : ℕ)
    (updates queries : ℕ → Program) (K : ℝ) {w : ℕ}
    (k s : ℕ) (σ : List Op) : Prop :=
  ∃ (good : Set (ℕ → BitVec w)) (image : (ℕ → BitVec w) → Image w),
    GoodEvent w s b good ∧ PersistentImage levels power k s w image ∧
    DispatchSupport levels power k s σ
      (K * s * (c ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ)) *
        (Real.logb 2 s) ^ e) image ∧
    EditSupport c e levels power updates queries K k s σ good image ∧
    QuerySupport c e levels power updates queries K k s σ good image

/-- The sole premise of the closing adapter: for each error exponent, choose
levels and programs and establish the event/image and the three per-scale
operation branches.  Constants and all space arithmetic are already supplied. -/
def UniformResidual : Prop :=
  ∀ b : ℝ, 0 < b → ∃ levels power : ℕ, ∀ (d₀ C₀ : ℕ), 0 < C₀ →
    ∃ (updates queries : ℕ → Program),
      ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
        ∀ w : ℕ, recommendedD d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w →
        ScaleSupport (w := w) 2 exponent b levels power updates queries
          (recommendedK C₀) k s σ

end DynApproxIdx.Main.FixedScaleInterface


