-- Prove2me | Definitions.hex_de.hex_de.Def_DynApproxIdx_Main_D02Assembly20At
-- name    : DynApproxIdx_Main_D02Assembly20At
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T17:14:06.665797+00:00
-- url     : https://prove2.me/theorems/dede612d-e234-5c49-8566-360274c766be
-- title:
--   Assembly contracts at the arena-pinned image (E20 layer, exponent four, $K=\max(C_0,10^{24})$)
-- statement:
--   The image, the two run contracts and the residual of the fixed-scale machine at the arena-pinned image: `ArenaPin U image = image ∧ (mem (header+7)).toNat = U`, `pinnedFinalUniformImage20`, `FinalHandlerRuns20`, both residuals, and the admissibility lemmas (stability of the pin, the pin at the initialized configuration, monotonicity of dispatch support, and the frame facts that carry the pin through a handoff and a completed run).  The pin is what every inhabitant of the edit-body certificate entails, so this is the image the body construction can be stated against.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; field shapes from the machine-checked budget audits of waves 21-26 (the body certificate entails the arena word, so the residual is stated at the pinned image).

import Mathlib
import Definitions.hex_e0.hex_b5.Def_DynApproxIdx_Main_D02Assembly19At

set_option autoImplicit false

/-!
# D02 at the pinned image — the E20 definition layer

Wave 25 (`results/FINDING-26.md`) machine-checked that every inhabitant of the E19 body
certificate entails the arena pin `(v.mem (header + 7)).toNat = arenaSize 0 1 s`
(`pin_of_actualBodies19`), because the certificate's `Live` conjunct carries
`Live.cursor : mem (header + 7) = U` and both certificate branches ask for
`Live (cap (scaleBound k s σ)) (arenaSize 0 1 s) …`; while the assembly image
`finalUniformImage19` only *existentially* quantifies that word.  So the bodies live at a
pinned image and the residual has to be stated there.

This module is the definition layer of that repair, the E20 layer.  It contains

* the pin `ArenaPin U image` as a **conjunct** of the image and the 20 image
  `pinnedFinalUniformImage20` (the E19 image with the arena word pinned, `rfl`-equal to
  wave 25's `pinnedFinalUniformImage19` / wave 19's `pinnedFinalUniformImage17`);
* the two assembly predicates `FinalHandlerRuns20`, `FinalPerScaleHandlerRunResidual20At`
  and the uniform residual `UniformFinalPerScaleHandlerRunResidual20At` — the E19
  definitions with only the image changed;
* the **admissibility lemmas** every user of this layer needs, for an *arbitrary* image
  family where possible:
  - `arenaPin_stable`: the pin survives every memory change `Stable` allows (`header + 7 =
    135` is a high cell and `≠ header + 2 = 130`);
  - `pin_of_initialized` and `persistentImage_arenaPin`: the pin is **free at
    initialization** (`headerWords` writes `arenaSize levels power s` into cell
    `header + 7`), so pinning costs `PersistentImage` nothing;
  - `dispatchSupport_mono`: `DispatchSupport` is antitone in the image, with no stability
    hypothesis, so pinning *weakens* the dispatcher obligation;
  - `editSupport_arenaPin` / `querySupport_arenaPin`: the two run contracts.  These are
    **not** antitone in the image — `RunHandler` has the post-state invariant `I (i+1) d` in
    a positive position and `EditSupport` carries no cross-state image transfer — so the
    pinned contract follows from the unpinned one only together with the frame fact
    `RunKeepsArena` (the compiled machine leaves cell `header + 7` alone);
    `post_pin_of_runHandler_arenaPin` is the machine-checked reason the frame fact cannot be
    dropped (the pinned contract *entails* that the body's own run keeps the cell), and
    `handoff_keeps_arena` shows the handoff half of it is free (`feed` only changes `input`
    and `Result`'s own frame conjunct covers every cell `≥ 128` except `header + 2`).

Definitions and lemmas only; no execution and no resource bound is asserted.
-/

namespace DynApproxIdx.Main.Wave25Pin

open DynBrooks
open DynApproxIdx.Main.Wave24Edit
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.FixedScaleController (header arenaSize headerWords Initialized observe)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead Result)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeAssembleFixedScale (RunHandler)
open DynApproxIdx.Main.Wave16Edit (handlerWidth)
open DynApproxIdx.Main.Wave17Counting (countingK18)

/-! ## 1. The pin and the 20 image -/

/-- `image` conjoined with the value of the arena word.  Cell `header + 7 = 135` is a high
cell, so this only ever *removes* states from the image. -/
def ArenaPin {w : ℕ} (U : ℕ) (image : Image w) : Image w :=
  fun es ts coins m => image es ts coins m ∧ (m (header + 7)).toNat = U

theorem arenaPin_sub {w U : ℕ} {image : Image w} :
    ∀ es ts coins m, ArenaPin U image es ts coins m → image es ts coins m :=
  fun _ _ _ _ h => h.1

theorem arenaPin_pin {w U : ℕ} {image : Image w} {es : List Op} {ts : List ℕ} {coins : ℕ}
    {m : ℕ → BitVec w} (h : ArenaPin U image es ts coins m) : (m (header + 7)).toNat = U := h.2

/-- The pin is preserved by every memory change `Stable` allows: the frame fixes every cell
`≥ 128` except `header + 2 = 130`, and `header + 7 = 135`. -/
theorem arenaPin_stable {w U : ℕ} {image : Image w} (h : Stable image) :
    Stable (ArenaPin U image) := by
  intro es ts coins a b ha hframe
  have hb : b (header + 7) = a (header + 7) :=
    hframe (header + 7) (by norm_num [header]) (by norm_num [header])
  exact ⟨h es ts coins a b ha.1 hframe, by rw [hb]; exact ha.2⟩

/-- **The 20 image**: the E19 image with the arena word pinned at the value the E19
certificate's `Live.cursor` forces. -/
def pinnedFinalUniformImage20 (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) :
    (ℕ → BitVec w) → Image w :=
  fun _η => ArenaPin (arenaSize 0 1 s) (finalUniformImage19 w k s σ ops _η)

/-- The unfolding of the 20 image. -/
theorem pinnedFinalUniformImage20_iff (w k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass)
    (η : ℕ → BitVec w) :
    pinnedFinalUniformImage20 w k s σ ops η =
      fun es ts coins m => finalUniformImage19 w k s σ ops η es ts coins m ∧
        (m (header + 7)).toNat = arenaSize 0 1 s := rfl

/-- At the 20 image the pin is a conjunct, so an invariant state carries the arena word. -/
theorem pin_of_pinned_invariant {w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    {η : ℕ → BitVec w} {entry i : ℕ} {v : Config w}
    (h : Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry i v) :
    (v.mem (header + 7)).toNat = arenaSize 0 1 s := h.2.2.2.2

/-- The 19 invariant follows from the 20 one by projection: the 20 layer only removes states. -/
theorem invariant_of_pinnedInvariant {w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    {η : ℕ → BitVec w} {entry i : ℕ} {v : Config w}
    (h : Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry i v) :
    Invariant (finalUniformImage19 w k s σ ops η) σ k entry i v :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Inhabitation transfer: any state of the unpinned 19 image whose arena word happens to be
`arenaSize 0 1 s` is a state of the 20 image. -/
theorem pinned_of_image_and_pin {w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    {η : ℕ → BitVec w} {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : finalUniformImage19 w k s σ ops η es ts coins m)
    (hpin : (m (header + 7)).toNat = arenaSize 0 1 s) :
    pinnedFinalUniformImage20 w k s σ ops η es ts coins m :=
  ⟨h, hpin⟩

/-! ## 2. The pin is free at initialization and costs `PersistentImage` nothing -/

/-- `headerWords` writes the arena size into cell `header + 7`. -/
theorem headerWords_arena (b power k s : ℕ) :
    (headerWords b power k s)[7]! = arenaSize b power s := by
  simp [headerWords]

/-- **The initialization clause of the pin, for free**: `Initialized` already says the header
holds `arenaSize levels power s` in cell `header + 7`.  This is what makes the pin a legal
invariant conjunct rather than a new obligation. -/
theorem pin_of_initialized {w levels power k s : ℕ} {z : Config w}
    (h : Initialized levels power k s (observe (initConfig w [k, s])) (observe z)) :
    (z.mem (header + 7)).toNat = arenaSize levels power s := by
  have h7 := h.2.2.1 (⟨7, by norm_num⟩ : Fin 13)
  rw [headerWords_arena] at h7
  simpa [observe] using h7

/-- **Pinning costs `PersistentImage` nothing**, at any `(levels, power)` and any image whose
pin value is the corresponding `arenaSize`: stability raises the pin (`arenaPin_stable`),
initialization reads it off the header (`pin_of_initialized`). -/
theorem persistentImage_arenaPin {w levels power k s : ℕ}
    {image : (ℕ → BitVec w) → Image w}
    (h : PersistentImage levels power k s w image) :
    PersistentImage levels power k s w (fun η => ArenaPin (arenaSize levels power s) (image η)) := by
  obtain ⟨hstable, hinit⟩ := h
  refine ⟨fun η => arenaPin_stable (hstable η), ?_⟩
  intro η z hz hc
  exact ⟨hinit η z hz hc, pin_of_initialized hz⟩

/-- The same at the 19 image, from the 19 image's own `PersistentImage`. -/
theorem pinnedFinalUniformImage20_persistent {w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass}
    (h : PersistentImage 0 1 k s w (finalUniformImage19 w k s σ ops)) :
    PersistentImage 0 1 k s w (pinnedFinalUniformImage20 w k s σ ops) :=
  persistentImage_arenaPin h

/-! ## 3. `DispatchSupport` is antitone in the image -/

/-- **`DispatchSupport` weakens when the image shrinks**, with no stability hypothesis: an
invariant state of the smaller image is an invariant state of the bigger one.  This is the
sense in which the pin costs the dispatcher half nothing. -/
theorem dispatchSupport_mono {w : ℕ} {levels power k s : ℕ} {σ : List Op} {space : ℝ}
    {A B : (ℕ → BitVec w) → Image w}
    (hsub : ∀ η es ts coins m, A η es ts coins m → B η es ts coins m)
    (h : DispatchSupport levels power k s σ space B) :
    DispatchSupport levels power k s σ space A := by
  intro η i o v hop hInv
  exact h η i o v hop ⟨hInv.1, hInv.2.1, hInv.2.2.1, hsub η _ _ _ _ hInv.2.2.2⟩

/-! ## 4. The frame the two run contracts need, and why they need it

`RunHandler R η I i k T o space budget good u` ends with `I (i + 1) d`, a **positive**
occurrence of the invariant at the post state, and `EditSupport`/`QuerySupport` carry no
hypothesis that transfers the image from the pre- to the post-memory.  So — unlike
`DispatchSupport` — the two run contracts are not monotone in the image in either direction,
and at the pinned image they also ask that every successful body leave cell `header + 7`
alone.  `RunKeepsArena` is that one statement; with it the pinned contract follows from the
unpinned one.  Two of its three ingredients are free: the pre-state pin is a conjunct of the
pinned invariant, and the *handoff* keeps the arena word (`handoff_keeps_arena`). -/

theorem feed_mem_eq {w : ℕ} (c : Config w) (inp : List ℕ) : (feed c inp).mem = c.mem := rfl

/-- `Result`'s frame: a completed dispatch leaves every cell `≥ 128` alone, except the
operation counter `header + 2` in the direct-query case. -/
theorem result_high_cell {w : ℕ} {e update hard k j : ℕ} {o : Op} {T tail : List ℕ}
    {c d : Config w} (h : Result e update hard o k j T tail c d) {i : ℕ}
    (hi : 128 ≤ i) (hi2 : i ≠ header + 2) : d.mem i = c.mem i := by
  obtain ⟨-, -, -, ho⟩ := h
  cases o with
  | ins p x => dsimp only at ho; exact ho.2.2.2.2.2 i hi
  | del p => dsimp only at ho; exact ho.2.2.2.2 i hi
  | qry κ P =>
      dsimp only at ho
      cases hdc : directCount k T.length P.length κ with
      | none => rw [hdc] at ho; dsimp only at ho; exact ho.2.2.2.2 i hi
      | some count => rw [hdc] at ho; dsimp only at ho; exact ho.2.2.2.2.2 i hi hi2

/-- **The handoff keeps the arena word**, with no hypothesis: `feed` only changes `input`, and
`Result`'s frame covers cell `header + 7 = 135 ≠ header + 2`. -/
theorem handoff_keeps_arena {w : ℕ} {e update hard k i : ℕ} {o : Op} {T : List ℕ}
    {space : ℝ} {c u : Config w} (h : Handoff e update hard k i o T space c u) :
    u.mem (header + 7) = c.mem (header + 7) := by
  obtain ⟨hres, -, -⟩ := h
  have hframe := result_high_cell hres (i := header + 7)
    (by norm_num [header]) (by norm_num [header])
  rwa [feed_mem_eq] at hframe

/-- The frame the pin needs from the compiled programs: a run of the machine leaves the arena
word `header + 7` alone.  For an arbitrary pair of handler programs this is *not* automatic (a
body that stored to cell `135` would break it) and it is *not* implied by `Stable`, which only
tolerates changes above `128` in the same `(es, ts, coins)`; it is a body-level range statement
about the emitted stores. -/
def RunKeepsArena (levels power : ℕ) (updates queries : ℕ → Program) : Prop :=
  ∀ (w : ℕ) (η : ℕ → BitVec w) (u : Config w) (cost : ℕ),
    ((run (machine levels power updates queries) η u cost).mem (header + 7)) =
      (u.mem (header + 7))

/-- One run at the pinned image, from one at the plain image, given the run's frame and the
pin at its start. -/
theorem runHandler_arenaPin {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {image : Image w} {σ : List Op} {k entry i : ℕ} {T : List ℕ} {o : Op}
    {space budget : ℝ} {good : Prop} {u : Config w} {U : ℕ}
    (hkeep : ∀ cost : ℕ, ((run R η u cost).mem (header + 7)) = (u.mem (header + 7)))
    (hpin : (u.mem (header + 7)).toNat = U)
    (h : RunHandler R η (Invariant image σ k entry) i k T o space budget good u) :
    RunHandler R η (Invariant (ArenaPin U image) σ k entry) i k T o space budget good u := by
  obtain ⟨cost, out, hrest⟩ := h
  simp only [] at hrest
  obtain ⟨hcomp, hfirst, hcells, hinv, hout, hres, hbudget⟩ := hrest
  have hpin' : ((run R η u cost).mem (header + 7)).toNat = U := by
    rw [hkeep cost]; exact hpin
  exact ⟨cost, out, hcomp, hfirst, hcells,
    ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2, hpin'⟩, hout, hres, hbudget⟩

/-- **The pinned run contract demands the pin at the post state** — the conjunct that a
contract at `finalUniformImage19` does not have.  So the frame fact below cannot be dropped,
and `EditSupport`/`QuerySupport` are *not* antitone in the image. -/
theorem post_pin_of_runHandler_arenaPin {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {image : Image w} {σ : List Op} {k entry i : ℕ} {T : List ℕ} {o : Op}
    {space budget : ℝ} {good : Prop} {u : Config w} {U : ℕ}
    (h : RunHandler R η (Invariant (ArenaPin U image) σ k entry) i k T o space budget good u) :
    ∃ (cost : ℕ) (out : List ℕ), IsCompleted R (run R η u cost) ∧
      ((run R η u cost).mem (header + 7)).toNat = U ∧
      (run R η u cost).output = u.output ++ out ∧
        DynApproxIdx.Main.NativeRestrictedTrace.OperationResult k T o out := by
  obtain ⟨cost, out, hrest⟩ := h
  simp only [] at hrest
  obtain ⟨hcomp, hfirst, hcells, hinv, hout, hres, hbudget⟩ := hrest
  exact ⟨cost, out, hcomp, hinv.2.2.2.2, hout, hres⟩

/-- The edit contract at the pinned image, from the one at the plain image plus
`RunKeepsArena`.  This is the exact condition under which the pin weakens `EditSupport`. -/
theorem editSupport_arenaPin {c : ℝ} {e levels power : ℕ}
    {updates queries : ℕ → Program} {K : ℝ} {w k s : ℕ} {σ : List Op}
    {good : Set (ℕ → BitVec w)} {image : (ℕ → BitVec w) → Image w} {U : ℕ}
    (hkeep : RunKeepsArena levels power updates queries)
    (h : EditSupport c e levels power updates queries K k s σ good image) :
    EditSupport c e levels power updates queries K k s σ good
      (fun η => ArenaPin U (image η)) := by
  intro η i o v hop hInv ho u hu
  refine runHandler_arenaPin (R := machine levels power updates queries) (η := η)
    (image := image η) (U := U) (fun cost => hkeep w η u cost) ?_
    (h η i o v hop ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1⟩ ho u hu)
  rw [handoff_keeps_arena hu]
  exact hInv.2.2.2.2

/-- The same for the residual-query contract. -/
theorem querySupport_arenaPin {c : ℝ} {e levels power : ℕ}
    {updates queries : ℕ → Program} {K : ℝ} {w k s : ℕ} {σ : List Op}
    {good : Set (ℕ → BitVec w)} {image : (ℕ → BitVec w) → Image w} {U : ℕ}
    (hkeep : RunKeepsArena levels power updates queries)
    (h : QuerySupport c e levels power updates queries K k s σ good image) :
    QuerySupport c e levels power updates queries K k s σ good
      (fun η => ArenaPin U (image η)) := by
  intro η i o v hop hInv κ pat ho hd u hu
  refine runHandler_arenaPin (R := machine levels power updates queries) (η := η)
    (image := image η) (U := U) (fun cost => hkeep w η u cost) ?_
    (h η i o v hop ⟨hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1⟩ κ pat ho hd u hu)
  rw [handoff_keeps_arena hu]
  exact hInv.2.2.2.2

/-! ## 5. The 20 layer's run contracts and residuals -/

/-- The edit and query contracts at exponent four and `K = max C₀ 10^24`, at the pinned
image.  Same programs, same schedule, same constants as `FinalHandlerRuns19`; only the image
changed. -/
def FinalHandlerRuns20 (C₀ : ℕ) (ops : ℕ → FragmentPass) (updates queries : ℕ → Program)
    {w : ℕ} (k s : ℕ) (σ : List Op) : Prop :=
  EditSupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ
    (pinnedFinalUniformImage20 w k s σ ops) ∧
  QuerySupport 2 4 0 1 updates queries (countingK18 C₀) k s σ Set.univ
    (pinnedFinalUniformImage20 w k s σ ops)

/-- Global programs; the schedule is chosen inside each workload/width and shared by both
runs.  Mirror of `FinalPerScaleHandlerRunResidual19At`. -/
def FinalPerScaleHandlerRunResidual20At (d₀ C₀ : ℕ) : Prop :=
  ∃ (updates queries : ℕ → Program),
    ∀ (k : ℕ), 1 ≤ k → ∀ (s : ℕ) (σ : List Op), RestrictedSeq k s σ →
      ∀ w : ℕ, handlerWidth d₀ * Nat.clog 2
        (s + maxLen k σ + maxWord σ + 3) ≤ w →
      ∃ ops : ℕ → FragmentPass,
        (∀ j, NativeParseInfo.kind (ops j) =
          if j % 2 = 0 then .runs else .pairs) ∧
        FinalHandlerRuns20 C₀ ops updates queries k s σ (w := w)

/-- Uniformity in the residual parameter `b` of the mission target. -/
def UniformFinalPerScaleHandlerRunResidual20At : Prop :=
  ∀ b : ℝ, 0 < b → ∀ (d₀ C₀ : ℕ), 0 < C₀ →
    FinalPerScaleHandlerRunResidual20At d₀ C₀

/-- `K` is positive at the layer's constant. -/
theorem countingK18_pos (C₀ : ℕ) : 0 < countingK18 C₀ :=
  DynApproxIdx.Main.Wave17Counting.countingK18_pos C₀

end DynApproxIdx.Main.Wave25Pin

#print axioms DynApproxIdx.Main.Wave25Pin.arenaPin_stable
#print axioms DynApproxIdx.Main.Wave25Pin.persistentImage_arenaPin
#print axioms DynApproxIdx.Main.Wave25Pin.dispatchSupport_mono
#print axioms DynApproxIdx.Main.Wave25Pin.handoff_keeps_arena
#print axioms DynApproxIdx.Main.Wave25Pin.editSupport_arenaPin
#print axioms DynApproxIdx.Main.Wave25Pin.querySupport_arenaPin
#print axioms DynApproxIdx.Main.Wave25Pin.post_pin_of_runHandler_arenaPin
#print sorries DynApproxIdx.Main.Wave25Pin.editSupport_arenaPin


