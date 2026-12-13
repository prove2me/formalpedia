-- Prove2me | solution 1 for Q783.Reach2.seg_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:36.300331+00:00
-- url     : https://prove2.me/submissions/9337f9ba-0f6a-4aca-a001-bbd9981970e6

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q772.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

/-! ## Instruction fetch from `ImageLoaded` -/

end Q772
end

section
-- module Solutions.Q809L.Q772.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

/-! ## Register-only and control-flow instructions -/

/-! ## Loads and stores -/

end Q772
end

section
-- module Solutions.Q809L.Q783.ChWrapExec
/-!
# q783: lockstep execution across calls (two traces related by `ctTraceEquiv`)

`Reach2 k s₀ S Q`: as q772's `Reach`, but the two runs may have different traces, related by
`ctTraceEquiv`. A segment of code inside the caller's frame is executed with q772's `Reach`
against a *fake* stop state `fk S tpc` (the start state with `x30 := tpc`), which stops at the
segment's end `tpc` (`Reach2.seg`); a callee is crossed with its `CtCallOut` (`Reach2.call`).
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

theorem Path.append {prog : Program} {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h : Path prog stop s t a) (g : RunTo prog stop t u b) : RunTo prog stop s u (a ++ b) := by
  induction h with
  | refl _ => exact g
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step hc hs (ih g)

theorem Path.mono {prog : Program} {P P' : State → Prop} {s t : State} {a : List Effect}
    (h : Path prog P s t a) (hm : ∀ u, P' u → P u) : Path prog P' s t a := by
  induction h with
  | refl _ => exact .refl _
  | step hc hs _ ih => exact .step (fun h => hc (hm _ h)) hs ih

/-- A run to `P` whose non-final states are not `P'` is a path for `P'`. -/
theorem path_of_runTo {prog : Program} {P P' : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo prog P s t a) (hm : ∀ u, ¬ P u → u.status = .Running → ¬ P' u) :
    Path prog P' s t a := by
  induction h with
  | here _ => exact .refl _
  | step hc hs _ ih => exact .step (hm _ hc (step_running hs)) hs ih

theorem ctTraceEquiv_append {a a' b b' : List Effect} (h1 : ctTraceEquiv a a')
    (h2 : ctTraceEquiv b b') : ctTraceEquiv (a ++ b) (a' ++ b') := by
  obtain ⟨t, ht, ht'⟩ := h1
  obtain ⟨u, hu, hu'⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht hu, app _ _ _ _ ht' hu'⟩

variable {k : State → State} {s₀ S T : Bool → State} {Q : (Bool → State) → Prop}

theorem nstop_callStop {t u : State} (h : CallStop t u) : NStop t u := Or.inl h

/-- Prefix paths (not stopping at `NStop`) before a `Reach2`. -/
theorem Reach2.path {tr : Bool → List Effect}
    (hp : ∀ b, Path (kernelProgram k) (NStop (s₀ b)) (S b) (T b) (tr b))
    (he : ctTraceEquiv (tr false) (tr true)) (hT : ∀ b, (T b).sp.toNat ≤ (s₀ b).sp.toNat)
    (h : Reach2 k s₀ T Q) : Reach2 k s₀ S Q := by
  intro _
  obtain ⟨tr', S', hr, hc, hq⟩ := h hT
  refine ⟨fun b => tr b ++ tr' b, S', fun b => ⟨?_, ?_⟩, ctTraceEquiv_append he hc, hq⟩
  · exact ((hp b).mono (fun _ h => nstop_callStop h)).append (hr b).1
  · exact (hp b).append (hr b).2

theorem fk_sp (S : Bool → State) (tpc : BitVec 64) (b : Bool) : (fk S tpc b).sp = (S b).sp := rfl

/-- A segment inside the frame (the stack pointer strictly below the entry one), executed with
q772's `Reach` against the fake stop `fk S tpc`. -/
theorem Reach2.seg_q809l_oai (tpc : BitVec 64) (hin : ∀ b, (S b).sp.toNat < (s₀ b).sp.toNat)
    (h : Reach k (fk S tpc) S (fun T => (∀ b, (T b).sp = (S b).sp) ∧ Reach2 k s₀ T Q)) :
    Reach2 k s₀ S Q := by
  obtain ⟨tr, T, hr, hc, hsp, hq⟩ := h (fun b => Nat.le_refl _)
  refine Reach2.path (T := T) (tr := fun _ => tr) (fun b => ?_) (ctTraceEquiv_of_clean hc)
    (fun b => by rw [hsp b]; exact Nat.le_of_lt (hin b)) hq
  refine path_of_runTo (hr b).2 (fun u hu hru => ?_)
  have hle : u.sp.toNat ≤ (S b).sp.toNat := by
    have : ¬ (fk S tpc b).sp.toNat < u.sp.toNat := fun h => hu (Or.inr (Or.inl h))
    rw [fk_sp] at this; omega
  rintro ((⟨-, -, e⟩ | ⟨c, e⟩ | ⟨c, e⟩) | h | h)
  · rw [e] at hle; have := hin b; omega
  · rw [hru] at e; cases e
  · rw [hru] at e; cases e
  · have := hin b; omega
  · exact hu (Or.inr (Or.inr h))

end Q783
end

theorem solution : type_of% @Q783.Reach2.seg_q809l_oai := @Q783.Reach2.seg_q809l_oai
