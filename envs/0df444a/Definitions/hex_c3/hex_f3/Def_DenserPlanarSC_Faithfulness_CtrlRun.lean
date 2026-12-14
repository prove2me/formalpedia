-- Prove2me | Definitions.hex_c3.hex_f3.Def_DenserPlanarSC_Faithfulness_CtrlRun
-- name    : DenserPlanarSC_Faithfulness_CtrlRun
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-14T22:13:53.599369+00:00
-- url     : https://prove2.me/theorems/c3f36558-36d0-5cac-9c35-252c79e7c65e
-- title:
--   The online run of the controller over the $|CCZ\rangle$-injection events in injection order, with per-event work and writes
-- statement:
--   **Events.** For $n$ selection bits the events are the nodes $p<2^n$ whose AND gate is a $|CCZ\rangle$ injection, i.e. $\mathrm{par}(p)\ne0$ (the root and the level-1 nodes have no injection and no outcomes), in the order in which the AND gates are performed: the injection pre-order of the skew tree (children in decreasing order).
--
--   **Run.** The controller starts with $pc=0$, all registers and memory $0$, and $s'=s=$ the skew data of the table. At event $p$ it sets $pc:=0$, $r[0]:=p$, $r[1]:=m_1[p]$, $r[2]:=m_2[p]$ (as $0/1$) and runs the program; every other register, the memory and $s'$ persist from the previous event. So the controller is online — event $p$ sees only outcomes of nodes injected no later than $p$ — and does no work before the first event, between events or after the last. Each event $p$ runs with a step budget $\mathrm{fuel}(p)$; the log records its work $W(p)$ (executed instructions), its data-word write targets, and whether it stopped within its budget. The data used by the circuit is $s'$ after the last event.
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Theorem 3 clause 2, p. 40; proof of Theorem 3, p. 76

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM
import Definitions.hex_5f.hex_21.Def_DenserPlanarSC_Faithfulness_CtrlProgram

set_option autoImplicit false

noncomputable section

/-!
# The online run of the controller over the injection events of the skew tree

arXiv:2605.30455v1, Theorem 3 clause 2 (p. 40: "when the measurement outcomes for node p become
available, the classical controller updates not-yet-loaded data entries") and the proof of
Theorem 3 (p. 76: "as each AND gate completes, the classical controller applies Eq. (C7)").

**Events.** The events are the nodes `p < 2^n` whose AND gate is a `|CCZ⟩` injection, i.e.
`par p ≠ 0` (`NeedsInjection`; the root and the level-1 nodes have no injection and no outcomes),
in the order in which the AND gates are performed: the published injection pre-order `preorder n`.

**Run.** The controller starts from `pc = 0`, all registers and memory `0`, and the working copy
`s′ = s = skewData data`. At event `p` it sets `pc := 0`, `reg[0] := p`, `reg[1] := m1[p]`,
`reg[2] := m2[p]` (as `0`/`1`); all other registers, the memory and `s′` persist from the previous
event. So the controller is online: event `p` sees only the outcomes of the nodes injected no later
than `p`, and it does nothing before the first event, between events or after the last one. Each
event runs with a fuel budget `fuel p` (`runEvent`); the log records, for every event `p`, the work
`W(p)` (executed instructions), the data-word write targets of `p`, and whether `p`'s execution
stopped within its budget. `final.dat` after the last event is the data `s′` used by the circuit.
Non-event nodes keep the default log entry (work `0`, no writes, stopped).
-/

namespace DenserPlanarSC.Faithfulness

open DenserPlanarSC

/-- The injection events of the skew tree over `n` selection bits: the nodes with `par p ≠ 0`, in
the injection pre-order `preorder n` (every node of `preorder n` is `< 2^n`). -/
def events (n : ℕ) : List ℕ := (preorder n).filter fun p => decide (par p ≠ 0)

/-- The initial controller state: `pc = 0`, registers and memory `0`, working copy `s′ = s`. -/
def initState {w : ℕ} (data : ℕ → Word w) : CtrlState w :=
  ⟨0, fun _ => 0, fun _ => 0, skewData data⟩

/-- Start event `p` with outcomes `o = (m1[p], m2[p])`: `pc := 0`, `reg[0] := p`,
`reg[1] := m1[p]`, `reg[2] := m2[p]` (as `0`/`1`); everything else persists. -/
def startEvent {w : ℕ} (st : CtrlState w) (p : ℕ) (o : Bool × Bool) : CtrlState w :=
  { st with
    pc := 0
    reg := Function.update (Function.update (Function.update st.reg 0 p) 1
      (if o.1 then 1 else 0)) 2 (if o.2 then 1 else 0) }

/-- The log of a controller run: the state after the last event, and per node the work `W(p)`,
the data-word write targets, and whether `p`'s event stopped within its budget. -/
structure CtrlLog (w : ℕ) where
  final : CtrlState w
  work : ℕ → ℕ
  writes : ℕ → List ℕ
  halted : ℕ → Bool

/-- The online run of program `P` on table `data` (`n` selection bits) under the outcome pattern
`m`, event `p` running for at most `fuel p` steps. -/
def ctrlRun {w : ℕ} (n : ℕ) (P : CtrlProg) (data : ℕ → Word w) (m : ℕ → Bool × Bool)
    (fuel : ℕ → ℕ) : CtrlLog w :=
  (events n).foldl
    (fun L p =>
      let r := runEvent n P (skewData data) (fuel p) (startEvent L.final p (m p))
      { final := r.2.2.1
        work := Function.update L.work p r.1
        writes := Function.update L.writes p r.2.1
        halted := Function.update L.halted p r.2.2.2 })
    ⟨initState data, fun _ => 0, fun _ => [], fun _ => true⟩

end DenserPlanarSC.Faithfulness


