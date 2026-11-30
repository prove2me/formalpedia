-- Prove2me | Definitions.hex_6e.hex_fb.Def_BatchMaxService_Metric_PhaseTrace
-- name    : BatchMaxService_Metric_PhaseTrace
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:00:01.757664+00:00
-- url     : https://prove2.me/theorems/6efb1ff2-9389-5e0b-9672-fc4205852598
-- title:
--   Phase records, phase chains and phase traces
-- statement:
--   Analysis vocabulary for the phase algorithms of Section 4 (Algorithms 3 and 4 and Proposition 5.6).
--
--   A **phase record** for phase $h$ stores: the anchor $s_{h-1}\in X$ at which the phase waits; the previous endpoint request $p_{h-1}$ (or the free initial dummy $p_0$, encoded as `none`); the set $P_h$ of phase requests (arrivals away from the anchor); the first arrival time $\alpha_h$; the waiting time $b_h$, so that the phase completes at $\tau_h=\alpha_h+b_h$; and the endpoint request $p_h\in P_h$ at which the next phase is anchored.
--
--   A list of records $(h=1,\dots,H)$ is a **phase chain** for input $I$ when, for every $h$:
--
--   1. $s_0$ is the initial server position, $s_h=x(p_h)$, and the stored previous request is $p_{h-1}$;
--   2. $0\le\alpha_1$ and $\tau_{h-1}<\alpha_h$ for $h\ge2$;
--   3. $P_h$ is a nonempty set of input requests containing $p_h$, and every $q\in P_h$ satisfies $\alpha_h\le a(q)\le\tau_h$;
--   4. $b_h>0$ and $b_h\le\mathrm{ST}_X\big(\{s_{h-1}\}\cup\{x(q):q\in P_h\}\big)$.
--
--   A **phase trace** is a phase chain whose request sets $P_h$ are pairwise disjoint. These are exactly the facts used in Section 4.2 to build the odd and even certificate families $G_h=\{p_{h-1}\}\cup P_h$ with windows $(\tau_{h-2},\tau_h]$ and certificates $C_h=b_h$.
--
--   **Formalization Note.** The first phase allows $\alpha_1=0$ (the Boolean flag selects $\le$ instead of $<$ for the lower time bound).
-- source:
--   Lu, Ren, Liu, Tang, Online Service with Per-Batch Maximum Delays, STOC 2027 submission #218, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/218.pdf, Section 4.1 (printed p. 9), Section 4.2 (printed pp. 9-11), proof of Proposition 5.6 (printed p. 18)

import Mathlib
import Definitions.hex_9f.hex_45.Def_BatchMaxService_Metric_Certificates

namespace BatchMaxService.Metric

variable {n : ℕ}

/-- Analysis record of one completed phase `h` of the phase algorithm (Section 4.1):
    its anchor `s_{h-1}`, the previous endpoint request `p_{h-1}` (`none` = initial dummy),
    the phase requests `P_h`, the first arrival time `α_h`, the waiting time `b_h`
    (so the phase completes at `τ_h = α_h + b_h`), and the endpoint request `p_h ∈ P_h`. -/
structure PhaseRecord (n : ℕ) where
  anchor : Fin n
  prev : Option ℕ
  reqs : Finset ℕ
  start : ℝ
  wait : ℝ
  last : ℕ

/-- Chain conditions of consecutive phases. `lo` is the previous completion time
    (`τ_{h-1}`, or `0` before the first phase, where equality is allowed). -/
def PhaseChain [MetricSpace (Fin n)] (I : RequestInput n) :
    Fin n → Option ℕ → Bool → ℝ → List (PhaseRecord n) → Prop
  | _, _, _, _, [] => True
  | s, p, first, lo, ph :: rest =>
      ph.anchor = s ∧ ph.prev = p ∧
      (if first then lo ≤ ph.start else lo < ph.start) ∧
      ph.reqs.Nonempty ∧ ph.reqs ⊆ I.ids ∧ ph.last ∈ ph.reqs ∧
      (∀ q ∈ ph.reqs, ph.start ≤ I.arrival q ∧ I.arrival q ≤ ph.start + ph.wait) ∧
      0 < ph.wait ∧
      ENNReal.ofReal ph.wait ≤ SteinerCost (insert ph.anchor (ph.reqs.image I.location)) ∧
      PhaseChain I (I.location ph.last) (some ph.last) false (ph.start + ph.wait) rest

/-- A complete phase trace: the chain starts at the initial position with the free dummy,
    and the request sets of distinct phases are disjoint. -/
def PhaseTrace [MetricSpace (Fin n)] (I : RequestInput n) (phs : List (PhaseRecord n)) : Prop :=
  PhaseChain I I.start none true 0 phs ∧ (phs.map PhaseRecord.reqs).Pairwise Disjoint

end BatchMaxService.Metric


