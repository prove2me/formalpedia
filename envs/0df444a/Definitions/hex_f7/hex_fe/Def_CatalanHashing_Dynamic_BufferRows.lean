-- Prove2me | Definitions.hex_f7.hex_fe.Def_CatalanHashing_Dynamic_BufferRows
-- name    : CatalanHashing_Dynamic_BufferRows
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T11:03:35.881445+00:00
-- url     : https://prove2.me/theorems/f7fe6ee5-5813-53a2-b288-22633255a65f
-- title:
--   Static and auxiliary forward scans in a cyclic graveyard-table layout
-- statement:
--   Use $G$ cyclic rows, each containing $S$ successive static cells and one cell from each of four auxiliary arrays. Static cell $t$ has unwrapped slot $t+4\lfloor t/S\rfloor$. Auxiliary lane $c$ in row $g$ has slot $g(S+4)+S+c$. Slot numbers wrap modulo $G(S+4)$. A footprint is covered from static home $t$ with lengths $a,u$ when every touched slot is among the first $a$ forward static cells or among the first $u$ forward cells of one of the four lanes from row $\lfloor t/S\rfloor$. A decision-tree trace records each answer together with the set of slots touched, so subsequent physical layouts can charge the same execution.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, arXiv:2611.05235v1, §§8.1–8.2, Interleaving and Space, Lemmas 8.1–8.3. https://arxiv.org/html/2611.05235v1#S8

import Definitions.hex_dd.hex_20.Def_CatalanHashing_Dynamic_RebuildWindows

namespace CatalanHashing.Dynamic.BufferedRows

/-- A virtual row has S static slots followed by four auxiliary slots. -/
def slots (G S : ℕ) := G * (S+4)

/-- Unwrapped slot number of a static address or of an auxiliary lane address. -/
def mainPos (S t : ℕ) := t + 4 * (t / S)
def sidePos (S g : ℕ) (lane : Fin 4) := g * (S+4) + S + lane.val

/-- All touches belong to a static forward scan or to one of the four
auxiliary forward scans from the group containing the same home cell. -/
def Covered (G S t a u : ℕ) (X : Finset (Fin (slots G S))) : Prop :=
  ∀ x ∈ X,
    (∃ d < a, x.val = mainPos S (t+d) % slots G S) ∨
    (∃ d < u, ∃ lane : Fin 4, x.val = sidePos S (t/S+d) lane % slots G S)

/-- Record answers and touched slots before charging for the physical layout. -/
def traceFrom {M w b : ℕ} (D : Dictionary M w b) (ω : Omega w) :
    Memory M w b → GlobalState w → List (Op w) → List (Answer w × Finset (Fin M))
  | _, _, [] => []
  | mem, g, op :: ops =>
    let out := (D.prog op g).exec ω mem
    (out.ans, out.touched) :: traceFrom D ω out.mem out.glob ops

def touchedAt {M w b : ℕ} (D : Dictionary M w b) (σ : List (Op w))
    (ω : Omega w) (i : Fin σ.length) : Finset (Fin M) :=
  (((traceFrom D ω (initialMemory M w b) [] σ)[i.val]?).map Prod.snd).getD ∅

end CatalanHashing.Dynamic.BufferedRows


