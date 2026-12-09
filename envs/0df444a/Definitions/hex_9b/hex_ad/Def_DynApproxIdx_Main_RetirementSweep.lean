-- Prove2me | Definitions.hex_9b.hex_ad.Def_DynApproxIdx_Main_RetirementSweep
-- name    : DynApproxIdx_Main_RetirementSweep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T13:18:08.890723+00:00
-- url     : https://prove2.me/theorems/9bad5ba8-3f25-5e47-8619-beb210df4d96
-- title:
--   Incremental erasure of a retired word-RAM arena
-- statement:
--   When a new phase starts, a live instance from the preceding pair of phases retires. If its arena has $m$ slots and the new phase lasts $q>0$ rounds, assign at most $1+\lfloor m/q\rfloor$ slots to each round. The cumulative number cleared after $r$ rounds is capped at $m$. A five-instruction RAM block erases strided slots using a pointer, a signed countdown, and three constant registers. Its specification records actual memory, coin position, input, output, and all intermediate space charges.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Formal implementation detail for the periodic memory reuse implicit in the space analysis of Appendix A and §3.2. The strided erase routine and its cost model use DynBrooks_Machine.

import Definitions.hex_f5.hex_03.Def_DynApproxIdx_Main_ReplayJobBounds

namespace DynApproxIdx.Main

/-- Scale of the outgoing live copy just before the phase starts at prefix u. -/
def retiringScale (k : ℕ) (σ : List Op) (u : ℕ) : ℕ :=
  prefixSize k σ (liveScript k σ u).start

/-- The measured arena has m slots. One integer division sets the maximum number
of slots to erase per round of a phase of q positive rounds. -/
def sweepQuota (m q : ℕ) : ℕ := m/q+1

/-- Number of arena slots already swept after r rounds. -/
def sweptSlots (m q r : ℕ) : ℕ := min m (r * sweepQuota m q)

/-- Uniform correctness of the five-instruction RAM block, wherever it is linked.
Registers 0..4 hold the pointer, count, one, zero and stride. Data slots lie above them. -/
def eraseBlock (entry : ℕ) : DynBrooks.Program :=
  [.sub 1 1 2,.bltz 1 (entry+5),.store 0 3,.add 0 0 4,.jmp entry]

def EraseBlockSpec : Prop :=
  ∀ (P : DynBrooks.Program) (entry : ℕ),
    (∀ i < 5, P[entry+i]? = (eraseBlock entry)[i]?) →
    ∀ (w : ℕ) (η : ℕ → BitVec w) (c : DynBrooks.Config w) (base stride m : ℕ),
    0 < w → m < 2^(w-1) → c.pc = entry →
    c.mem 0 = BitVec.ofNat w base → c.mem 1 = BitVec.ofNat w m →
    c.mem 2 = 1 → c.mem 3 = 0 → c.mem 4 = BitVec.ofNat w stride →
    (∀ i < m, 5 ≤ base+i*stride ∧ base+i*stride < 2^w) →
    let d := DynBrooks.run P η c (5*m+2)
    d.pc = entry+5 ∧ d.mem 0 = BitVec.ofNat w (base+m*stride) ∧
    d.coinPos = c.coinPos ∧ d.input = c.input ∧ d.output = c.output ∧
    (∀ a ≥ 5, d.mem a = (if ∃ i < m, a = base+i*stride then 0 else c.mem a)) ∧
    ∀ z ≤ 5*m+2, usedCells (DynBrooks.run P η c z) ≤ usedCells c + 2

end DynApproxIdx.Main


