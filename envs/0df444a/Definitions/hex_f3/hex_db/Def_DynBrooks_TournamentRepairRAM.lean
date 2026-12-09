-- Prove2me | Definitions.hex_f3.hex_db.Def_DynBrooks_TournamentRepairRAM
-- name    : DynBrooks_TournamentRepairRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:15:47.049722+00:00
-- url     : https://prove2.me/theorems/f3dba59b-d6b3-5f85-96ef-a15aa9b58326
-- title:
--   Finite word-RAM program for bottom-up packed minimum repair
-- statement:
--   The sparse-bank data structure keeps arbitrary unsigned keys on a dense array and caches subtree minima. Encode a cached minimum as its bitwise complement, with physical zero for a missing child. Thus a physical unsigned maximum between two child words and the complemented node key updates the minimum. The finite linked loop stores the update at the node, takes the integer quotient of its row index by two and repeats. For $p(i)$ the number of positive ancestors of its initial row $i$, the specified cost is $$29p(i)+2$$ ordinary RAM ticks. The memory layout uses independent fixed-stride key and cache lanes; the specification records exact reads, the first exit, every intermediate program counter, and physical peak space.
-- source:
--   Original word-RAM implementation of logarithmic minimum repair in the packed sparse-bank index. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Definitions.hex_84.hex_54.Def_DynBrooks_PackedTournament
import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run

namespace DynBrooks

/-- Last seven data instructions in each maximum computation. Registers 4 and 26
hold one and zero. The output register may coincide with either operand. -/
def wordMaxBlock (a b dst : ℕ) : Program :=
  [.add 0 b 4,.udiv 0 a 0,.udiv 0 0 0,.sub 0 26 0,
   .bxor 22 a b,.band 22 22 0,.bxor dst b 22]

/-- Cached minima are bitwise complemented, so physically zero is the neutral
entry for a missing child. An iteration costs exactly 29 word-RAM instructions. -/
def tournamentRepairBlock (entry : ℕ) : Program :=
  [.sub 0 2 4,.bltz 0 (entry+29),.mul 6 2 8,.add 10 6 12,.load 10 10,
   .bxor 10 10 14,.add 0 6 6,.add 0 0 16,.load 18 0,.add 0 0 8,.load 20 0] ++
    wordMaxBlock 10 18 10 ++ wordMaxBlock 10 20 10 ++
  [.add 0 6 16,.store 0 10,.udiv 2 2 24,.jmp entry]

/-- An empty subtree takes zero words and has no effect on a maximum of
complemented keys. Occupied subtree minima take their real word encodings. -/
def tournamentCacheWord (w n : ℕ) (cache : ℕ → ℕ) (j : ℕ) : BitVec w :=
  if j ≤ n then ~~~BitVec.ofNat w (cache j) else 0

def repairTemps : Finset ℕ := {0,2,6,10,18,20,22}

/-- The complete linked program realizes the pure bottom-up update, preserves
every noncache, nontemporary cell, and advances no external stream. -/
def TournamentRepairRAMSpec : Prop :=
  ∀ (P : Program) (entry : ℕ),
    (∀ i < 29, P[entry+i]? = (tournamentRepairBlock entry)[i]?) →
    ∀ (w : ℕ) (ω : ℕ → BitVec w) (c : Config w)
      (n i keyBase cacheBase stride : ℕ) (keys cache : ℕ → ℕ),
    2 ≤ w → i ≤ n → n < 2^(w-1) → 0 < stride → 28 ≤ keyBase → 28 ≤ cacheBase →
    keyBase+stride*n < 2^w → cacheBase+stride*(2*n+1) < 2^w →
    (∀ x y, keyBase+stride*x ≠ cacheBase+stride*y) →
    c.pc = entry → c.mem 2 = BitVec.ofNat w i → c.mem 4 = 1 →
    c.mem 8 = BitVec.ofNat w stride → c.mem 12 = BitVec.ofNat w keyBase →
    c.mem 14 = ~~~(0 : BitVec w) → c.mem 16 = BitVec.ofNat w cacheBase →
    c.mem 24 = BitVec.ofNat w 2 → c.mem 26 = 0 →
    (∀ j, 0 < j → j ≤ n → keys j < 2^w ∧ cache j < 2^w ∧
      c.mem (keyBase+stride*j) = BitVec.ofNat w (keys j)) →
    (∀ j, 0 < j → c.mem (cacheBase+stride*j) = tournamentCacheWord w n cache j) →
    let t := 29*(tournamentPath i).length+2
    let d := run P ω c t
    d.pc = entry+29 ∧ d.mem 2 = 0 ∧
    (∀ j, 0 < j → d.mem (cacheBase+stride*j) =
      tournamentCacheWord w n (refreshTournament n keys cache i) j) ∧
    (∀ a, a ∉ repairTemps → (∀ j ∈ tournamentPath i, a ≠ cacheBase+stride*j) →
      d.mem a = c.mem a) ∧
    (∀ z < t, entry ≤ (run P ω c z).pc ∧ (run P ω c z).pc < entry+29) ∧
    ∀ z ≤ t, let u := run P ω c z
      u.input = c.input ∧ u.output = c.output ∧ u.coinPos = c.coinPos ∧
      DynApproxIdx.Main.usedCells u ≤ DynApproxIdx.Main.usedCells c + (t : ℕ∞)

end DynBrooks


