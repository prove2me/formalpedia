-- Prove2me | Definitions.hex_01.hex_3b.Def_DynStrings_Supplement_TableQueue
-- name    : DynStrings_Supplement_TableQueue
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T22:51:15.714891+00:00
-- url     : https://prove2.me/theorems/013be125-9d89-5fa1-8b87-2553d2db3972
-- title:
--   Word-RAM entry queues for incremental dictionary rebuilding
-- statement:
--   Every table owns a circular doubly linked queue of its entries. The sentinel represents both ends of the queue. The first two cells of an entry are its links and the remaining cells are available to the dictionary. The code allocates an empty queue, appends a detached entry, unlinks an entry, or moves the oldest entry between two queues.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.3, pp. 60–61, incremental rebuilding and Lemma A.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

namespace DynStrings.Supplement.TableQueue

/-- The same two link slots are used in list entries and in its sentinel.
The sentinel's previous and next links point to the tail and head. -/
def hasLinks {w : ℕ} (m : Mem w) (p : ℕ) : Prop :=
  ∃ B, m.heap p = some B ∧ 1 < B.size ∧ B.callerOwned = false

def linkedCell {w : ℕ} (m : Mem w) (p i : ℕ) : Option (Val w) :=
  (m.heap p).map fun B => B.data i

/-- Updating one link is a single store to an existing block. -/
def writeLink {w : ℕ} (m : Mem w) (p i : ℕ) (q : ℕ) : Mem w :=
  { m with heap := Function.update m.heap p <|
      (m.heap p).map fun B => { B with data := Function.update B.data i (.ptr q) } }

def insertTail {w : ℕ} (m : Mem w) (root tail node : ℕ) : Mem w :=
  writeLink (writeLink (writeLink (writeLink m node 0 tail) node 1 root) tail 1 node) root 0 node

def bypass {w : ℕ} (m : Mem w) (l r : ℕ) : Mem w :=
  writeLink (writeLink m l 1 r) r 0 l

def edge {w : ℕ} (m : Mem w) (p q : ℕ) : Prop :=
  linkedCell m p 1 = some (.ptr q) ∧ linkedCell m q 0 = some (.ptr p)

/-- Follow the given entries from `p` and then take one final edge to
`q`. The final edge exists even when there are no entries in between. -/
def path {w : ℕ} (m : Mem w) : ℕ → List ℕ → ℕ → Prop
  | p, [], q => edge m p q
  | p, a :: as, q => edge m p a ∧ path m a as q

/-- A sentinel and the contents in insertion order. Only the first two
words of each block belong to the list. -/
def valid {w : ℕ} (m : Mem w) (root : ℕ) (entries : List ℕ) : Prop :=
  (root :: entries).Nodup ∧ (∀ p ∈ root :: entries, hasLinks m p) ∧ path m root entries root

/-- Allocate an empty queue and return the new sentinel in register zero. -/
def create : Program :=
  [.const 1 0, .const 2 1, .const 3 2, .alloc 0 3, .store 0 1 0, .store 0 2 0, .halt]

/-- Append a detached node. Register zero holds the sentinel and register
one the node. Its old link contents can be arbitrary. -/
def append : Program :=
  [.const 2 0, .const 3 1, .load 4 0 2,
    .store 1 2 4, .store 1 3 0, .store 4 3 1, .store 0 2 1, .halt]

/-- Unlink a node whose address is in register zero. Leave its own block
and payload in place for deletion or migration by the caller. -/
def unlink : Program :=
  [.const 1 0, .const 2 1, .load 3 0 1, .load 4 0 2,
    .store 3 2 4, .store 4 1 3, .halt]

/-- Move the first entry of the old table to the end of the new table.
Registers zero and one hold the two sentinels. Return the migrated
node's pointer, or the word zero when the old table was empty. -/
def moveFirst : Program :=
  [.const 2 0, .const 3 1, .load 4 0 3, .eq 5 4 0, .bnz 5 15,
    .load 6 4 3, .store 0 3 6, .store 6 2 0, .load 7 1 2,
    .store 4 2 7, .store 4 3 1, .store 7 3 4, .store 1 2 4, .mov 0 4,
    .halt, .const 0 0, .halt]

end DynStrings.Supplement.TableQueue


